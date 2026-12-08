"""A stand-in for the Messages API, for the check of what Claude Code would send a model (isolation.py).

It listens on 127.0.0.1 only, keeps the JSON body of every request it gets (never the headers, which carry the
key or the login), and answers a request for a message with a short complete one ("ok", end_turn), streamed or
not as asked, so that the CLI ends at once. Nothing reaches a model and nothing leaves the machine.
"""

from __future__ import annotations

import json
import threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

ANSWER = "ok"


def _message(model: str) -> dict:
    return {"id": "msg_standin", "type": "message", "role": "assistant", "model": model,
            "content": [{"type": "text", "text": ANSWER}], "stop_reason": "end_turn", "stop_sequence": None,
            "usage": {"input_tokens": 1, "output_tokens": 1}}


def _events(model: str) -> list[tuple[str, dict]]:
    """The server-sent events of one short streamed message."""
    start = {**_message(model), "content": [], "stop_reason": None}
    return [("message_start", {"type": "message_start", "message": start}),
            ("content_block_start", {"type": "content_block_start", "index": 0, "content_block": {"type": "text", "text": ""}}),
            ("content_block_delta", {"type": "content_block_delta", "index": 0, "delta": {"type": "text_delta", "text": ANSWER}}),
            ("content_block_stop", {"type": "content_block_stop", "index": 0}),
            ("message_delta", {"type": "message_delta", "delta": {"stop_reason": "end_turn", "stop_sequence": None},
                               "usage": {"output_tokens": 1}}),
            ("message_stop", {"type": "message_stop"})]


class MessagesStandIn:
    """`with MessagesStandIn() as s:` then run the CLI with ANTHROPIC_BASE_URL = s.url; afterwards s.requests
    holds (method, path without its query, body) for each request, and s.bodies the message requests' bodies."""

    def __init__(self):
        self.requests: list[tuple[str, str, dict | None]] = []
        self._lock = threading.Lock()
        outer = self

        class Handler(BaseHTTPRequestHandler):
            def log_message(self, *args):  # quiet
                pass

            def _body(self) -> dict | None:
                n = int(self.headers.get("Content-Length") or 0)
                raw = self.rfile.read(n) if n else b""
                if (self.headers.get("Content-Encoding") or "").lower() == "gzip":
                    import gzip
                    raw = gzip.decompress(raw)
                try:
                    return json.loads(raw) if raw else None
                except ValueError:
                    return None

            def _send(self, code: int, payload: dict) -> None:
                data = json.dumps(payload).encode()
                self.send_response(code)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(data)))
                self.end_headers()
                self.wfile.write(data)

            def do_POST(self):
                body = self._body()
                path = self.path.split("?", 1)[0]
                with outer._lock:
                    outer.requests.append(("POST", path, body))
                model = (body or {}).get("model") or "standin"
                if path.endswith("/count_tokens"):
                    return self._send(200, {"input_tokens": 1})
                if not path.endswith("/v1/messages"):
                    return self._send(404, {"type": "error", "error": {"type": "not_found_error", "message": "stand-in"}})
                if not (body or {}).get("stream"):
                    return self._send(200, _message(model))
                self.send_response(200)
                self.send_header("Content-Type", "text/event-stream")
                self.send_header("Cache-Control", "no-cache")
                self.end_headers()
                for name, data in _events(model):
                    self.wfile.write(f"event: {name}\ndata: {json.dumps(data)}\n\n".encode())
                self.wfile.flush()
                self.close_connection = True

            def do_GET(self):
                path = self.path.split("?", 1)[0]
                with outer._lock:
                    outer.requests.append(("GET", path, None))
                self._send(404, {"type": "error", "error": {"type": "not_found_error", "message": "stand-in"}})

        self._server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        self._server.daemon_threads = True
        self._thread = threading.Thread(target=self._server.serve_forever, daemon=True)

    @property
    def url(self) -> str:
        return f"http://127.0.0.1:{self._server.server_address[1]}"

    @property
    def bodies(self) -> list[dict]:
        """The bodies of the requests for a message, in order (a count of tokens is not one)."""
        with self._lock:
            return [b for m, p, b in self.requests if m == "POST" and p.endswith("/v1/messages") and isinstance(b, dict)]

    def __enter__(self) -> "MessagesStandIn":
        self._thread.start()
        return self

    def __exit__(self, *exc) -> None:
        self._server.shutdown()
        self._server.server_close()


# A stand-in for OpenAI's Responses API (ported from the level-1 pipeline, 8 December 2026) ----------------------
def message(text: str) -> dict:
    """An output item of the Responses API: a message of the assistant."""
    return {"type": "message", "id": "msg_standin", "role": "assistant", "status": "completed",
            "content": [{"type": "output_text", "text": text, "annotations": []}]}


def function_call(name: str, arguments: dict, call_id: str = "call_standin") -> dict:
    """An output item of the Responses API: a call of one of the request's function tools."""
    return {"type": "function_call", "id": f"fc_{call_id}", "call_id": call_id, "name": name,
            "arguments": json.dumps(arguments), "status": "completed"}


def script_call(code: str, call_id: str = "call_standin") -> dict:
    """A call of the Codex CLI's script tool (its code mode), which runs JavaScript over the nested tools."""
    return {"type": "custom_tool_call", "id": "ctc_standin", "call_id": call_id, "namespace": "functions", "name": "exec",
            "input": code, "status": "completed"}


def _decode(raw: bytes, encoding: str | None) -> bytes:
    if encoding == "zstd":  # the Codex CLI compresses requests to OpenAI's own servers; to another address it does not
        import zstandard

        return zstandard.ZstdDecompressor().decompressobj().decompress(raw)
    if encoding == "gzip":
        import gzip

        return gzip.decompress(raw)
    return raw


class ResponsesStandIn:
    """A stand-in for OpenAI's Responses API on this machine: no model, no network beyond 127.0.0.1. It answers
    every POST .../responses with scripted output items, as the API's event stream, and keeps what it was sent.
    Two uses: the codex backend asks the Codex CLI what it would send a model before a run trusts it with one
    (core/open_lane/codex_backend.py, the isolation check), and the tests drive the real HTTP paths against it.

        with ResponsesStandIn(lambda body, k: [message("ok")]) as s:
            ... point a client at s.url ...
            s.requests        every request's JSON body, in order
    """

    def __init__(self, answer, usage: dict | None = None, model: str | None = None):
        """answer(body, k) gives the output items of the k-th request (from 0), or an (http status, text) pair."""
        self.answer, self.requests, self.headers = answer, [], []
        self.usage = usage or {"input_tokens": 100, "input_tokens_details": {"cached_tokens": 0}, "output_tokens": 10,
                               "output_tokens_details": {"reasoning_tokens": 0}, "total_tokens": 110}
        self.model = model
        outer = self

        class Handler(BaseHTTPRequestHandler):
            def log_message(self, *args):
                pass

            def _json(self, status: int, obj) -> None:
                data = json.dumps(obj).encode()
                self.send_response(status)
                self.send_header("content-type", "application/json")
                self.send_header("content-length", str(len(data)))
                self.end_headers()
                self.wfile.write(data)

            def do_GET(self):
                self._json(200, {"object": "list", "data": []})

            def do_POST(self):
                raw = self.rfile.read(int(self.headers.get("content-length") or 0))
                try:
                    body = json.loads(_decode(raw, self.headers.get("content-encoding")))
                except Exception:
                    body = {}
                if not self.path.rstrip("/").endswith("/responses"):
                    return self._json(404, {"error": {"code": "not_found", "message": "the stand-in answers /responses only"}})
                with outer.lock:
                    k = len(outer.requests)
                    outer.requests.append(body)
                    outer.headers.append({name.lower(): value for name, value in self.headers.items()})
                out = outer.answer(body, k)
                if isinstance(out, tuple):
                    return self._json(out[0], {"error": {"code": "standin", "message": out[1]}})
                rid = f"resp_standin_{k}"
                done = {"id": rid, "object": "response", "status": "completed", "model": outer.model or body.get("model"),
                        "output": out, "usage": outer.usage}
                events = [{"type": "response.created", "response": {"id": rid, "object": "response", "status": "in_progress", "output": []}}]
                for i, item in enumerate(out):
                    events.append({"type": "response.output_item.added", "output_index": i, "item": item})
                    events.append({"type": "response.output_item.done", "output_index": i, "item": item})
                events.append({"type": "response.completed", "response": done})
                self.send_response(200)
                self.send_header("content-type", "text/event-stream")
                self.send_header("cache-control", "no-cache")
                self.end_headers()
                for ev in events:
                    self.wfile.write(f"event: {ev['type']}\ndata: {json.dumps(ev)}\n\n".encode())
                    self.wfile.flush()

        self.lock = threading.Lock()
        self.server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        self.server.daemon_threads = True
        self.url = f"http://127.0.0.1:{self.server.server_address[1]}/v1"
        self.thread = threading.Thread(target=self.server.serve_forever, daemon=True)

    def __enter__(self):
        self.thread.start()
        return self

    def __exit__(self, *exc):
        self.server.shutdown()
        self.server.server_close()
        self.thread.join(timeout=5)
