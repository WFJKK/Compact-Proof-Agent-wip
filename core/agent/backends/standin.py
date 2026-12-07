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
