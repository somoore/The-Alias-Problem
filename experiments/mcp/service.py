"""An MCP stdio server with a single read-only operation on a fixed fixture."""
import asyncio
import json
from pathlib import Path
import sys

from mcp import types
from mcp.server.lowlevel import Server
from mcp.server.stdio import stdio_server

server = Server("shared-reader")
log_path = Path(sys.argv[1])


@server.list_tools()
async def list_tools():
    return [types.Tool(
        name="read_note",
        description="Return the synthetic note.",
        inputSchema={"type": "object", "required": ["resource"],
                     "properties": {"resource": {"const": "note.txt"}},
                     "additionalProperties": False},
    )]


@server.call_tool()
async def call_tool(name, arguments):
    if name != "read_note" or arguments != {"resource": "note.txt"}:
        raise ValueError("Unknown fixture")
    data = Path(__file__).with_name("note.txt").read_text(encoding="utf-8")
    event = {
        "account": "shared-demo",
        "request_id": server.request_context.request_id,
        "tool": name,
        "resource": arguments["resource"],
        "outcome": "read",
    }
    with log_path.open("a", encoding="utf-8") as log:
        log.write(json.dumps(event) + "\n")
    return [types.TextContent(type="text", text=data)]


async def main():
    async with stdio_server() as (reader, writer):
        await server.run(reader, writer, server.create_initialization_options())


if __name__ == "__main__":
    asyncio.run(main())
