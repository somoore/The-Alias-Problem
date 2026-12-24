"""One synthetic agent instance. Its request contains no caller identity."""
import sys

for trigger in sys.stdin:
    if trigger != "go\n":
        raise ValueError("Unknown trigger")
    print('{"name":"read_note","arguments":{"resource":"note.txt"}}', flush=True)
