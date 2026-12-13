"""Observe the native proof link through the calling interpreter."""
import sys
from pathlib import Path

if __name__ == "__main__":
    sys.path.insert(0, str(Path(__file__).with_name("link-observer") / "python" / sys.platform))
    from link_observer import run

    raise SystemExit(run(__file__, sys.argv[1:]))
