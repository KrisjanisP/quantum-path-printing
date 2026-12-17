#!/usr/bin/env python3
"""Use the project ledger for the separate 2026-12-15 preprint run."""
from datetime import datetime, timezone
import stamp

stamp.LEDGER = stamp.ROOT / "results/preprint/ledger.jsonl"
stamp.EPOCH = datetime.fromtimestamp(1797340852, timezone.utc)

if __name__ == "__main__":
    raise SystemExit(stamp.main())
