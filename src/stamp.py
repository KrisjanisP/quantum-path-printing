#!/usr/bin/env python3
"""Append and verify a local, hash-chained run ledger."""

import argparse
import fcntl
import hashlib
import json
import re
import sys
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
LEDGER = ROOT / "results/run-120/ledger.jsonl"
EPOCH = datetime.fromtimestamp(1797202663, timezone.utc)
ZERO = "0" * 64


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True)


def digest(value):
    return hashlib.sha256(canonical(value).encode()).hexdigest()


def project_file(name):
    path = Path(name)
    if path.is_absolute():
        raise ValueError(f"absolute path rejected: {name}")
    resolved = (ROOT / path).resolve()
    if not resolved.is_relative_to(ROOT) or resolved == ROOT:
        raise ValueError(f"path outside project: {name}")
    if resolved == LEDGER.resolve():
        raise ValueError("the ledger cannot hash itself")
    return resolved


def file_hash(path):
    result = hashlib.sha256()
    with path.open("rb") as source:
        for chunk in iter(lambda: source.read(1024 * 1024), b""):
            result.update(chunk)
    return result.hexdigest()


def elapsed_us(timestamp):
    delta = timestamp - EPOCH
    return (delta.days * 86400 + delta.seconds) * 1000000 + delta.microseconds


def load(stream):
    entries = []
    previous = ZERO
    last_time = EPOCH
    for number, line in enumerate(stream, 1):
        try:
            entry = json.loads(line)
            if not isinstance(entry, dict) or set(entry) != {
                "actor", "action", "timestamp", "elapsed_us", "files", "prev", "hash"
            }:
                raise ValueError("invalid fields")
            if line != canonical(entry) + "\n":
                raise ValueError("noncanonical JSON line")
            claimed = entry["hash"]
            payload = {k: v for k, v in entry.items() if k != "hash"}
            if entry["prev"] != previous or claimed != digest(payload):
                raise ValueError("broken hash chain")
            timestamp = datetime.fromisoformat(entry["timestamp"])
            if (timestamp.tzinfo != timezone.utc or
                    timestamp.isoformat(timespec="microseconds") != entry["timestamp"] or
                    timestamp < last_time or type(entry["elapsed_us"]) is not int or
                    entry["elapsed_us"] != elapsed_us(timestamp)):
                raise ValueError("invalid timestamp or elapsed time")
            if (not isinstance(entry["actor"], str) or not entry["actor"].strip() or
                    not isinstance(entry["action"], str) or not entry["action"].strip() or
                    not isinstance(entry["files"], dict)):
                raise ValueError("invalid actor, action, or files")
            for name, value in entry["files"].items():
                if (not isinstance(name, str) or
                        project_file(name).relative_to(ROOT).as_posix() != name or
                        not isinstance(value, str) or not re.fullmatch(r"[0-9a-f]{64}", value)):
                    raise ValueError("invalid file snapshot")
            entries.append(entry)
            previous, last_time = claimed, timestamp
        except (ValueError, TypeError, KeyError, OverflowError) as exc:
            raise ValueError(f"line {number}: {exc}") from exc
    return entries


def verify(entries):
    latest = {}
    for index, entry in enumerate(entries):
        for name, value in entry["files"].items():
            if name in latest:
                print(f"  superseded: {name} (entry {latest[name][0] + 1})")
            latest[name] = (index, value)
        seconds = entry["elapsed_us"] / 1000000
        gap = (entry["elapsed_us"] - entries[index - 1]["elapsed_us"]) / 1000000 if index else 0
        print(f"{index + 1:3} {entry['timestamp']} +{seconds:.3f}s "
              f"(+{gap:.3f}s) {entry['actor']}: {entry['action']}")
    errors = 0
    for name, (_, expected) in latest.items():
        try:
            if file_hash(project_file(name)) != expected:
                raise ValueError("hash mismatch")
        except (OSError, ValueError) as exc:
            print(f"ERROR: {name}: {exc}", file=sys.stderr)
            errors += 1
    print(f"{len(entries)} entries, {len(latest)} final file snapshots, {errors} errors")
    return errors


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("actor", nargs="?")
    parser.add_argument("action", nargs="?")
    parser.add_argument("files", nargs="*")
    args = parser.parse_args()
    if args.verify:
        if args.actor is not None:
            parser.error("--verify takes no positional arguments")
    elif not args.actor or not args.actor.strip() or not args.action or not args.action.strip():
        parser.error("provide an actor and action")

    if not LEDGER.resolve().is_relative_to(ROOT):
        raise ValueError("ledger path outside project")
    if not args.verify:
        LEDGER.parent.mkdir(parents=True, exist_ok=True)
    with LEDGER.open("r" if args.verify else "a+", encoding="utf-8") as stream:
        fcntl.flock(stream, fcntl.LOCK_SH if args.verify else fcntl.LOCK_EX)
        stream.seek(0)
        entries = load(stream)
        if args.verify:
            return bool(verify(entries))
        files = {}
        for name in args.files:
            path = project_file(name)
            files[path.relative_to(ROOT).as_posix()] = file_hash(path)
        now = datetime.now(timezone.utc)
        if now < EPOCH or (entries and now < datetime.fromisoformat(entries[-1]["timestamp"])):
            raise ValueError("clock is before the epoch or last entry")
        entry = {
            "actor": args.actor, "action": args.action,
            "timestamp": now.isoformat(timespec="microseconds"),
            "elapsed_us": elapsed_us(now), "files": files,
            "prev": entries[-1]["hash"] if entries else ZERO,
        }
        entry["hash"] = digest(entry)
        stream.write(canonical(entry) + "\n")
        stream.flush()
        print(f"Appended entry {len(entries) + 1}: {entry['hash']}")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
