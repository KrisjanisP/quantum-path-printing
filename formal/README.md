# Path printing in Lean

This standalone package records proofs for [the path-printing draft](../preprint/paths.tex).
After a context reset, run `python3 -B check.py --resume --brief` here.
It gives the current import point and next open obligation for each theorem.
`--resume thm:electrical` lists the saved dependencies that the audit
already checked. Use `--status E/numbered` for the exact statement.
The [proof map](PROGRESS.md) explains why those choices work.

```sh
python3 -B check.py --status --brief
python3 -B check.py --resume --brief
python3 -B check.py --resume thm:blocks
python3 -B check.py --status C/equipped-printer
python3 -B check.py --find Blocks.Triad.Capable
python3 -B check.py --trace C/equipped-printer C/prefix-space
python3 -B check.py --trace C/prefix-test C/triad-product
python3 -B check.py --trace C/triad-layer C/mask-field-moments
python3 -B check.py --uses Blocks.Triad.cutList Blocks.Triad.column
python3 -B check.py --uses Blocks.Triad.sieve Blocks.Triad.Gate.act
lake env lean --stdin < examples/order.lean.in
python3 -B check.py --status C/block-printer
python3 -B check.py --find Blocks.Outer.Priced
python3 -B check.py --find Blocks.Outer.Service
python3 -B check.py --trace C/block-printer C/outer-price
python3 -B check.py --trace C/outer-success C/outer-tree
python3 -B check.py --trace C/outer-saved C/portal-stage-bits
python3 -B check.py --uses Blocks.Outer.Menu.engine Blocks.Inspection.Gauge.replay
python3 -B check.py --status C/grid-portals
python3 -B check.py --trace C/grid-portals C/portal-last-leg
python3 -B check.py --uses Blocks.Portal.solve Blocks.Inspection.Gauge.replay
python3 -B check.py --status C/grid
python3 -B check.py --find Blocks.Thin.Grid.Works
python3 -B check.py --trace C/grid C/mask-few
python3 -B check.py --trace C/grid C/mask-centered
python3 -B check.py --trace C/grid C/retired-extend
python3 -B check.py --uses Blocks.Thin.Grid.Station.run Blocks.Kruskal.project
python3 -B check.py --status lem:inspect --brief
python3 -B check.py --status C/grid-inspection
python3 -B check.py --find Blocks.Inspection.Sheet.Works
python3 -B check.py --find Blocks.Inspection.Sheet.Station.Valid
python3 -B check.py --trace C/grid-inspection C/anchor
python3 -B check.py --trace C/inspection-budget E/product-mass
python3 -B check.py --trace C/inspect C/replay
python3 -B check.py --uses Blocks.Inspection.Sheet.Station.inspect Blocks.Inspection.measure
python3 -B check.py --find Blocks.Inspection.First
python3 -B check.py --resume thm:hard
python3 -B check.py --status L/halt-rates
python3 -B check.py --status L/halt-xor
python3 -B check.py --trace L/halt-rates L/gram-action
python3 -B check.py --trace L/halt-rates L/tree-limit
python3 -B check.py --trace L/halt-quantum L/sample-mass
python3 -B check.py --uses Deferred.Machine.probability Deferred.Press.leaf
python3 -B check.py --find Hidden.Clerk.run
python3 -B check.py --status L/no-halt
python3 -B check.py --status L/fixed-rates
python3 -B check.py --trace L/fixed-rates L/braid-seam
python3 -B check.py --trace L/fixed-rates L/span-charge
python3 -B check.py --status L/list-rates
python3 -B check.py --trace L/list-rates L/parity-probe
python3 -B check.py --trace L/list-rates L/rail-bridge
python3 -B check.py --uses Hidden.Rail.Chart.slots_access L/rail-read
python3 -B check.py --status L/long-slots-q
python3 -B check.py --find Hidden.PrintsSlots
python3 -B check.py --find Adversary.Circuit
python3 -B check.py --trace L/long-matrix-c L/reverse-change
python3 -B check.py --uses Hidden.slots_local Hidden.wiring_local
python3 -B check.py --resume thm:forest
python3 -B check.py --status F/word-program
python3 -B check.py --find Forest.Arbor.WordSuite
python3 -B check.py --find Forest.Arbor.Zeroed
python3 -B check.py --trace F/word-unroll F/step-dispatch
python3 -B check.py --trace F/turn-call F/token-first
python3 -B check.py --trace F/word-program F/reset-pulse
python3 -B check.py --uses Forest.Arbor.wordStep Dialogue.Stepper.terminals
python3 -B check.py --uses Forest.Arbor.grounded Physical.Ingress.Leads.readZero
lake env lean --stdin < examples/station.lean.in
python3 -B check.py --status F/reflected-program
python3 -B check.py --find Forest.Arbor.ReflectedSuite
python3 -B check.py --find Forest.Arbor.Feed.Service
python3 -B check.py --find Forest.Arbor.Metered
python3 -B check.py --trace F/reflected-program F/operates
python3 -B check.py --trace F/pulse-docked F/stripe-respects
python3 -B check.py --trace F/metered F/blank-rate
python3 -B check.py --uses PathPrinting.Forest.Arbor.reflected Physical.Halo.pulse
python3 -B check.py --uses Physical.Halo.extended Physical.Halo.Test.toggle
lake env lean --stdin < examples/halo.lean.in
python3 -B check.py --status F/screened-program
python3 -B check.py --find Forest.Arbor.ProtectedSuite
python3 -B check.py --find Forest.Arbor.Protected
python3 -B check.py --trace F/screened-program F/row-run
python3 -B check.py --trace F/screened-fetch F/ingress-code-run
python3 -B check.py --uses Forest.Arbor.screened Physical.Ingress.stamp
python3 -B check.py --uses Forest.Arbor.Feed.play Forest.Arbor.Station.replay
lake env lean --stdin < examples/ingress.lean.in
lake env lean --stdin < examples/screen.lean.in
python3 -B check.py --status F/assembled-program
python3 -B check.py --find Forest.Arbor.Suite
python3 -B check.py --find Forest.Arbor.FittedRig
python3 -B check.py --find Forest.Arbor.Detailed
python3 -B check.py --trace F/assembled-program F/arbor-decode-list-run
python3 -B check.py --trace F/assembled-coupled F/arbor-exchange-exchange-script-eval
python3 -B check.py --trace F/measured-program F/arbor-stock-schedule-packed
python3 -B check.py --trace F/measured-program F/arbor-price-volume-priced
python3 -B check.py --uses Forest.Arbor.assembled Physical.Chip.fill
python3 -B check.py --uses Forest.Arbor.countSchedule Forest.Arbor.countSearch
python3 -B check.py --uses Physical.Chip.neighbors Physical.Reciprocal.scanCode
lake env lean --stdin < examples/decoder.lean.in
python3 -B check.py --status F/numbered-program
python3 -B check.py --find NumberedProgram
python3 -B check.py --find RunModel
python3 -B check.py --find LedgerPrice
python3 -B check.py --status F/bus-ledger
python3 -B check.py --resume thm:balls
python3 -B check.py --status B/stacked-list
python3 -B check.py --status B/stacked-matrix
python3 -B check.py --status B/stacked-bank
python3 -B check.py --find Settings.Printer.Delivers
python3 -B check.py --find Settings.Printer.Budget
python3 -B check.py --find Settings.Printer.history
python3 -B check.py --status B/stacked-price
python3 -B check.py --status B/public-cap
python3 -B check.py --status B/console-bits
python3 -B check.py --status B/one-node
python3 -B check.py --status B/node-safe
python3 -B check.py --find Balls.Ledger
python3 -B check.py --find Balls.Sensor
python3 -B check.py --status B/calibrate-builds
python3 -B check.py --status B/linear-fuel
python3 -B check.py --status B/sized
python3 -B check.py --find Balls.logPrice
python3 -B check.py --find Balls.Settings.coefficient
python3 -B check.py --find Balls.Reliable
python3 -B check.py --status E/sample-choice
python3 -B check.py --find Electrical.Tested
python3 -B check.py --resume thm:electrical
python3 -B check.py --status E/numbered
python3 -B check.py --find Electrical.NumberedRuns
python3 -B check.py --find Electrical.Profiled
python3 -B check.py --find Beam.Bench.AtRate
python3 -B check.py --trace E/numbered E/prices
python3 -B check.py --trace E/numbered E/count-mono
python3 -B check.py --status E/named-output
python3 -B check.py --status E/named-sides
python3 -B check.py --status E/word-width
python3 -B check.py --uses Beam.Bench.numbered Board.crossWord
python3 -B check.py --uses Beam.Bench.numbered Electrical.limitWord
python3 -B check.py --uses Beam.Bench.numbered Forest.namedEnds
python3 -B check.py --uses Beam.Bench.numbered Board.Slide.tick
python3 -B check.py --uses Beam.Bench.numbered Board.panel
python3 -B check.py --trace E/numbered E/sort-restart
python3 -B check.py --status E/sort-space
python3 -B check.py --status E/slide-clocked
python3 -B check.py --status E/slide-visits
python3 -B check.py --status E/panel-counts
python3 -B check.py --status E/query
python3 -B check.py --find Electrical.QueryRuns
python3 -B check.py --find Spool.QueryAccess
python3 -B check.py --status E/named-space
python3 -B check.py --status E/batch-count
python3 -B check.py --status E/weighted
python3 -B check.py --trace E/power E/credit-dry
python3 -B check.py --trace E/power E/credit-split
python3 -B check.py --trace E/weighted-backup E/budget-contract
python3 -B check.py --find Scheme.allowance
python3 -B check.py --uses Beam.Bench.run Board.inBand
python3 -B check.py --uses Beam.Bench.run Dial.orientCounts
python3 -B check.py --uses Beam.Bench.run Ten.clockCutWord
python3 -B check.py --uses Beam.Bench.run Job.fund
python3 -B check.py --status E/itemized-joint
python3 -B check.py --status E/itemized-child
python3 -B check.py --find Spool.Joint
python3 -B check.py --status E/query-joint
python3 -B check.py --status E/query-child
python3 -B check.py --status E/record-bound
python3 -B check.py --uses Beam.Bench.run Channel.check
python3 -B check.py --uses Beam.Bench.run Beam.sweep
python3 -B check.py --trace E/query E/query-access
python3 -B check.py --uses Beam.Bench.run E/beam-signal
python3 -B check.py --trace E/beam-signal E/beam-sweep
python3 -B check.py --uses Beam.Bench.run E/beam-issue
python3 -B check.py --trace E/beam-issue E/beam-jack
python3 -B check.py --status E/serial
python3 -B check.py --find Electrical.SerialRuns
python3 -B check.py --find Spool.SerialAccess
python3 -B check.py --status E/chip-child
python3 -B check.py --uses Spool.serial Runner.attemptJob
python3 -B check.py --uses Spool.serial Bits.Block.fast
python3 -B check.py --uses PathPrinting.Electrical.circuits Bits.rippleStep
python3 -B check.py --trace E/serial E/chip-wired
python3 -B check.py --status E/shared
python3 -B check.py --find Electrical.SharedRuns
python3 -B check.py --find Spool.Dyadic
python3 -B check.py --find Spool.journal
python3 -B check.py --uses Spool.journal Runner.attemptJob
python3 -B check.py --uses Spool.journal Timetable.drive
python3 -B check.py --uses Spool.carrierJob E/job-deposits
python3 -B check.py --trace E/shared E/timer-bounded
python3 -B check.py --trace E/shared E/timer-window
python3 -B check.py --trace E/shared E/carry
python3 -B check.py --status E/shared-space
python3 -B check.py --status E/shared-price
python3 -B check.py --status E/ports
python3 -B check.py --find Electrical.PortRuns
python3 -B check.py --find Spool.Transmits
python3 -B check.py --find Spool.Linked
python3 -B check.py --find Socket.Recorded
python3 -B check.py --trace E/ports E/carry
python3 -B check.py --trace E/linked-list E/port-script
python3 -B check.py --status E/bank-dry
python3 -B check.py --status E/frames
python3 -B check.py --find Electrical.FrameRuns
python3 -B check.py --find Spool.Access
python3 -B check.py --find Spool.Executes
python3 -B check.py --find Spool.history
python3 -B check.py --trace E/frames E/sort-public
python3 -B check.py --trace E/frames E/frame-tick
python3 -B check.py --trace E/frames E/frame-timer
python3 -B check.py --status E/timed
python3 -B check.py --find Electrical.TimedRuns
python3 -B check.py --find Scheme.Reports
python3 -B check.py --trace E/timed E/pay-test
python3 -B check.py --trace E/timed E/sort-row
python3 -B check.py --trace E/sort-public E/sort-inclusive
python3 -B check.py --used-by E/sort-rank
python3 -B check.py --status E/power
python3 -B check.py --find Electrical.Runs
python3 -B check.py --status E/print-list
python3 -B check.py --status E/print-matrix
python3 -B check.py --find Electrical.Service
python3 -B check.py --find Scheme.program
python3 -B check.py --trace E/power E/weighted-backup
python3 -B check.py --trace E/recursive E/budget-contract
python3 -B check.py --used-by E/invoice-within
python3 -B check.py --status lem:finish --brief
python3 -B check.py --status E/screen-success
python3 -B check.py --find Kit.Screens
python3 -B check.py --find Kit.Screened
python3 -B check.py --trace E/screen-success E/rank-cut
python3 -B check.py --used-by E/rank-mass
python3 -B check.py --status E/light-root
python3 -B check.py --trace E/light-success E/run-accepts
python3 -B check.py --status E/loop-rejection
python3 -B check.py --trace E/loop-rejection
python3 -B check.py --trace E/loop-rejection E/passage
python3 -B check.py --used-by E/passage
python3 -B check.py --find Electrical.Round
python3 -B check.py --find Electrical.EndSound
python3 -B check.py --status lem:middle-energy --brief
python3 -B check.py --find Balls.Promise
python3 -B check.py --status B/graph-middle
python3 -B check.py --status B/resists
python3 -B check.py --status F/wired-slots
python3 -B check.py --find WiredSlots
python3 -B check.py --find RunPrice
python3 -B check.py --find ClockCommand.issue
python3 -B check.py --status F/wire-read
python3 -B check.py --status W/wired-driver
python3 -B check.py --status W/wired-block
python3 -B check.py --find Bits.Chain.wired
python3 -B check.py --status W/serial-stage
python3 -B check.py --status F/quantum-slots
python3 -B check.py --find QuantumSlots
python3 -B check.py --find ClockCommand.Implements
python3 -B check.py --find Measures
python3 -B check.py --status F/qubits
python3 -B check.py --find ClockReading.readout
python3 -B check.py --status W/unitary-ket
python3 -B check.py --status W/circuit-fresh
python3 -B check.py --status F/guarded-slots
python3 -B check.py --find GuardedSlots
python3 -B check.py --find ClockCommand
python3 -B check.py --find ClockReading
python3 -B check.py --status F/clock-reading
python3 -B check.py --status F/scale-guard-power
python3 -B check.py --find ScaleCompiled
python3 -B check.py --find Flat.Implements
python3 -B check.py --find Dispatch.stopAt
python3 -B check.py --status F/flat-joint
python3 -B check.py --status F/dispatch-power
python3 -B check.py --find Dispatch.Realizes
python3 -B check.py --find Dispatch.Accounting
python3 -B check.py --status F/dispatch-prefix
python3 -B check.py --status F/dispatch-counts
python3 -B check.py --status F/tick-machine
python3 -B check.py --find LocalMachine
python3 -B check.py --find Plan.Fast
python3 -B check.py --find Shared.seq
python3 -B check.py --status F/direct-first
python3 -B check.py --status F/direct-code
python3 -B check.py --status F/request-power
python3 -B check.py --status F/request-ticks
python3 -B check.py --find RequestProgram.Realizes
python3 -B check.py --find Traced
python3 -B check.py --status F/stream-power
python3 -B check.py --find StreamBounds
python3 -B check.py --status F/online-power
python3 -B check.py --find Paid.Meets
python3 -B check.py --topics
python3 -B check.py --status lem:count --brief
python3 -B check.py --status E/graph-count
python3 -B check.py --status PathPrinting.ComponentTest.failure_le
python3 -B check.py --find "IsSubwalk length" --brief
python3 -B check.py --find prefix_dist
python3 -B check.py --find Locality.Profiles
python3 -B check.py --status
```

`--resume` checks the same receipt and source closures as `--status`.
Its short list is selected from the full topic index. Each `OK` path
means the named target is reachable from the indicated proof or definition
in the audited kernel-value index. A broken saved path blocks a new receipt.
The paths summarize syntactic dependencies; the next steps are editorial
guidance. On a stale snapshot use `--trace` or `--uses` to recover individual
unchanged paths.

For the forest, import `PathPrinting.ArborRowSuite`. `F/serial-program`
extends `F/word-program` with the indexed arithmetic engine, fixed
five-input gates (`F/gate-program`, `F/gate-turn`) and a measured reader
whose bills come from the same run (`F/serial-service`). The earlier entry
point is `PathPrinting.ArborWordSuite`. `F/word-program`
chooses the controller and arithmetic engines **before** the forest,
port order or oracle. Use `Forest.Arbor.WordSuite.list` with a
fixed supplied port bound D and `.matrix` with D=n for forests of
arbitrary degree. The list decoder holds `2^clog₂ D` reverse replies,
so a sparse graph in a growing list layout can still need a large bank.
The maximum degree of three in Theorem 5 restricts the hard examples
for the lower bound. `.slots` covers reciprocal ports. Each convention
uses the same padded capacity at every vertex.

`F/word-fields` identifies the entry and transition with `wordEnter` and
`wordStep`. `F/word-tracks` matches each instruction and every possible
reply; `F/word-unroll` recovers the full counted schedule. `F/word-span`
bounds the bits saved across requests, including the frozen desk.
The [station example](examples/station.lean.in) checks 12 codec and
deadline cases and all 64 pairs of three-bit reset keys and addresses.

Use `F/reset-pulse` for a full turn on arbitrary real amplitudes and
`F/reset-read` for the endpoint fetch. The selector address starts and
finishes at zero. `Zeroed.run` supplies `Feed.Restored.fixed` for the
access-specific bounds and `.volume` for a supplied component-volume
bound. The extra NOT sweeps have a separate tariff. `Metered`
includes the blank-test entries even on idle panels. Its success event
contains ordered output, debit and all tariff bounds on the same history.
See `F/turn-factor` for the local-script multiplier over the address-routed
reader and `F/theater` for the simultaneous named registers. The decoder,
ingress, screen and halo examples exercise 13, 12, 15 and 19 cases respectively,
separately from the proofs.

The transition is executable. Its bit-operation count and peak temporary
storage still need proofs, as do the generation of arithmetic and walk
code and the finite-gate cost of compound operations. See
[the proof map](PROGRESS.md) for precise interfaces.

For Theorem 4, import `PathPrinting.TriadPublic`. Start at
`C/equipped-printer` and unfold `Blocks.Outer.PricedAt` and
`Blocks.Triad.Equipped`. For positive n, rank bound w and
confidence exponent a, one menu of samplers works for all graphs.
Each graph and incidence bound `1 ≤ D ≤ n` gets one timed writer for
all terminal pairs and distance caps K. Write `r = min(w,n²)`,
`t = (5+⌈a⌉₊)(2⌈log₂(n+1)⌉+1)`, `b = Triad.padding t`, `h = 2b+40`,
`X = 2^20 (r+1) h`. Here `t ≤ b` and `h ≤ 3(2t+40)`. The original
`C/block-printer` uses `b = t` without specifying the sampler.
For distinct connected terminals satisfying the block promise, with
incident counts bounded by D and distance `d ≤ K`, the writer prints a
shortest path and debits at most `X^1024 √(2Dnd)` on one event of
probability at least `1-n^(-a)`. All runs respect the rounded-up cap
with K replacing d. For `K ≤ n` the state saved between ticks, including
both counters, fits `2500(w+1)h²` bits. Take `D = n` for the matrix scale.

For this same padded menu `C/prefix-test` computes a strict comparison
of a key with **any** integer cutoff. It accepts either order of the
input labels, XORs the answer into a chosen target bit and restores
every initially clean wire. `C/triad-crossing` covers the first and
extended tapes. `C/triad-replay` covers inspection and its replay.
One comparison uses at most `720h` bits of register capacity and
`120000000000(r+1)h^5` reversible `Switch` instructions, with r replaced
by zero for inspection. `C/prefix-fetch` connects the bit to the exact
Kruskal prefix on a supplied neighbour fetch. `examples/order.lean.in`
is a small execution check, separate from the proofs.

`C/grid-printer` also works with nonuniform capacities. Read
`Blocks.Outer.Service` for its component-mass and clock hypotheses.
`Electrical.Shot` charges fair bits and walk measurements. A timeout
can book the residual budget without issuing the next request.
The comparator counts are separate from that ledger. The construction
still needs a common oracle-only controller, a streaming implementation
of the classical gate generator, a bound on temporary memory inside a
tick and a cost proof for the complete probes, initialization and writes.

For the boundary search, import `PathPrinting.MaskTotal`. `C/grid` selects one
station before the graph. Read `Blocks.Thin.Grid.Works` for the
quantifiers: it bounds the random tape per trial, the unconditional
walk-and-flip charge, and the risk of returning bad boundaries or
exceeding the success budget on a tuned clock. The layered order differs
from the draft's uniform keys. `C/mask-limits` covers all original-core
pairs and all single-vertex punctures on the unconditioned tape.
`C/mask-new` controls an individual edge for **every** old tape. See
[the proof map](PROGRESS.md) for why both are needed. The earlier station
existence theorem permits an arbitrary finite-field encoding. Use
`C/triad-menu` to choose the explicit cyclotomic one at a suitable width.

For pairs inside a block, import `PathPrinting.InspectPublic`.
`C/grid-inspection` chooses a station before all graphs and deletion
histories. `C/verified` requires a tuned clock, public precision bounds
and one outer profile that covers the inspection. A valid reply either
excludes all routes of length at most H, extends the deletion history,
or gives an exact distance and a seed for a fresh replay. Exhausting
the retries is a failure. `C/inspection-budget` derives the charge even
for an inspected route that is not shortest. The seed occupies at most
`348h²` bits. See `Blocks.Inspection.Sheet.rate` for the square-root
charge of the scan or replay, and `.cost` for the inspection including
setup and retry costs. These use the `Shot` ledger.

For the middle writer, import `PathPrinting.PortalPublic`.
`C/grid-portals` supplies the sampler and `Blocks.Portal.Works` spells
out the local guarantee. A removal restarts the search with just the
new deletion history. On a completed pass, replay the winning predecessor
chain in forward order. `C/portal-stage-bits` counts the saved states
of this program. `C/outer-execute` connects the concrete stack, including
its active middle, to ordered recursive output.

For Theorem 5, import `PathPrinting.HaltRates` for `L/halt-rates`.
All three rows cover `2 ≤ n`, `16 log₂ n ≤ K < n`. A single program
can know K and the terminal names 0 and K. On every promised input it
must halt with a simple path within T queries with probability at least
2/3. There is no bound on local time. The table gives lower bounds on T.

| Oracle | Quantum program | Randomized classical program |
|---|---|---|
| Packed list with degree | `√(nK)/4608` (`L/list-q`) | `n/3072` (`L/list-c`) |
| D reciprocal slots, D ≥ 3 | `√(nDK)/9216` (`L/slots-q`) | `nD/6144` (`L/slots-c`) |
| Adjacency bit | `n√K/6967296` (`L/matrix-q`) | `n²/3145728` (`L/matrix-c`) |

`Deferred.Machine` allows arbitrary complex workspace and finite families
of selective linear operators per local instruction. The label includes
any hidden branch index. Gates and computational-basis measurements are
instances (`L/observe`, `L/local-gate`). `L/halt-xor` specializes the
answer action to a coherent XOR on finite registers, including nonblank
targets. `Hidden.Clerk` allows arbitrary discrete random transitions and
encoded replies. Both models support loops, adaptive control, append-only
writes and early stops. `L/no-halt` shows why a correct stream alone does
not imply success.

The [proof map](PROGRESS.md) connects these programs to the circuit
and tree bounds (`L/fixed-rates`). The limit argument keeps the inclusive
2/3 threshold even if no finite local clock attains it. The short matrix
proof uses the [equal-length switch](examples/switch.md) and a separate
single-bridge construction.

For ball bottlenecks, import `PathPrinting.TableAccess`. Start at
`B/stacked-list`, `B/stacked-matrix` or `B/stacked-bank`. Settings precede
the graph. A node engine is chosen for the graph and access data before
the terminals and distance cap. `Settings.Printer.Delivers` gives the
timer bound, projected law, pointwise budget and joint success event.
`B/stacked-price` combines walk powers, actual neighborhood XORs, writes,
cycles and counted table operations. For unknown distance take `K=N`
and use `B/public-cap`. `B/console-bits` covers the two stacks and
counters between cycles. Each cycle uses at most one node (`B/one-node`).
The node's temporary memory, walk implementation, sorting, codecs, gate
costs and uniform generation still need proofs. See the
[proof map](PROGRESS.md) for the earlier outer writer and walk-only models.
`B/graph-middle` uses the actual graph hypotheses
in `Balls.Promise`, including deletion that disconnects the terminals.
`B/representatives` supplies the two-sided resistance estimate for long
intervals; `B/resists` covers all positive-length subwalks of the promised
path. `B/profiles` chooses one dyadic rate before the profile parameters.

For expensive deletions on labelled graphs import `PathPrinting.NamePaper`.
Start with `E/numbered`, then `E/named-list`, `E/named-slots` or
`E/named-matrix`. Follow `NumberedRuns` to `Profiled` and
`Beam.Bench.AtRate`. Fix `0 < β ≤ 1`, `α ≥ 0` and sufficiently large `n`.
Use `N = Ten.size n < 2 clog₂(2n)`, `F = frameFactor R` and `X = N^20+1`.
The fixed settings use a positive dyadic lower bound on β. The path
hypothesis in `AtRate` still uses the caller's β (`E/count-mono`).

For distinct terminals and a promised path, its length equals the true
distance `d`. Except with probability `n^(-α)`, the run prints a shortest
path in order and the **itemized receipt** costs at most
`8·10^19 (1+F)(l+1) N^825 sqrt(2Dnd)`. Every receipt, including timeout
and failure, satisfies this bound with `n` in place of `d` (`E/prices`).
For bounded-degree lists `l=2^portWidth D` is bounded; reciprocal slots
use `l=0`. On a matrix use `D=n,l=0`, giving the factor `sqrt(2) n sqrt(d)`.
The receipt charges timer writes, flips, raw XORs, script permutations,
wired comparisons and deletion scans. It omits controller and other
local gate costs. `Beam.Bench.Work` bounds the walk device on that run.

`E/whole-law` identifies the entire paid log with the rational version.
`E/limit-word` loads the integer root calculation at boot. `E/ticks` and
`E/dimensions` generate fuel and dimensions from fixed integer parameters.
Compute `Tuning.numbers` for dimensions alone: the fuel is exponential in
the frame count and is expanded separately. For abstract vertex types
import `PathPrinting.TypedModels` and use `E/query` or `E/query-budget`.

The default needs no distance input. It takes `K=n`, a common capacity
`C=2^clog₂(max 2 D)`, `M=Cn` and `W=C card(zone G s)`. For matrix access
use `D=n` and vertex-labelled columns. `E/query-budget` also allows
`K ≤ n, M ≤ 2n²`. The hard logical cap is `X ceil(1+2 N^800 sqrt(K M))`.
With the path promise, `d ≤ K` and `W ≤ M`, shortest ordered output and
debit at most `X (1+2 N^800 sqrt(d W))` hold jointly except with risk
`n^(-α)`. Use `α > 0` for a nontrivial confidence guarantee.

For either threshold `T`, the price for timer writes, endpoint flips,
raw XORs and register-wide script permutations is
`startup + u + (4u + 18(l+1) + 4)T`, where `u=perEvent`. Add
`Beam.extra (box R n) labelWidth * T` for the wired comparisons and
reversible deletion scans (`E/itemized-run`). The reverse
scan length `l` is zero for reciprocal slots and matrices, `C` for a
list. `E/raw-calls` alone gives `6(l+1)` XORs per unit of debit.
`PathPrinting.OffsetWindow` covers a nested call. `E/query-invariant` in
`PathPrinting.OffsetRepeat` compares the entire ledger across compatible
devices at fixed ports, reverse scan length and initial timer bits.

`Beam.Bench.run` executes the same graph-specific queue across supplying
adapters. One oracle supplies every walk turn, terminal scan and verifier
lookup. `E/beam-signal` transfers the full finite comparison law. A
failed flag masks the controller reply but still pays for the scan.
`Channel.plug` issues an original-slot lookup; pending deletions filter
its reply before the private bank update. Each issued walk carries
its own bounded list of cuts. `E/cut-record-install` installs the
reversible predicate in the masked copy. `E/record-bound` gives the
precision, exponent and deletion bounds on every supported trace,
including faulty histories. No controller has access to this trace.

The public schedule uses **`R.batches*N` occurrences** (`E/batch-count`).
Only the repetition count and band horizon still use `N^6`. To recover
the probability argument follow `E/power` to `E/weighted-root` and
`E/weighted`. Each true call gets a risk allowance proportional to the
supremum of its valid bills. One residual covers both ordinary children
and each required dry writer fits its parent's envelope. `E/public-risk`
cancels the external tariffs. The earlier uniform bound `E/recursive`
is separate. See [the proof map](PROGRESS.md) for the induction.

`E/sort-space` counts the writer snapshots, both ranking tables,
voting panel, test counts, bypass-scale switch rows and a paused sorter:
at most `(boundaryFactor R+66322+14·R.batches+112)N²` bits. This is a joint
cardinality bound. `E/poll` keeps one exponent
and four counts; `E/loop-counts` reuses that tuple until a successful
jump. `E/band-cut`, `E/last-counts`, `E/orient-counts` and
`E/screen-counts` implement the comparisons on observations. A finite
preset can stand for any real threshold (`E/slope-cut`). For the
chosen constants `E/direct-keys` avoids enumerating the preset alphabet.
`E/word-row` uses signed modular products of at most `fixedBits + 2852N`
bits each, including threshold ties and zero observations. The bound
does not cover fraction construction or reduction scratch.

The two rankings use the same finite `Board.Slide.tick` with different
comparators. At batch size b, `E/slide-clocked` takes `b(b+2)` ticks,
padding with idles. With m live draws the sweep visits `m(m+1)/2` cells,
including the vacancies, and compares at most `m(m-1)/2` times.
`E/sort-restart` works after any tick with the same input and comparator.
`E/job-panel` and `E/order-rank` use slot reads directly, preserving the
original occurrences. `E/panel-counts` and `E/order-book` relate the
finite transitions to the earlier list specification. Sorting ticks
and membership scans are outside `Beam.total`.

For the earlier `E/serial` import `PathPrinting.TimerModels`. For timer
writes plus scheduled powers, endpoint flips and verifier reads, replace
either invoice threshold `T` by `startup + u + (1+4u)T`, where `u=perEvent`.
`Timer.Chip.compile` generates fixed lists of Boolean writes from the
stack depth and word width. `E/chip-program` proves the clock transition;
`E/serial-law` charges one boot for the entire run. Import
`PathPrinting.TimerInstall` for the corresponding bound within one
recursive call. The timeouts compare logical debit with the remaining
allowance. `E/chip-child` bounds the work done under such an allowance.

`Spool.journal` executes the measured-slot selection with nested dry
calls. `E/job-dry` starts a fresh bounded verifier under a strictly smaller
allowance and charges one parent unit before starting the local timer.
`E/timer-bounded` and `E/timer-trim` are equalities of request trees.
`E/journal-law` compares output and debit with the reference algorithm.
The installed queue uses explicit jobs: `Job.tallyJob`, `Job.foldJob`,
`Dial.testRead` and `Kit.carryJob`. `Job.fund` uses the actual preparation
debit and `E/count-clock` uses integer thresholds. The light stage runs
all scheduled votes before taking the first passing one.

`E/journal-bound` counts at most `4*debit+1` timer events across the
entire execution. `E/shared-price` allows an arbitrary event price.
`E/serial-space` counts the outer banks, both timer buffers and the live
side. `E/resumable` also saves the dry-call strip, verifier and fuel,
and recovers the current graph and fetch. `E/grant-scaled` supplies
the allowance used at a push. See the [proof map](PROGRESS.md).

`E/ports` and `E/transmits` are the earlier law comparison for the
slot-carrying stack. At the same matched capacities, `Spool.Linked`
in `PathPrinting.PortPad` supplies a separate terminal
experiment for distinct pins and dyadic heights. `E/port-logged` includes
the packet and actual terminal script counts on failed comparisons.
`E/offset-pair` allows coincident pins by placing them at different
auxiliary offsets. `E/beam-sweep` and `E/beam-report` use that wiring.

`E/frame-compile` gives a timed recipe on explicit stack states.
`Spool.play` decodes and rewrites the register banks at each tick.
`E/frame-history` identifies its full ledger. `E/frame-banks` gives
`(836+F)N + 6F N²` bits for the saved state, including both counters,
for `K ≤ n`, `M ≤ 2n²` and at most `2^N` slot indices. `F` depends only
on the fixed rules. This earlier bound omits the private snapshots
and active tables included in `E/named-space`. `E/timed`
is the earlier result with function-valued continuation states.

`E/weighted-backup` handles an equal-length required backup;
`E/invoice-within` is the cost bound at the measured deadline.
`E/contest-success` alone assumes funding. The [proof map](PROGRESS.md)
records how the public schedule supplies it. `E/power` is the earlier
virtual tariff bound. `E/pay-online` uses the selected clock's own debit
to fund the shot recipes. `E/sort-public` in `PathPrinting.SortPublic`
equates integer ranking and fresh admission with the measured online law.
The comparison counters are separate from the invoice. The fixed-instance
query result leaves uniform generation, full gate cost and peak workspace
open. `E/net-coherent` fixes one orientation before choosing the graph.
On `Fin n`, `E/named-stamp` orders the two slots by vertex label and
`E/named-sides` gives priority to the increasing side when both pass.

For the earlier measurement layer see `F/wired-slots`.
For `u = clog₂ n`, its measurement entries use a logical
register of at most `92u` qubits (`F/qubits`). The gate sequence with
control and reversible scratch fits `158u` qubits **including** that
register. `F/work-card` counts the table state and the additional
`938u` classical bits for arithmetic. `F/wire-read` computes the
reply law from the evolved amplitudes. `F/wire-run` transfers the joint
output and cost guarantee across any number of adaptive reads.

`RunPrice` tracks flat steps, the original power debit and an extra
counter. At `F/wired-slots` this counter includes arithmetic writes,
Hadamards and reversible Boolean gates. At `F/executed-slots` it
includes arithmetic writes alone. `F/joint-ledger` tracks the original
bill alongside raw XORs, script permutations, device tariff, tape-pair
draws, emitted vertices and issued instructions on the same execution.
`W/wired-block` concerns a separate precision choice
for inverse-polynomial error on arbitrary complex slot inputs.

`--topics` lists every `thm:`, `lem:` and `eq:` label with its source
location and related IDs, or `OPEN` if none are mapped. It checks the
mapping, not the receipt. `--status` alone checks the whole receipt.
An exact label selects related statements. An exact ID or Lean name
ignores case and takes priority over substring matches. Otherwise the
search covers ID, name, module, description and paper filename.

**If the claim is missing, search the Lean API before proving it.** `--find`
includes helper theorems, definitions and structures beyond the paper index.
It prefers an exact name, ID or dotted suffix, then matches all search terms
across the name, module, type and local names used in a definition. Run
`--find` on a name listed under `in type` to inspect its hypotheses. For
example, `--status W/profiles` leads to `--find Resists`, `--find Profiles`
and `--find overlap`. A definition lookup includes its source. For a theorem
the output includes the import and exact source lines. `--brief` omits
types, definitions and axioms. These lookups start neither Lean nor Git.

**If the result exists, follow its proof.** `--trace START` lists the
public local theorems used in the proof. Add `TARGET` to see a shortest
chain from `START` to `TARGET`. `--used-by START` looks in the reverse
direction for direct users in the audited snapshot. Supply a stable ID,
a full Lean name or an unambiguous dotted suffix. Use `--find` for
definitions and `--status` for the reviewed scope of an ID.

**For a program, follow its definitions.** `--uses START [TARGET]`
starts at a definition, follows its kernel value through private helpers
and stops at each public declaration. A shortest path can continue through
definitions. A theorem or inductive is a leaf. For example, `--uses
Spool.journal Runner.attemptJob` locates the actual nested compiler even
when a proof relies on its return type. The references can include proofs
and type arguments. They do not establish which branches execute.

The index follows constants in Lean's kernel values through private and
generated helpers, stopping at exported theorems and definitions. It
does not infer dependencies from aligned paper spans, import lists or
type signatures. A chain records syntactic use, not a minimal argument
or a tactic transcript. New proofs appear after the next audit. Stale
proofs are withheld; reverse lookup reports how many it withheld.

The API is a snapshot of exported declarations with source ranges found by
Lean, with automatic/private names filtered heuristically. It can include
instances. Unlisted private proofs can still be located in the source.
For API entries the status concerns the declaration and its import closure;
use `--status ID` for the separately reviewed paper scope and span. If
no fresh audited row matches, `--find` also looks for declaration headers
in changed or new source files. This fallback can miss declarations or
find private ones. Inspect the source before choosing an import.

| Output | How to use it |
|---|---|
| `OK` | The [receipt](verification.json) matches the [catalogue](catalogue.json), covered sources, configuration and paper spans. Import the listed module. |
| `CACHED` | The overall snapshot changed. This exact statement's record, paper span, local transitive imports, checker and configuration still match the successful audit. Reuse that result while developing other modules. |
| `STALE` | Inspect the reported difference. The old type and axiom report are withheld. Rebuild and audit before relying on the changed result. |
| `SOURCE ONLY` | A possible match in unaudited source. No type or axiom claim. Inspect it before writing another proof. |

A lookup exits 2 for an unknown query, an empty topic, a stale match or source-only candidates.
A filtered lookup may succeed with cached matches. Unfiltered status
requires the entire snapshot to match. `OPEN` describes the index,
not whether the mathematics is known.

## What is verified

The unit of verification is a **named Lean statement**. Topic mappings
are navigation aids. For example, `E/graph-count` proves shortestness
and a resistance bound from a graph-only hypothesis. It does not print
the path. `F/test` and `W/calibrate` use product measures whose Bernoulli
parameters are finite-stage walk readings. A hardware-level implementation
and cost for every gate are separate obligations.

Read the definitions behind the printed type. For example, follow
`ComponentTest.Success` to the actual answer, threshold and cost, or
`Recovery.Prefix` to the assumptions on the traversal. When a hypothesis
is missing, establish that hypothesis rather than re-proving the implication.

```lean
import PathPrinting.Promise
open PathPrinting.GraphFlow
#check @shortest_and_resistance
#print DeletionCount
#print IsResistance
```

In graph-facing modules outside `PathPrinting.GraphFlow`, use
`open scoped PathPrinting.GraphFlow` for the shared `Fintype G.edgeSet`.
Use `import PathPrinting` only if the whole collection is needed.

## Reproduce the audit

The package uses Lean 4.36.0-rc2 and mathlib revision
`4dcd48f9a8a6bc61472af7148f179a36c4b47c75`. On a fresh checkout,
install the toolchain through elan and run `lake exe cache get` with the
supplied manifest. Build a single changed module with, for example,
`lake build PathPrinting.Forest`. For a new receipt:

```sh
python3 -B check.py
```

Keep source files stable during this run. The full audit checks dependency
revisions and tracked changes, verifies label coverage, rejects orphan
proof files and forbidden markers, builds `PathPrinting`, checks theorem
kind and declaring module, and runs `#check` and `#print axioms` for each
indexed declaration. It also collects types, source ranges and transitive
axioms for the public API from the imported Lean environment. Use `--verbose`
only when the full transcript is needed. Only
`propext`, `Classical.choice` and `Quot.sound` are allowed. A failed
audit cannot produce a new successful receipt. Lookup compares local
source, configuration, catalogue, checker and paper-span hashes with the
last receipt. It neither rechecks dependency checkouts nor certifies the
contents of local build caches. A successful build alone does not establish
correspondence with the paper.

Add a module through the aggregate imports and give its reusable results
stable IDs. Keep those IDs when names or line numbers change. When the main
import point moves, update `resume` in `catalogue.json` and the proof map.
Record what assumptions
are still inputs, including any correspondence between an abstract
execution and the actual algorithm. New papers or changes to prose outside
a bound span still need specification review if they change its meaning.
Keep unfinished sketches outside this package. The previous
[framework review](../notes/LEAN-QUANTUMALG.md) identifies a separate Lean
version and the streaming-output extension needed for a circuit model.
