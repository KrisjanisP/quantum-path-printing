module

public import PathPrinting.ArborPocket
public import PathPrinting.ArborMicroVote
public import PathPrinting.ArborMicroProbe
public import PathPrinting.ArborMicroLabel

@[expose] public section
namespace PathPrinting.Forest.Arbor

open Terminal Search

namespace ProbeCodec

/-- The unit accumulator, the two nesting tags, and the ballot/reply fields. -/
abbrev scanTailSpan (w : ℕ) := 0+(1+(1+((w+(w+(1+1)))+(1+1))))

def scanPocket {S : Type} {s : ℕ} (state : Pocket S s) (n u : ℕ)
    (hn : n+1 ≤ 2^(10*u)) : Pocket (ScanToken S n) (s+scanTailSpan (10*u)) :=
  let trials := Pocket.fin (n+1) (10*u) hn
  let ballot := trials.pair (trials.pair Pocket.boolean.opt)
  let reply := ballot.pair Pocket.boolean.opt
  state.pair (Pocket.unit.pair reply.opt.opt)

abbrev readSpan (w : ℕ) := (1+(w+(1+w)))+(1+(1+w))

def readPocket (N n u : ℕ) (hn : n+1 ≤ 2^(10*u))
    (hj : terminalIndex N+1 ≤ 2^(10*u)) :
    Pocket (CountReadState (terminalIndex N) n) (readSpan (10*u)) :=
  let clock := Pocket.fin (probeLimit N+1) (10*u) hj
  let trials := Pocket.fin (n+1) (10*u) hn
  (clock.pair trials.opt).opt.pair trials.opt.opt

abbrev labelSpan (w : ℕ) := (w+1)+(1+(1+(1+(w+w))))

def labelPocket {V : Type} {G : SimpleGraph V} (Q : Search G) (r u : ℕ)
    (hc : Q.K+2 ≤ 2^(10*u)) (hr : r ≤ 10*u) :
    Pocket (Q.CountLabelScanState r) (labelSpan (10*u)) :=
  let clock := (Pocket.fin (Q.K+2) (10*u) hc).pair Pocket.boolean
  let level := Pocket.fin (r+1) (10*u)
    ((Nat.succ_le_succ hr).trans (Nat.succ_le_of_lt Nat.lt_two_pow_self))
  let low := Pocket.fin (2^r) (10*u) (Nat.pow_le_pow_right (by decide) hr)
  clock.pair (level.pair low).opt.opt.opt

end ProbeCodec

open ProbeCodec

abbrev scaleSpan (u : ℕ) := (1+(10*u+readSpan (10*u)))+scanTailSpan (10*u)

def scalePocket (N n u : ℕ) (hn : n+1 ≤ 2^(10*u)) (hj : terminalIndex N+1 ≤ 2^(10*u))
    (hs : Terminal.scaleCap N+1 ≤ 2^(10*u)) : Pocket (ScaleToken N n) (scaleSpan u) :=
  let scale := Pocket.fin (Terminal.scaleCap N+1) (10*u) hs
  scanPocket (scale.pair (readPocket N n u hn hj)).opt n u hn

theorem scaleSpan_le {u : ℕ} (hu : 20 ≤ u) : scaleSpan u ≤ 200*u := by
  dsimp [scaleSpan,readSpan,scanTailSpan]
  omega

abbrev rootSpan (u : ℕ) := readSpan (10*u)+scanTailSpan (10*u)

def rootPocket (N n u : ℕ) (hn : n+1 ≤ 2^(10*u)) (hj : terminalIndex N+1 ≤ 2^(10*u)) :
    Pocket (RootToken N n) (rootSpan u) :=
  scanPocket (readPocket N n u hn hj) n u hn

theorem rootSpan_le {u : ℕ} (hu : 20 ≤ u) : rootSpan u ≤ 200*u := by
  dsimp [rootSpan,readSpan,scanTailSpan]
  omega

abbrev lookupSpan (u : ℕ) := labelSpan (10*u)+scanTailSpan (10*u)

def lookupPocket {V : Type} {G : SimpleGraph V} (Q : Search G) (r n u : ℕ)
    (hn : n+1 ≤ 2^(10*u)) (hc : Q.K+2 ≤ 2^(10*u)) (hr : r ≤ 10*u) :
    Pocket (ScanToken (Q.CountLabelScanState r) n) (lookupSpan u) :=
  scanPocket (labelPocket Q r u hc hr) n u hn

theorem lookupSpan_le {u : ℕ} (hu : 20 ≤ u) : lookupSpan u ≤ 200*u := by
  dsimp [lookupSpan,labelSpan,scanTailSpan]
  omega

abbrev tagSpan (u : ℕ) :=
  let w := 10*u
  let label := labelSpan w
  let check := label+(1+label)
  let position := label+(1+check)
  (1+(w+position))+scanTailSpan w

def tagPocket {V : Type} {G : SimpleGraph V} (Q : Search G) (r L n u : ℕ)
    (hn : n+1 ≤ 2^(10*u)) (hc : Q.K+2 ≤ 2^(10*u)) (hr : r ≤ 10*u)
    (hL : L ≤ 2^(10*u)) : Pocket (ScanToken (Q.CountCodeState r L) n) (tagSpan u) :=
  let label := labelPocket Q r u hc hr
  let check := label.pair label.opt
  let position := label.pair check.opt
  let code := ((Pocket.fin L (10*u) hL).pair position).opt
  scanPocket code n u hn

theorem tagSpan_le {u : ℕ} (hu : 20 ≤ u) : tagSpan u ≤ 200*u := by
  dsimp [tagSpan,labelSpan,scanTailSpan]
  omega

end PathPrinting.Forest.Arbor
