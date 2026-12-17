module

public import PathPrinting.ArborPocket
public import PathPrinting.ArborDriveStep
public import PathPrinting.ArborRetryStep
public import PathPrinting.ArborEdgeClock
public import PathPrinting.ArborMicroVote

@[expose] public section
namespace PathPrinting.Forest.Search

abbrev FirstToken {V : Type} [Fintype V] {G : SimpleGraph V} (Q : Search G) (n k : ℕ) :=
  Q.CountClockState × Option (CountDriveState V (CountRoundState G n k Q.CountClimbState))

abbrev PollToken (V : Type) (n : ℕ) := Arbor.BallotToken n × Option (Arbor.Flag V)

abbrev SearchToken {N : ℕ} (Q : Search (⊤ : SimpleGraph (Fin N))) (n k u : ℕ) :=
  Dialogue.Stepper.Nested (Q.FirstToken n k) (Fin (2^(400*u)+1)) (PollToken (Fin N) n)

/-- Width obtained by expanding the products and option tags in the
search token, with one `10*u` field per bounded search counter. -/
abbrev searchSpan (u : ℕ) : ℕ :=
  let w := 10*u
  let tally := 1+w
  let sampled := 1+(1+(u+u))
  let orient := tally+(1+tally)
  let judge := tally+(1+(tally+(1+tally)))
  let attempt := orient+(1+judge)
  let check := sampled+(1+attempt)
  let retry := 1+(w+check)
  let climb := w+1
  let branch := (climb+(1+retry))+(1+tally)
  let round := tally+(1+branch)
  let drive := 1+(w+(u+(u+round)))
  let clock := w+1
  let first := clock+(1+drive)
  let ballot := w+(w+(1+1))
  let poll := ballot+sampled
  first+((400*u+1)+(1+(1+poll)))

theorem searchSpan_le {u : ℕ} (hu : 20 ≤ u) : searchSpan u ≤ 600*u := by
  dsimp [searchSpan]
  omega

def searchPocket {N : ℕ} (Q : Search (⊤ : SimpleGraph (Fin N))) (n k u : ℕ)
    (hN : N ≤ 2^u) (hn : n+1 ≤ 2^(10*u)) (hk : k ≤ 2^(10*u))
    (hr : rounds (Fin N) ≤ 2^(10*u)) (hc : Q.K+2 ≤ 2^(10*u)) (hb : Q.b+3 ≤ 2^(10*u)) :
    Pocket (Q.SearchToken n k u) (searchSpan u) :=
  let vertex := Pocket.fin N u hN
  let trials := Pocket.fin (n+1) (10*u) hn
  let tally := trials.opt
  let sampled := (Pocket.wire N u hN).opt.opt
  let orient := tally.pair tally.opt
  let judge := tally.pair (tally.pair tally.opt).opt
  let attempt := orient.pair judge.opt
  let check := sampled.pair attempt.opt
  let retry := ((Pocket.fin k (10*u) hk).pair check).opt
  let climb := (Pocket.fin (Q.b+3) (10*u) hb).pair Pocket.boolean
  let branch := (climb.pair retry.opt).pair tally.opt
  let round := tally.pair branch.opt
  let roundId := Pocket.fin (rounds (Fin N)) (10*u) hr
  let drive := (roundId.pair (vertex.pair (vertex.pair round))).opt
  let clock := (Pocket.fin (Q.K+2) (10*u) hc).pair Pocket.boolean
  let first := clock.pair drive.opt
  let ballot := trials.pair (trials.pair Pocket.boolean.opt)
  let poll := ballot.pair sampled
  let balance := Pocket.fin (2^(400*u)+1) (400*u+1) (by
    rw [pow_succ]
    have hp : 0 < (2:ℕ)^(400*u) := Nat.pow_pos (by decide)
    omega)
  first.pair (balance.pair poll.opt.opt)

end PathPrinting.Forest.Search
