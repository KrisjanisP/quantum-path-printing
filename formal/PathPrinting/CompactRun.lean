module

public import PathPrinting.CompactRecipe
public import PathPrinting.RequestTicks

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.RequestProgram

open SimpleGraph Scribe
variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V} {a : ℕ}
  {r : RequestProgram V a} {hr : G.Reachable s t} {c : V → ℕ}
  {k m : ℕ} {x : StreamState V a} {z : Page V}

def tight (r : RequestProgram V a) :
    Scribe.Timed (Instruction V (PairSlot V a)) V (StreamState V a) :=
  fun x m => (r.lower x m).compact

theorem tight_law (r : RequestProgram V a) (x : StreamState V a) (m : ℕ) :
    (r.tight x m).law = (r.lower x m).law := Recipe.compact_law _

theorem Realizes.tight_within (h : r.Realizes hr c) (x : StreamState V a) (m : ℕ) :
    (r.tight x m).Within m := Recipe.compact_within _ _ (h.within x m)

theorem Realizes.tight_execute (h : r.Realizes hr c) (k : ℕ) (x : StreamState V a) (m : ℕ) :
    execute r.tight k x m = (streamStep hr a c).limited k x m :=
  execute_eq (fun x m => (tight_law r x m).trans (h.law x m)) k x m

inductive Counted (r : RequestProgram V a) :
    ℕ → StreamState V a → ℕ → Page V → ℕ → ℕ → Prop where
  | empty (x : StreamState V a) (m : ℕ) : Counted r 0 x m ((some false,[]),0) 0 0
  | abortStep {k m w n : ℕ} {x : StreamState V a} {l : List ℕ}
      (hs : (none,w) ∈ (r.tight x m).law.support)
      (hb : Recipe.Steps (r.tight x m) none l w n) :
      Counted r (k+1) x m ((none,[]),m) 1 n
  | stop {k m w n : ℕ} {x : StreamState V a} {l : List ℕ} {b : Bool}
      (hs : (some (.inl b),w) ∈ (r.tight x m).law.support)
      (hb : Recipe.Steps (r.tight x m) (some (.inl b)) l w n) :
      Counted r (k+1) x m ((some b,[]),w) 1 n
  | more {k m w n ticks nodes : ℕ} {x y : StreamState V a} {l : List ℕ}
      {v : Option V} {z : Page V}
      (hs : (some (.inr (v,y)),w) ∈ (r.tight x m).law.support)
      (hb : Recipe.Steps (r.tight x m) (some (.inr (v,y))) l w n)
      (tail : Counted r k y (m-w) z ticks nodes) :
      Counted r (k+1) x m (keep v z.1,w+z.2) (ticks+1) (n+nodes)

theorem counted_of_ledger {ls : List (List ℕ)} (h : Ledger r.tight k x m z ls) :
    ∃ nodes, Counted r k x m z ls.length nodes := by
  induction h with
  | empty => exact ⟨0, .empty _ _⟩
  | abortStep hs hb =>
    obtain ⟨n, hn⟩ := hb.steps
    exact ⟨n, .abortStep hs hn⟩
  | stop hs hb =>
    obtain ⟨n, hn⟩ := hb.steps
    exact ⟨n, .stop hs hn⟩
  | more hs hb tail ih =>
    obtain ⟨n, hn⟩ := hb.steps
    obtain ⟨nodes, hc⟩ := ih
    exact ⟨n+nodes, by simpa [Nat.add_comm] using Counted.more hs hn hc⟩

theorem Counted.support {ticks nodes : ℕ} (h : Counted r k x m z ticks nodes) :
    z ∈ (execute r.tight k x m).support := by
  induction h with
  | empty => simp [execute, Paid.ret]
  | abortStep hs _ =>
    rw [execute]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨_,hs,by simp⟩
  | stop hs _ =>
    rw [execute]
    exact (PMF.mem_support_bind_iff _ _ _).mpr ⟨_,hs,by simp⟩
  | more hs _ _ ih =>
    rw [execute]
    exact (PMF.mem_support_bind_iff _ _ _).mpr
      ⟨_,hs,(PMF.mem_support_map_iff _ _ _).mpr ⟨_,ih,rfl⟩⟩

theorem counted_iff :
    z ∈ (execute r.tight k x m).support ↔ ∃ ticks nodes, Counted r k x m z ticks nodes := by
  constructor
  · intro h
    obtain ⟨ls, hl⟩ := ledger_support h
    obtain ⟨n, hn⟩ := counted_of_ledger hl
    exact ⟨_, n, hn⟩
  · rintro ⟨_, _, h⟩
    exact h.support

theorem Counted.project {ticks nodes : ℕ} (h : Counted r k x m z ticks nodes)
    (hw : ∀ x m, (r.lower x m).Within m) :
    ∃ ls, Ledger r.lower k x m z ls ∧ ls.length = ticks ∧ nodes ≤ 2*ticks + z.2 := by
  induction h with
  | empty => exact ⟨[], .empty _ _, rfl, by simp⟩
  | @abortStep k m w n x l hs hb =>
    obtain ⟨hn, hb'⟩ := Recipe.compact_steps_bound (r.lower x m) hb
    have hz := Head.one_seed hb'
    have hc := hb'.cost (hw x m)
    refine ⟨[l], .abortStep (by simpa [tight_law] using hs) hb', rfl, ?_⟩
    simp only
    omega
  | @stop k m w n x l b hs hb =>
    obtain ⟨hn, hb'⟩ := Recipe.compact_steps_bound (r.lower x m) hb
    have hz := Head.one_seed hb'
    refine ⟨[l], .stop (by simpa [tight_law] using hs) hb', rfl, ?_⟩
    simp only
    omega
  | @more k m w n ticks nodes x y l v z hs hb tail ih =>
    obtain ⟨hn, hb'⟩ := Recipe.compact_steps_bound (r.lower x m) hb
    have hz := Head.one_seed hb'
    obtain ⟨ls, hl, hlen, hbound⟩ := ih
    refine ⟨l::ls, .more (by simpa [tight_law] using hs) hb' hl, ?_, ?_⟩
    · simp [hlen]
    · simp only
      omega

theorem Realizes.nodes (h : r.Realizes hr c) {ticks nodes : ℕ}
    (run : Counted r k none m z ticks nodes) :
    nodes ≤ 5*z.2 + 8*attempts (Fintype.card V) (a+2) + 4 := by
  obtain ⟨ls, hl, hlen, hn⟩ := run.project h.within
  have ht := (h.ticks hl).2.2.2.2.2
  have ht' := (le_min_iff.mp ht).2
  omega

end PathPrinting.Forest.RequestProgram
