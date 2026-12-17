module

public import PathPrinting.Decision
public import PathPrinting.Frame

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.CutPlan.Entries

open SimpleGraph Hash Direction
variable {V I : Type} [Fintype V] {G : SimpleGraph V} {Q : CutPlan G}
  {σ : Q.Seeds} {r L : ℕ} {E : Q.Entries σ I} {c : V → ℕ}
  {p : I → Option I} {f : V ↪ Bits r} {τ : Fin L → Seed r}

/-- Proof-side log of the processing decisions. The root is a checkpoint
with known destination, and therefore has no direction code. -/
structure Archive (E : Q.Entries σ I) (c : V → ℕ) (p : I → Option I)
    (f : V ↪ Bits r) (τ : Fin L → Seed r) where
  par : I → Option I
  tag : I → Option (Code r L)
  exit : I → V × V
  links : E.Links par p (fun i => (p i).isNone || (tag i).isSome)
  first : ∀ i, p i = none → (E.level i).val = 0 ∧ tag i = none
  decide : ∀ i v, p i = some v →
    Decision f c τ G (E.net v) (E.net i) (E.pin i) Q.target (exit i) (tag i)

namespace Archive

variable (D : E.Archive c p f τ) {i u v : I}

def marked (i : I) := (p i).isNone || (D.tag i).isSome

def nearest (i : I) := if D.marked i then i else (p i).getD i

lemma parentless (h : D.par i = none) : p i = none := by
  rw [D.links.inheritPtr i,h]
  rfl

lemma parent (h : D.par i = some u) : p i = some (D.nearest u) := by
  have hl := D.links.inheritPtr i
  rw [h] at hl
  rw [hl,Option.bind_some,nearest,marked]
  cases p u <;> cases D.tag u <;> rfl

lemma unmarked (hp : p i = some v) (hn : D.marked i = false) : D.tag i = none := by
  simpa [marked,hp] using hn

lemma payload (hp : p i = some v) {a : Code r L} (ht : D.tag i = some a) :
    a.index < 2^r ∧ 2^a.index.size * E.mass c i ^ 2 ≤ 2^45 * E.mass c v ^ 2 := by
  have h := D.decide i v hp
  rw [ht,Decision] at h
  obtain ⟨_,j,U,B,hc⟩ := h
  have hr := (D.links.ancestor hp).1.2
  have hvol := hc.2.2.2.1
  rw [(region_masses _ _ _ _ _ _).1,← zone_congr hr] at hvol
  exact ⟨hc.2.1,hvol⟩

def account (hQ : Q.Valid) (hr : Q.rootOK σ) (hc : ∀ z, 1 ≤ c z)
    (ht : Q.Tagged σ f c τ) : E.Account c p f τ where
  par := D.par
  coded := D.marked
  exit := D.exit
  links := D.links
  valid := hQ
  root := hr
  positive := hc
  tagged := ht
  skip i v hp hn := by
    have h := D.decide i v hp
    rw [D.unmarked hp hn,Decision] at h
    exact h

/-- The recursion stack stores only the remaining-child counters and
tags. On descent the counter includes the child currently being visited. -/
inductive Live : I → List (Frame r L) → Prop
  | root {i rem} (h : D.par i = none) (hr : rem ≤ 1 + Q.L*Q.N^16) :
      Live i [⟨rem,D.tag i⟩]
  | push {i u rem s} (rest : Live u s) (h : D.par i = some u) (hr : rem ≤ 1 + Q.L*Q.N^16) :
      Live i (⟨rem,D.tag i⟩ :: s)

variable {D} {s : List (Frame r L)}

theorem Live.depth (h : D.Live i s) : s.length = (E.level i).val + 1 := by
  induction h with
  | root h _ => rw [(D.first _ (D.parentless h)).1]; rfl
  | push _ h _ ih => rw [List.length_cons,ih,(D.links.step _ _ h).1]

end Archive
end PathPrinting.Forest.CutPlan.Entries
