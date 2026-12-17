module

public import PathPrinting.RailLabel
public import PathPrinting.RailLocal

@[expose] public section
noncomputable section
namespace PathPrinting.Hidden.Rail
open Physical Parity

/-- Convert numbers only constrained on adjacent pairs to full reciprocal
answers, including sentinels. Nonedge numbers are ignored. -/
structure Numbering {V : Type} (G : SimpleGraph V) (p : ℕ) where
  val : V → V → ℕ
  fits : ∀ {u v}, G.Adj u v → val u v < 2^p
  unique : ∀ {u v z}, G.Adj u v → G.Adj u z → val u v = val u z → v = z

namespace Numbering
variable {V : Type} {G : SimpleGraph V} {p : ℕ} (a : Numbering G p)

def code (u v : V) : Fin (2^p) :=
  if h : a.val u v < 2^p then ⟨_,h⟩ else 0

theorem code_val {u v : V} (h : G.Adj u v) : (a.code u v).val = a.val u v := by
  simp [code,a.fits h]

def install : Ports G p := by
  classical
  let live := fun (u : V) (i : Fin (2^p)) (v : V) => G.Adj u v ∧ i = a.code u v
  refine ⟨a.code,fun u i =>
    if h : ∃ v, live u i v then some (h.choose,a.code h.choose u) else none,?_⟩
  intro u i v j
  split
  next h =>
    obtain ⟨ha,hi⟩ := h.choose_spec
    constructor
    · intro he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he)
      exact ⟨ha,hi,rfl⟩
    · rintro ⟨hv,he,rfl⟩
      have e := congrArg Fin.val (hi.symm.trans he)
      rw [a.code_val ha,a.code_val hv] at e
      rw [a.unique ha hv e]
  next h => exact iff_of_false (by simp) (fun he => h ⟨v,he.1,he.2.1⟩)

theorem query (u : V) (i : Fin (2^p)) (v : V) (j : Fin (2^p)) :
    a.install.ask u i = some (v,j) ↔ G.Adj u v ∧ i.val = a.val u v ∧ j.val = a.val v u := by
  rw [a.install.spec]
  change G.Adj u v ∧ i = a.code u v ∧ j = a.code v u ↔ _
  apply and_congr_right
  intro h
  rw [Fin.ext_iff,Fin.ext_iff (a := j),a.code_val h,a.code_val h.symm]

end Numbering

structure Banks (b p D : ℕ) : Prop where
  hb : 0 < b
  hd : 3 ≤ D
  hw : 2*b ≤ D
  fits : D ≤ 2^p

theorem Banks.list : Banks 1 2 3 := ⟨by decide,le_rfl,by decide,by decide⟩

theorem Banks.slots {D : ℕ} (hd : 3 ≤ D) : Banks (D/2) (width D) D :=
  ⟨by omega,hd,by omega,Nat.le_pow_clog (by decide) _⟩

namespace Chart
variable {r q b n K p D : ℕ} {hk : K < n} (c : Chart hk r q)

def wiring (a : Banks b p D) (x : Board r q b) : Numbering (c.display x) p where
  val u v := number x (c.f.symm u) (c.f.symm v)
  fits h := (number_lt a.hb a.hd a.hw ((c.displayed x _ _).mp h)).trans_le a.fits
  unique hv hz he := c.f.symm.injective
    (number_inj a.hb ((c.displayed x _ _).mp hv) ((c.displayed x _ _).mp hz) he)

theorem padded (a : Banks b p D) (x : Board r q b) : Padded (c.wiring a x).install D := by
  intro u i hi
  cases h : (c.wiring a x).install.ask u i with
  | none => rfl
  | some z =>
    obtain ⟨ha,he,_⟩ := ((c.wiring a x).query u i z.1 z.2).mp h
    rw [he] at hi
    exact ((number_lt a.hb a.hd a.hw ((c.displayed _ _ _).mp ha)).not_ge hi).elim

theorem packed (x : Board r q 1) : Packed (c.wiring Banks.list x).install.lists := by
  apply packed_of_lt
  intro u v h
  change ((c.wiring Banks.list x).code u v).val < _
  rw [Numbering.code_val _ h,c.degree]
  change number x (c.f.symm u) (c.f.symm v) < _
  rw [single_bank]
  exact rank_lt ((c.displayed _ _ _).mp h)

end Chart
end PathPrinting.Hidden.Rail
