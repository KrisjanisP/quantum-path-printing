module

public import PathPrinting.OuterSeek
public import PathPrinting.OuterRadius
public import PathPrinting.OuterFilms

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Outer
open Kruskal Electrical SimpleGraph Locality Balls Paid Inspection Portal Thin.Grid

abbrev Tag (b : ℕ) := Fin (b+1)
abbrev height {b : ℕ} (e : Tag b) : ℕ := 2^e.val
abbrev page (w b : ℕ) (e : Tag b) := Sheet.publicSheet w (height e) b
abbrev field (n w b : ℕ) (e : Tag b) := grid n w (height e) b

variable {n w b : ℕ}

theorem height_le (e : Tag b) : height e ≤ 2^b :=
  Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ e.isLt)

def select (w b i : ℕ) : Option (Tag b) :=
  let j := 2+Nat.clog 2 (w+1)+i
  if h : j < b+1 then some ⟨j,h⟩ else none

theorem select_scale {i : ℕ} (h : scale w i ≤ 2^b) :
    ∃ e, select w b i = some e ∧ height e = scale w i := by
  have he : 2^(2+Nat.clog 2 (w+1)+i) = scale w i := by
    rw [pow_add,pow_add]
    rfl
  have hl : 2+Nat.clog 2 (w+1)+i < b+1 := Nat.lt_succ_of_le
    (le_of_not_gt fun h' => (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) h').not_ge (he.trans_le h))
  exact ⟨⟨_,hl⟩,by simp [select,hl],he⟩

/-- Two order samplers for each possible scale exponent, all chosen
before the graph. Their actual tapes are drawn afresh when used. -/
structure Menu (n w b : ℕ) where
  boundary : ∀ e, (field n w b e).Station
  portal : ∀ e, (page w b e).Station n

theorem menu_exists (hn : n ≤ 2^b) (hw : w+1 ≤ 2^b) : Nonempty (Menu n w b) :=
  ⟨fun e => Classical.choice ((grid_fit hw (height_le e) ⟨_,rfl⟩ n).station),
   fun e => Classical.choice ((Sheet.fit hn hw (height_le e) ⟨_,rfl⟩).exists_station)⟩

abbrev State (n w b : ℕ) (P : Settings) (e : Tag b) := Stage (page w b e) n P

namespace Menu
variable [NeZero n] (z : Menu n w b) (P : Settings) (d : Fin n → ℕ)
    (G : SimpleGraph (Fin n)) (x y : Fin n)

def probe (e : Tag b) : Paid (Option (Tag b × Fin n × Fin n)) :=
  (P.calibrate G d x y (reach n w b*height e)).seq fun a =>
    ((z.boundary e).run (dial P d a.1) G x y (bits b)).send (Option.map (Prod.mk e))

def cut : Paid (Option (Tag b × Fin n × Fin n)) := (gauge P d G x y b).seq fun i =>
  match select w b i with
  | none => ret none
  | some e => z.probe P d G x y e

def engine : Engine (Fin n) (Tag b) (State n w b P) where
  cut := z.cut P d G
  ink e := program (z.portal e) P d G
  beginAt _ := none
  limit e := ticks (page w b e) n+1

theorem middle_eq (e : Tag b) (a b' : Fin n) :
    (z.engine P d G).middle e x y a b' = solve (z.portal e) P d G x y a b' := rfl

end Menu
end PathPrinting.Blocks.Outer
