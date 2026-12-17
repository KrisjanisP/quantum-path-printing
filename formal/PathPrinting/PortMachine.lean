module

public import PathPrinting.PortOnline
public import PathPrinting.FramePay

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Spool
open Paid SimpleGraph Ten

variable {V I : Type} [Fintype V] [DecidableEq V] {G D : SimpleGraph V}
  {a : Fetch V I} {f : V → V → I} {l : List I} {F : Feed V I} {d : ℕ}

def carrier (G : SimpleGraph V) (c : V → ℕ) (F : Feed V I) (R : Rules) (g n d : ℕ) :
    Runner V I (State V I d) :=
  let C := driver R g n
  runner (fun j D a x y =>
    let r := carrier G c F R g n j.val
    C.A.carry G D x y R c F (256*size n^80) (C.issue G c x y)
      (r.attempt D a x y C.A.b.n)) C.fee
termination_by d
decreasing_by exact j.isLt

omit [Fintype V] in
theorem step_congr {u v : Menu V I d} (hd : D ≤ G) (ha : Numbering D a f)
    (h : ∀ j E b x y, E ≤ G → Numbering E b f → u j E b x y = v j E b x y) :
    step u D a = step v D a := by
  funext s
  rcases s with ⟨_|⟨x,y⟩,ls,hls⟩
  · rfl
  simp only [step]
  split
  · rfl
  split
  · rw [h _ _ _ _ _ ((graph_le D ls).trans hd) (ha.stack ls)]
  · rfl

variable (c : V → ℕ) (R : Rules) (g n : ℕ)
  (hf : ∀ E, E ≤ G → Reads F E f) (hl : ∀ i, i ∈ l)

private theorem setup (G : SimpleGraph V) (F : Feed V I) (l : List I) (d : ℕ) :
    let u := carrier G c F R g n d
    let v := machine G c l R g n d
    u.start = v.start ∧ u.fuel = v.fuel ∧ u.fee = v.fee := by
  dsimp only
  rw [carrier,machine]
  exact ⟨rfl,rfl,rfl⟩

include hf hl

/-- Every data-stack transition agrees, including on faulty histories.
Both recursive branches and each fresh dry invocation use the original
numbering in their own filtered graph. No schedule accuracy is needed. -/
theorem carrier_writer (d : ℕ) (hd : D ≤ G) (ha : Numbering D a f) :
    (carrier G c F R g n d).writer D a = (machine G c l R g n d).writer D a := by
  induction d using Nat.strong_induction_on generalizing D a with
  | ind d ih =>
    rw [carrier,machine]
    dsimp only [runner]
    apply congrArg (fun w : Scribe (Arrow V I) (State V I d) => w.surcharge 1)
    apply step_congr hd ha
    intro j E b x y he hb
    let C := driver R g n
    let u := carrier G c F R g n j.val
    let v := machine G c l R g n j.val
    have ht : u.attempt E b x y C.A.b.n = v.attempt E b x y C.A.b.n := by
      funext m e r k
      obtain ⟨hs,hk,hfee⟩ := setup c R g n G F l j.val
      dsimp only [u,v,Runner.attempt]
      rw [ih j.val j.isLt ((E.deleteEdges_le _).trans he) (hb.delete k.val),hs,hk,hfee]
    rw [ht]
    exact C.A.carry_eq G E x y R c (hf E he) hb hl v _ _

theorem carrier_attempt (d : ℕ) (hd : D ≤ G) (ha : Numbering D a f) (x y : V) (b m : ℕ) :
    (carrier G c F R g n d).attempt D a x y b m =
      (machine G c l R g n d).attempt D a x y b m := by
  funext e r k
  obtain ⟨hs,hk,hfee⟩ := setup c R g n G F l d
  dsimp only [Runner.attempt]
  rw [carrier_writer c R g n hf hl d ((D.deleteEdges_le _).trans hd) (ha.delete k.val),hs,hk,hfee]

theorem carrier_source (d : ℕ) (hd : D ≤ G) (ha : Numbering D a f) (x y : V) :
    source D a x y (carrier G c F R g n d) =
      source D a x y (machine G c l R g n d) := by
  rw [source,source,carrier_writer c R g n hf hl d hd ha,(setup c R g n G F l d).1]

end PathPrinting.Electrical.Spool
