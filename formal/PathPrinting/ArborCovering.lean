module

public import PathPrinting.ArborTraversal
public import PathPrinting.ArborTurnCost

@[expose] public section
namespace PathPrinting.Physical.Ingress

variable {n u p r l d k : ℕ} {A T Z G R : Type}
  {h : n ≤ 2^u} {B : Adapter (Fin n) A p r l}
  {P : Selector.Pinout u B} {C : Chip h B T Z}
  (L : Leads P C) (F : Guard u G R) (s : Fin n)
  (J : Panel n u p d) (O : Selector.Label u p → Word r)

def Leads.output : Reader.Counts × (Word d → Option (Sym2 (Fin n))) :=
  let t := L.reader F s J
  let f := t.read.run (fun y => O y.1)
  ((f.1,f.2.1),fun x =>
    let z := f.2.2 true (ready d r l (x,zero d),t.home)
    J.finish h x z.1.1.2)

noncomputable section
variable {keep : Fin n → Fin n → Bool} (mark : Fin n → Bool)

theorem Leads.output_eq (keep : Fin n → Fin n → Bool) :
    L.output F s J O = (L.reader F s J).decode (J.face h keep mark) (fun y => O y.1) := by
  rw [output,J.finish_eq h keep mark]
  rfl

private theorem cross_expands {q : ℕ} (hd : d ≤ 27*u) :
    Script.Expands (factor u p l k)
      (Script.free (A := Selector.Label u p) (cross d r l))
      (exchangeScript (Socket Z R u p q) d r l) := by
  simp only [Script.Expands,exchangeScript_count,exchangeScript_length,Script.free,Script.count,
    List.length_cons,List.length_nil,mul_zero,Nat.add_zero,zero_add,mul_one,factor]
  exact ⟨trivial,by omega⟩

theorem Leads.refines [Fintype Z] (hc : C.Fits) (hf : F.Agrees h keep)
    (hd : d ≤ 27*u) (hk : F.gates.length ≤ k) :
    (P.reader s (J.face h keep mark)).Refines (L.reader F s J) (J.face h keep mark)
      O (fun y => O y.1) (factor u p l k) := by
  apply L.transfer F s mark hc hf O J
  · cases J with
    | idle => exact ⟨rfl,Nat.zero_le _⟩
    | live q pins =>
      have he := L.fetch_expands F s q keep hc hd hk
      exact (he.append (cross_expands (q := q) (Z := Z) (R := R) hd)).append he
  · cases J with
    | idle => exact ⟨rfl,Nat.zero_le _⟩
    | live q pins => exact L.fetch_expands F s q keep hc hd hk

end
end PathPrinting.Physical.Ingress
