module

public import PathPrinting.ArborUnpack
public import PathPrinting.ArborElastic
public import PathPrinting.ArborExchange
public import PathPrinting.IndexScript

@[expose] public section
namespace PathPrinting.Physical

namespace Script
variable {A C X : Type} {r l d m : ℕ}

def Expands (m : ℕ) (s : Script A X r l d) (t : Script C X r l d) : Prop :=
  t.count = s.count ∧ t.length + m*s.count ≤ s.count + m*s.length

theorem Expands.append {s s' : Script A X r l d} {t t' : Script C X r l d}
    (h : Expands m s t) (h' : Expands m s' t') : Expands m (s++s') (t++t') := by
  refine ⟨by rw [count_append,count_append,h.1,h'.1],?_⟩
  simp only [count_append,List.length_append,Nat.mul_add]
  have h₁ := h.2
  have h₂ := h'.2
  omega

theorem Expands.within {s : Script A X r l d} {t : Script C X r l d}
    (h : Expands m s t) (O : A → Word r) (W : C → Word r) :
    Reader.Within m ((s.run O).1,(s.run O).2.1) ((t.run W).1,(t.run W).2.1) := by
  have hs := s.run_length O
  have ht := t.run_length W
  have hc := h.2
  rw [← hs,← ht,run_calls,run_calls,h.1,Nat.mul_add] at hc
  exact ⟨by simp only [run_calls,h.1],by dsimp only; omega⟩

end Script

namespace Chip
open Selector (Pinout)
variable {n u p r l d : ℕ} {A T Z I : Type} {h : n ≤ 2^u} {B : Adapter (Fin n) A p r l}
  (C : Chip h B T Z) (P : Pinout u B) (s : Fin n) (keep : Fin n → Fin n → Bool)

def factor (u p l : ℕ) := 2*(delay u p l+1)+27*u

/-- Read-only numeric bus projection. The request is shared by the address
selectors and by the decoder. -/
def inlet (P : Pinout u B) (req : Word d → Request (Fin n) p) :
    Selector.Wiring (Word d) u p r l :=
  ⟨P.wires.first ∘ req,P.wires.rest ∘ req⟩

abbrev Aux (Z : Type) (u p d : ℕ) := Plug (Selector.Label u p) Z d

def pull (q : ℕ) : Track (Selector.Label u p) Z (u+1+(p+q)) r l :=
  let req := busRequest h p q s
  let get := (inlet P req).load n (P.address (B.first (s,0)))
  C.wrap req (busDeliver h p q keep) get

def reader : Panel n u p d → Reader (Aux Z u p d) d r l
  | .idle => ⟨(Selector.blank (P.address (B.first (s,0))),C.dock _),[],[]⟩
  | .live q _ =>
    let b := C.pull P s keep q
    ⟨(Selector.blank (P.address (B.first (s,0))),C.dock _),
      b ++ exchangeScript _ _ _ _ ++ b,b⟩

variable {C} [Fintype Z] (f : C.Fits)

include f in
theorem Fits.wrap_expands (req : Word d → Request (Fin n) p)
    (place : Word d → Option (Request (Fin n) p) → Word d)
    (t : Script I (Word d) r l d) (copy : Bool → Equiv.Perm (Bay d r l))
    (hd : d ≤ 27*u) :
    Script.Expands (factor u p l) (t ++ Script.free copy ++ t.inverse) (C.wrap req place t) := by
  obtain ⟨hc,hl⟩ := C.wrap_size req place t
  have ht : t.count ≤ t.length := by
    have ht := t.run_length (fun _ => zero r)
    rw [Script.run_calls] at ht
    omega
  have hf : 2*(C.code.length+1)+d ≤ factor u p l := by
    have := f.gates
    unfold factor
    omega
  have hp : (1:ℕ) ≤ factor u p l := by unfold factor; omega
  have hq := Nat.mul_le_mul_right (t.length-t.count) hp
  rw [one_mul,Nat.mul_sub] at hq
  have hs := Nat.mul_le_mul_left (factor u p l) ht
  simp only [Script.Expands,hc,hl,Script.count_append,Script.count_inverse,Script.length_inverse,
    List.length_append,Script.free,Script.count,List.length_cons,List.length_nil,Nat.mul_add,
    Nat.mul_one,Nat.mul_zero]
  constructor <;> omega

noncomputable section
variable (q : ℕ)
local notation "size" => u+1+(p+q)
local notation "enc" => bus (indexLabel h) p q
local notation "a₀" => B.first (s,0)

include f in
theorem Fits.pull_expands (hd : size ≤ 27*u) :
    Script.Expands (factor u p l) (P.fetch enc s keep a₀) (C.pull P s keep q) := by
  have he : busRequest h p q s = Adapter.redirect enc s := funext (busRequest_eq h p q s)
  rw [pull,he]
  exact f.wrap_expands _ _ ((P.feed enc s).load n (P.address a₀))
    (fun b => (B.batch enc s keep b).copy) hd

include f in
theorem Fits.pull_eval (O : Selector.Label u p → Word r) (b : Bool)
    (x : Bay size r l) (a : Selector.Label u p) :
    (C.pull P s keep q).eval (fun y => O y.1) b (x,a,C.dock size) =
      let v := (P.fetch enc s keep a₀).eval O b (x,a)
      (v.1,v.2,C.dock size) := by
  have he : busRequest h p q s = Adapter.redirect enc s := funext (busRequest_eq h p q s)
  rw [pull,he]
  refine f.wrap_eval _ _ ((P.feed enc s).load n (P.address a₀))
    (fun j => (B.batch enc s keep j).copy) ?_ O b x a
  intro j u v ys
  rw [busDeliver_eq]
  rfl

end
end Chip
end PathPrinting.Physical
