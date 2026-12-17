module

public import PathPrinting.ArborDispatch

@[expose] public section
namespace PathPrinting.Physical.Selector

variable {A : Type} {n u p r l d q : ℕ}

/-- The first and subsequent addresses are presented to the same selector
code. The embedding is also the convention for the supplied XOR. -/
structure Pinout (u : ℕ) (B : Adapter (Fin n) A p r l) where
  fits : n ≤ 2^u
  address : A ↪ Word (u+p)
  wires : Wiring (Request (Fin n) p) u p r l
  lead : ∀ x, pick n (wires.first x) = address (B.first x)
  lane : ∀ x y i, pick n (wires.rest x y i) = address (B.rest x y i)

namespace Pinout

def slots (h : n ≤ 2^u) (p : ℕ) : Pinout u (Adapter.indexed h p) :=
  ⟨h,joined (indexLabel h) p,
    ⟨fun x => (Fin.castLE h x.1,true,zero u,digits p x.2),fun _ _ i => i.elim0⟩,
    pick_indexed h,fun _ _ i => i.elim0⟩

def neighbors (h : n ≤ 2^u) (p : ℕ) : Pinout u (Adapter.indexedList h p) :=
  ⟨h,joined (indexLabel h) p,
    ⟨fun x => (Fin.castLE h x.1,true,zero u,digits p x.2),
     fun x y j => (candidate y,flag y,indexLabel h x.1,digits p j)⟩,
    pick_indexedList h,pick_rest h⟩

def bits (h : n ≤ 2^u) (fallback : Fin n) : Pinout u (Adapter.indexedBit h fallback) :=
  ⟨h,matrix h,
    ⟨fun x => (x.2,true,indexLabel h fallback,indexLabel h x.1),fun _ _ i => i.elim0⟩,
    pick_indexedBit h fallback,fun _ _ i => i.elim0⟩

noncomputable section
variable {B : Adapter (Fin n) A p r l} (P : Pinout u B)
    (enc : Fin n × Loc p q ↪ Word d) (s : Fin n) (retain : Fin n → Fin n → Bool) (home : A)

/-- The request parser still supplies a read-only input to the address
gates. The controlled copy still includes decoding and filtering. -/
def feed : Wiring (Word d) u p r l :=
  ⟨P.wires.first ∘ Adapter.redirect enc s,P.wires.rest ∘ Adapter.redirect enc s⟩

def fetch : Script (Label u p) (Word d) r l d :=
  (P.feed enc s).execute n (P.address home) (fun b => (B.batch enc s retain b).copy)

theorem fetch_size :
    (P.fetch enc s retain home).count = 2*(l+1) ∧
      (P.fetch enc s retain home).length ≤ 2*(l+1) + 4*(l+1)*(4*u+11*(u+p)+6) + 1 := by
  obtain ⟨hc,hl⟩ := (P.feed enc s).execute_size n (P.address home)
    (fun b => (B.batch enc s retain b).copy)
  exact ⟨hc,hl.trans_le (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (program_length u p n)) _) _)⟩

variable [DecidableEq A] (O : A → Word r) (W : Word (u+p) → Word r)
    (hw : ∀ a, W (P.address a) = O a)

include hw in
theorem fetch_frame (b : Bool) (z : Attached A (Word d) r l d) :
    (P.fetch enc s retain home).eval (raw W) b (frame P.address z) =
      frame P.address ((B.batchScript enc s retain home).eval O b z) := by
  rw [← show W ∘ P.address = O from funext hw]
  exact (P.feed enc s).execute_frame P.address P.fits home
    (B.batch enc s retain true).first (B.batch enc s retain true).rest
    (fun x => P.lead (Adapter.redirect enc s x))
    (fun x => P.lane (Adapter.redirect enc s x)) W b (fun j => (B.batch enc s retain j).out) z

include hw in
theorem fetch_run (b : Bool) (x : Tape (Word d) r l d) :
    (P.fetch enc s retain home).eval (raw W) b (x,blank (P.address home)) =
      ((B.batch enc s retain b).run O x,blank (P.address home)) := by
  have he := P.fetch_frame enc s retain home O W hw b (x,home)
  rw [(B.batchScript_exec enc s retain home).2.2 O b x] at he
  exact he

include hw in
theorem fetch_wave {H : Type} [Zero H] (v : Bool × Tape (Word d) r l d → H) :
    Ripple.permute (sector ((P.fetch enc s retain home).eval (raw W)))
        (Ripple.inject (withHome (blank (P.address home)) _) v) =
      Ripple.inject (withHome (blank (P.address home)) _)
        (Ripple.permute (sector (fun b => (B.batch enc s retain b).run O)) v) :=
  Ripple.permute_inject _ _ _ (fun z =>
    Prod.ext rfl (P.fetch_run enc s retain home O W hw z.1 z.2)) v

omit [DecidableEq A] in
theorem extension (O : A → Word r) :
    ∃ W : Word (u+p) → Word r, ∀ a, W (P.address a) = O a :=
  ⟨Function.extend P.address O (fun _ => zero r),P.address.injective.extend_apply _ _⟩

end
end Pinout
end PathPrinting.Physical.Selector
