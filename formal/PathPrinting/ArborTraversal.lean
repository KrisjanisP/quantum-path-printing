module

public import PathPrinting.ArborTurnstile
public import PathPrinting.ArborRefine

@[expose] public section
namespace PathPrinting.Physical.Ingress

variable {n u p r l d : ℕ} {A T Z G R : Type}
  {h : n ≤ 2^u} {B : Adapter (Fin n) A p r l}
  {P : Selector.Pinout u B} {C : Chip h B T Z}
  (L : Leads P C) (F : Guard u G R) (s : Fin n)

def cells : Panel n u p d → ℕ
  | .idle => 0
  | .live q _ => q

theorem cells_le (J : Panel n u p d) : cells J ≤ d := by
  cases J <;> simp only [cells] <;> omega

def Leads.reader : (J : Panel n u p d) → Reader (Socket Z R u p (cells J)) d r l
  | .idle =>
    ⟨(Selector.blank (P.address (B.first (s,0))),empty C F 0),[],[]⟩
  | .live q _ =>
    let b := L.fetch F s q
    ⟨(Selector.blank (P.address (B.first (s,0))),empty C F q),
      b ++ exchangeScript _ _ _ _ ++ b,b⟩

noncomputable section
variable {keep : Fin n → Fin n → Bool} (mark : Fin n → Bool)
  [Fintype Z] (hc : C.Fits) (hf : F.Agrees h keep)
  (O : Selector.Label u p → Word r)

include hf hc in
theorem Leads.reader_eval (J : Panel n u p d) (on : Bool)
    (x : Bay d r l) (a : Selector.Label u p) :
    let t := P.reader s (J.face h keep mark)
    let v := L.reader F s J
    let e := empty C F (cells J)
    let run := fun (c : Script (Selector.Label u p) (Word d) r l d) =>
      let w := c.eval O on (x,a)
      (w.1,w.2,e)
    v.move.eval (fun y => O y.1) on (x,a,e) = run t.move ∧
      v.read.eval (fun y => O y.1) on (x,a,e) = run t.read := by
  cases J with
  | idle => exact ⟨rfl,rfl⟩
  | live q pins =>
    have he := L.fetch_eval F s q hc O on hf
    refine ⟨?_,he x a⟩
    let b := L.fetch F s q
    change (b ++ exchangeScript (Socket Z R u p q) _ _ _ ++ b).eval
      (fun y => O y.1) on (x,a,empty C F q) = _
    simp only [b,Selector.Pinout.reader,Panel.face,cells,Script.eval_append,
      Equiv.trans_apply,he,exchangeScript_eval]
    rfl

include hf hc in
theorem Leads.transfer (J : Panel n u p d) {m : ℕ}
    (hm : Script.Expands m (P.reader s (J.face h keep mark)).move (L.reader F s J).move)
    (hr : Script.Expands m (P.reader s (J.face h keep mark)).read (L.reader F s J).read) :
    (P.reader s (J.face h keep mark)).Refines (L.reader F s J) (J.face h keep mark)
      O (fun y => O y.1) m := by
  have he := L.reader_eval F s mark hc hf O J
  exact Reader.of_extension _ _ _ O (empty C F (cells J)) (by cases J <;> rfl)
    (fun b x a => (he b x a).1) (fun b x a => (he b x a).2)
    (hm.within O (fun y => O y.1)) (hr.within O (fun y => O y.1))

end
end PathPrinting.Physical.Ingress
