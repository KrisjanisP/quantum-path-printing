module

public import PathPrinting.PortalMove

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open SimpleGraph Kruskal Finset Paid

variable {V X : Type} {E : Sym2 V → Prop} {A B δ ε : ℝ}

def next (f : Table V X → Paid (Outcome V X)) : Outcome V X → Paid (Outcome V X)
  | .abort => ret .abort
  | .remove e => ret (.remove e)
  | .done t => f t

theorem next_meets {p : Paid (Outcome V X)} {f : Table V X → Paid (Outcome V X)}
    {P Q : Table V X → Prop} (hp : Meets p (Result E P) A δ)
    (hb : 0 ≤ B) (he : 0 ≤ ε) (hf : ∀ t, P t → Meets (f t) (Result E Q) B ε) :
    Meets (p.seq (next f)) (Result E Q) (A+B) (δ+ε) := by
  refine hp.seq he ?_
  rintro (_|e|t) h
  · exact h.elim
  · exact ret_meets h hb he
  · exact hf t h

variable [DecidableEq V] {G : SimpleGraph V} {a b u : V} {es : List (Sym2 V)}
    {read : Reader V X} {R : Replay V X} {H : ℕ} {W : Finset V} {t : Table V X}

def row (read : Reader V X) (es : List (Sym2 V)) (u : V) :
    List V → Table V X → Paid (Outcome V X)
  | [], t => ret (.done t)
  | v :: vs, t => (move read es t u v).seq (next (row read es u vs))

theorem Service.row_meets (hs : Service G a b es H R E read A δ)
    (h : Safe G a H (points a b es) W R t) (hu : u ∈ W)
    (vs : List V) (hv : ∀ v ∈ vs, v ∈ points a b es ∧ v ∉ W) :
    Meets (row read es u vs t) (Result E (Change G a b es H W R u vs t))
      (vs.length*A) (vs.length*δ) := by
  have ha := hs.cost
  have hd := hs.risk
  induction vs generalizing t with
  | nil => exact ret_meets ⟨h,fun _ => le_rfl,by simp⟩ (by simp) (by simp)
  | cons v vs ih =>
    obtain ⟨hz,hn⟩ := hv _ List.mem_cons_self
    rw [row,List.length_cons,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,
      add_comm _ A,add_comm _ δ]
    refine next_meets (hs.move_meets h hu hz hn) (by positivity) (by positivity) ?_
    intro r hr
    exact (ih hr.1 (fun _ hx => hv _ (List.mem_cons_of_mem _ hx))).weaken
      (by rintro (_|e|t') hh; exact hh; exact hh; exact hr.cons hh) le_rfl le_rfl

end PathPrinting.Blocks.Portal
