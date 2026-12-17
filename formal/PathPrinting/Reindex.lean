module

public import PathPrinting.StepLaw

@[expose] public section
noncomputable section
namespace PathPrinting

namespace Paid
variable {A B C : Type}

theorem send_send (p : Paid A) (f : A → B) (g : B → C) :
    (p.send f).send g = p.send (fun x => g (f x)) := by
  rw [send,send,PMF.map_comp]
  rfl

theorem seq_send (p : Paid A) (f : A → B) (g : B → Paid C) :
    (p.send f).seq g = p.seq (fun x => g (f x)) := by
  rw [seq,send,PMF.bind_map]
  rfl

theorem send_seq (p : Paid A) (f : A → Paid B) (g : B → C) :
    (p.seq f).send g = p.seq (fun x => (f x).send g) := by
  unfold send seq
  rw [PMF.map_bind]
  congr 1
  funext x
  rw [PMF.map_comp,PMF.map_comp]
  rfl

theorem send_ret (x : A) (f : A → B) : (ret x).send f = ret (f x) := by
  rw [ret,send,PMF.pure_map]
  rfl

end Paid

namespace Forest.CutPlan

open SimpleGraph Hash Direction
variable {V : Type} {G : SimpleGraph V} {Q : CutPlan G} {r L : ℕ}

def reindex (Q : CutPlan G) (q : G.Walk Q.source Q.target) : CutPlan G :=
  { Q with route := q }

def Control.reindex (x : Q.Control r L) (q : G.Walk Q.source Q.target) :
    (Q.reindex q).Control r L := ⟨x.phase,x.frames,x.stamps,x.pin⟩

theorem reindex_filter (q : G.Walk Q.source Q.target) (σ : Q.Seeds) (A : Q.Stamps)
    (i : ℕ) : (Q.reindex q).filterAt σ A i = Q.filterAt σ A i := by
  have hr (e : Sym2 V) : (Q.reindex q).reject σ A e i = Q.reject σ A e i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [reject,ih]
      rfl
  simp only [filterAt,hr]

variable [Fintype V] (D : Meter Q r L) (q : G.Walk Q.source Q.target)

def Meter.reindex : Meter (Q.reindex q) r L := ⟨D.σ,D.f,D.c,D.τ,D.δ⟩

theorem Meter.reindex_boundary (s : Stack r L) (A : Q.Stamps) (x : V) :
    (D.reindex q).boundary s A x = D.boundary s A x := by
  simp only [boundary,show (D.reindex q).σ = D.σ from rfl,reindex_filter]
  rfl

theorem Meter.reindex_prepare (s : Stack r L) (A : Q.Stamps) (x y : V) :
    (D.reindex q).prepare s A x y = D.prepare s A x y := by
  simp only [prepare,show (D.reindex q).σ = D.σ from rfl,reindex_filter]
  rfl

theorem Meter.reindex_cross (s : Stack r L) (A : Q.Stamps) (x y : V) :
    (D.reindex q).cross s A x y = D.cross s A x y := by
  simp only [cross,show (D.reindex q).σ = D.σ from rfl,reindex_filter]
  rfl

theorem Meter.reindex_code (s : Stack r L) (A : Q.Stamps) (x : V) (o : Option (V × V)) :
    (D.reindex q).chooseCode s A x o = D.chooseCode s A x o := by
  rcases o with _ | ⟨u,v⟩
  · rfl
  unfold chooseCode
  rw [show (D.reindex q).σ = D.σ from rfl,reindex_filter,reindex_filter]
  rfl

end Forest.CutPlan
end PathPrinting
