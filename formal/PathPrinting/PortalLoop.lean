module

public import PathPrinting.PortalQueue

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open SimpleGraph Kruskal Finset Paid
variable {V X : Type} [LinearOrder V] {G : SimpleGraph V} {a b : V}
    {es : List (Sym2 V)} {H : ℕ} {W : Finset V} {t : Table V X}
    {R : Replay V X} {E : Sym2 V → Prop} {read : Reader V X} {A δ : ℝ}

/-- One Dijkstra pass. Only the portal labels and the settled set
survive the row scan. An abort or deletion bypasses all further rows. -/
def rounds (read : Reader V X) (a b : V) (es : List (Sym2 V)) :
    ℕ → Finset V → Table V X → Paid (Outcome V X)
  | 0, _, _ => ret .abort
  | k+1, W, t =>
    let Z := points a b es
    let u := pick Z W t b
    if u = b then ret (.done t) else
      (row read es u (queue Z W u) t).seq (next (rounds read a b es k (insert u W)))

def pass (read : Reader V X) (a b : V) (es : List (Sym2 V)) (H : ℕ) :=
  rounds read a b es (points a b es).card ∅ (start a H)

def Goal (G : SimpleGraph V) (a b : V) (es : List (Sym2 V)) (H : ℕ)
    (R : Replay V X) (t : Table V X) :=
  ∃ W, b ∈ W ∧ Safe G a H (points a b es) W R t

theorem Service.rounds_meets (hs : Service G a b es H R E read A δ)
    (hd : Near G a b H) (h : Ready G a b es H W R t) (hb : b ∉ W)
    (k : ℕ) (hk : (points a b es).card ≤ k+W.card) :
    Meets (rounds read a b es k W t) (Result E (Goal G a b es H R))
      (k*((points a b es).card*A)) (k*((points a b es).card*δ)) := by
  have ha := hs.cost
  have hδ := hs.risk
  have hb' : b ∈ points a b es := mem_points.mpr (.inr (.inl rfl))
  induction k generalizing W t with
  | zero =>
    have hw : W ⊆ points a b es := fun v hv => (h.settled _ hv).1
    have hc := card_le_card (insert_subset hb' hw)
    rw [card_insert_of_notMem hb] at hc
    omega
  | succ k ih =>
    let u := pick (points a b es) W t b
    have hx : Cheapest (points a b es) W t u := cheapest t hb' hb
    have hsafe := h.settle hx hb hd
    rw [rounds]
    by_cases he : u = b
    · rw [ite_eq_left he]
      exact ret_meets ⟨_,mem_insert.mpr (.inl he.symm),hsafe⟩ (by positivity) (by positivity)
    rw [ite_eq_right he,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,
      add_comm (k * _ : ℝ),add_comm (k * _ : ℝ)]
    have hr := hs.row_meets hsafe (mem_insert_self _ _) (queue (points a b es) W u)
      (fun _ hv => in_queue.mp hv)
    have hl := (Nat.cast_le (α := ℝ)).mpr (queue_length (points a b es) W u)
    refine next_meets (hr.weaken (fun _ h => h) (mul_le_mul_of_nonneg_right hl ha)
      (mul_le_mul_of_nonneg_right hl hδ)) (by positivity) (by positivity) ?_
    intro r hr
    apply ih (h.advance hr)
    · simp [Ne.symm he,hb]
    · rw [card_insert_of_notMem hx.2.1]
      omega

theorem Service.pass_meets (hs : Service G a b es H R E read A δ) (hd : Near G a b H) :
    Meets (pass read a b es H) (Result E (Goal G a b es H R))
      ((points a b es).card*((points a b es).card*A))
      ((points a b es).card*((points a b es).card*δ)) :=
  hs.rounds_meets hd (initial _ _ _ _ _ _) (by simp) _ (by simp)

end PathPrinting.Blocks.Portal
