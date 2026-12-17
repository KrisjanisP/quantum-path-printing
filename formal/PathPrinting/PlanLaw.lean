module

public import PathPrinting.FinitePlan
public import PathPrinting.PlanWidth
public import PathPrinting.ScanBits

@[expose] public section
noncomputable section
namespace PathPrinting.Recipe

open scoped Classical
variable {P : Pricing} {A B : Type} {d m : ℕ} {t : Recipe P A}

theorem simulate (M : Plan P A d) (enc : Recipe P A → Register d)
    {W : Finset (Recipe P A)} (hc : t.Covered W) (hm : t.Within m)
    (hs : ∀ r ∈ W, M.step (enc r) = r.emitOp enc) (k : ℕ) (hk : W.card ≤ k) :
    M.Safe k (enc t) m ∧ M.execute k (enc t) = t.law.send some := by
  induction k generalizing t W m with
  | zero =>
    have := Finset.card_pos.mpr ⟨_,hc.root⟩
    omega
  | succ k ih =>
    have hstep := hs _ hc.root
    have hnext (u : Recipe P A) (hu : Child u t) (b : ℕ) (hb : u.Within b) :
        M.Safe k (enc u) b ∧ M.execute k (enc u) = u.law.send some := by
      apply ih (hc.erase hu) hb (fun z hz => hs z (Finset.mem_of_mem_erase hz))
      rw [Finset.card_erase_of_mem hc.root]
      omega
    rw [Plan.Safe,Plan.execute,hstep]
    cases t with
    | stop a => exact ⟨trivial,(Paid.send_ret _ _).symm⟩
    | reserve w t =>
      have h := hnext t (.reserve _ _) _ hm.2
      refine ⟨⟨hm.1,h.1⟩,?_⟩
      simp only [emitOp,law,Paid.send_seq,h.2]
    | ask p w ok next =>
      have h := fun x hx => hnext (next x) (.ask _ _ _ _ x hx) _ (hm.2 x)
      refine ⟨⟨hm.1,fun x hx => (h x hx).1⟩,?_⟩
      simp only [emitOp,law,Paid.send_seq]
      apply Paid.seq_congr
      intro x i hx
      obtain ⟨y,hy,he⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
      have : y = x := (Prod.mk.inj he).1
      subst x
      exact (h y hy).2

/-- Every simulated request has an affordable price on every supported
history, and the step limit cannot be confused with a budget timeout. -/
theorem Stores.plan (hc : t.Stores (2^d)) (hm : t.Within m) :
    ∃ M : Plan P A d, M.Runs t.law m := by
  obtain ⟨W,hw,⟨key⟩⟩ := hc.bits
  obtain ⟨M,enc,hi,hs⟩ := compile_pool W key t
  refine ⟨M,fun k hk => ?_⟩
  have hcard : W.card ≤ 2^d := by simpa using Fintype.card_le_of_embedding key
  rw [hi]
  exact simulate M enc hw hm hs k (hcard.trans hk)

theorem LocalPlan.plan {p : Paid A} (h : t.LocalPlan p m d) :
    ∃ M : Plan P (Option A) d, M.Runs (p.timeout m) m := by
  rw [← h.2.1]
  exact h.2.2.plan h.1

def rename (g : A → B) (t : Recipe P A) := t.follow (fun x => .stop (g x))

theorem rename_law (g : A → B) (t : Recipe P A) : (t.rename g).law = t.law.send g := by
  rw [rename,law_follow,← Paid.seq_ret (t.law.send g),Paid.seq_send]
  rfl

theorem rename_trim (g : A → B) (t : Recipe P A) (m : ℕ) :
    (t.rename g).trim m = (t.trim m).rename (Option.map g) := by
  unfold rename
  induction t generalizing m with
  | stop => rfl
  | reserve w t ih => by_cases hw : w ≤ m <;> simp [follow,trim,hw,ih]
  | ask p w ok f ih => by_cases hw : w ≤ m <;> simp [follow,trim,hw,ih]

theorem Stores.rename {N : ℕ} (h : t.Stores N) (g : A → B) : (t.rename g).Stores N := by
  obtain ⟨W,hw,ht⟩ := h
  refine ⟨W.image (Recipe.rename g),Finset.card_image_le.trans hw,?_⟩
  induction t with
  | stop x => exact Finset.mem_image_of_mem _ ht
  | reserve w t ih => exact ⟨Finset.mem_image_of_mem _ ht.1,ih ht.2⟩
  | ask p w ok f ih => exact ⟨Finset.mem_image_of_mem _ ht.1,fun x hx => ih x (ht.2 x hx)⟩

theorem LocalPlan.send {p : Paid A} (h : t.LocalPlan p m d) (g : A → B) :
    (t.rename g).LocalPlan (p.send g) m d := by
  refine ⟨trim_within _ _,?_,?_⟩
  · rw [rename_trim,rename_law,h.2.1,Paid.timeout_send]
  · rw [rename_trim]
    exact h.2.2.rename _

end PathPrinting.Recipe
