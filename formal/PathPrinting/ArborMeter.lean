module

public import PathPrinting.ArborWired

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

variable {n a D l K M : ℕ} {s t : Fin n} {ha : a+22 ≤ digits n}
  {G : SimpleGraph (Fin n)} {hr : G.Reachable s t}

def extraGates (n D : ℕ) :=
  2*((Selector.program (digits n) (Nat.clog 2 D) n).length-1)

theorem extraGates_le (hD : D ≤ population n) : extraGates n D ≤ 52*digits n+10 := by
  have hp : Nat.clog 2 D ≤ digits n := Nat.clog_mono_right 2 hD
  have := Selector.program_length (digits n) (Nat.clog 2 D) n
  unfold extraGates
  omega

def loading (n D : ℕ) (Q : Tariff) : Tariff :=
  { Q with query := Q.query + extraGates n D*Q.localOp }

theorem Receipt.expand_cost (D a : ℕ) (z : Receipt n) (Q : Tariff) (request : ℕ) :
    (z.expand D).cost a Q request = z.cost a (loading n D Q) request := by
  have hx : expandBill n D z.2 =
      ((((Selector.inflate n (digits n) (Nat.clog 2 D) z.2.1.1.1.1,z.2.1.1.1.2),
        z.2.1.1.2),z.2.1.2),z.2.2) := rfl
  simp only [Receipt.cost,Report.cost,Book.total,Report.journal,Receipt.report,Receipt.expand,
    hx,Selector.inflate,AddMonoidHom.coe_mk,ZeroHom.coe_mk,loading,extraGates]
  ring

def Receipt.Routed (a D l : ℕ) (time : ℝ) (z : Receipt n) : Prop :=
  (z.report.journal.2.1.1:ℝ) ≤ ((6*(l+1):ℕ):ℝ)*time ∧
  (z.report.journal.2.1.2:ℝ) ≤
    ((12*(l+1)+4+extraGates n D*(6*(l+1)):ℕ):ℝ)*time ∧
  ∀ Q request, (z.cost a Q request:ℝ) ≤
    (multiplier (digits n) l (loading n D Q) (pencil (digits n)) request:ℝ)*time +
      startup (population n) a request

theorem Receipt.route {time : ℝ} {z : Receipt n} (h : z.Pays a l time) (D : ℕ) :
    (z.expand D).Routed a D l time := by
  obtain ⟨hq,hl,_⟩ := h.1.1 Tariff.raw
  refine ⟨hq,?_,fun Q request => ?_⟩
  · have he : (z.expand D).report.journal.2.1.2 =
        z.report.journal.2.1.2 + extraGates n D*z.report.journal.2.1.1 := by
      let x := z.report.journal.2.1
      change x.2 + 2*x.1*((Selector.program (digits n) (Nat.clog 2 D) n).length-1) =
        x.2 + extraGates n D*x.1
      unfold extraGates
      ring
    rw [he,Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_mul,add_mul,mul_assoc]
    exact add_le_add hl (mul_le_mul_of_nonneg_left hq (by positivity))
  · rw [Receipt.expand_cost]
    exact h.2 _ _

structure Routed (hr : G.Reachable s t) (ha : a+22 ≤ digits n) (D l K M : ℕ)
    (price : ℕ → ℝ) (cap δ : ℝ) (p : Paid (Receipt n)) : Prop where
  law : p.send Prod.fst = streamProgram hr a (seats n D) K M
  support : ∀ y ∈ p.support,
    y.2 ≤ deadline (population n) K M ∧ Retained hr ha D K M (y.1.report.journal,y.2) ∧
    (y.2:ℝ) ≤ cap+1 ∧ y.1.Routed a D l (cap+1) ∧
    y.1.2.2 ≤ 2420000000*(digits n)^5*y.2 ∧
    y.1.report.2.2 ≤ 4*y.2 + 5*attempts (population n) (a+2)+2
  success : G.dist s t ≤ K →
    p.Meets (fun z => Printed G s t z.1 ∧ z.Routed a D l (price (G.dist s t)))
      (price (G.dist s t)) δ

theorem Billed.route {p : Paid (Receipt n)} {price : ℕ → ℝ} {cap δ : ℝ}
    (v : Billed hr ha D l K M price cap δ p) :
    Routed hr ha D l K M price cap δ (p.send (Receipt.expand D)) := by
  refine ⟨?_,?_,?_⟩
  · rw [Paid.send_send]
    exact v.law
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    obtain ⟨ha',hw,hp,ht,_,hb⟩ := v.support z hz
    exact ⟨hw,hp,ht,Receipt.route hb D,v.writes z hz,ha'.calls⟩
  · intro hk
    rw [Paid.meets_send_iff]
    refine le_trans (Confidence.miss_support ?_) (v.success hk)
    rintro y _ ⟨⟨hp,hb⟩,ht⟩
    exact ⟨⟨hp,Receipt.route hb D⟩,ht⟩

end PathPrinting.Forest.Arbor
