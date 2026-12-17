module

public import PathPrinting.ArborPrice
public import PathPrinting.ArborPanelBits

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open Physical

set_option synthInstance.maxSize 1024

variable {n a D r l : ℕ} {A : Type} [Fintype A] [DecidableEq A] {s t : Fin n}
  {G : SimpleGraph (Fin n)} {P : Ports G (Nat.clog 2 D)}

/-- Storage at the experiment interface. Include saved registers even
when the instruction uses no quantum workspace. -/
def Event.Stored (A : Type) [Fintype A] (K M bits : ℕ) :
    {X : Type} → Event n a X → Prop
  | _, .pure _ | _, .toss => Fintype.card (Named n a K M) ≤ 2^bits
  | _, @read _ _ I _ _ _ => Fintype.card (Named n a K M × Bool × A × I) ≤ 2^bits

omit [DecidableEq A] in
theorem Event.stored (s : Fin n) (ha : a+22 ≤ digits n) {M : ℕ} (hm : M ≤ 2*(population n)^2)
    {X : Type} {e : Event n a X} (h : e.Room A (187*digits n+r*(l+1)))
    {K : ℕ} (hk : K ≤ population n) :
    e.Stored A K M ((namedWidth a + 187)*digits n + r*(l+1)) := by
  cases e with
  | pure | toss =>
    apply (named_card s ha hm hk).trans
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.add_mul]
    omega
  | read => exact joint_card (r := r) (l := l) (A := A) s ha hm hk h

/-- Fixed syntax `schedule`, fixed physical interpreter `packet`, one
oracle and arbitrary starting comparison buffers. `Powered` witnesses a
normalization identity; proof irrelevance makes its choice immaterial. -/
def Works (hr : G.Reachable s t) (hne : s ≠ t) (ha : a+22 ≤ digits n) (D : ℕ)
    (price : ℕ → ℝ) (δ : ℝ)
    (B : Adapter (Fin n) A (Nat.clog 2 D) r l) (O : A → Word r) : Prop :=
  let N := population n
  let u := digits n
  let W := Terminal.volume G s (seats n D)
  pairWidth N a ≤ tapeWidth (a+5)*u ∧
  (∀ z ∈ (pairTicket N a).support, z.2 = pairWidth N a) ∧
  ∀ m : Scratch u, Powered s t ha B O m hne ∧
    ∀ K ≤ N,
      (∀ M ≤ 2*N^2,
        (rate N)^2*K*M < 2^(800*u) ∧
        (∀ i, (packet s ha B O m t hne i).Stored A K M ((namedWidth a+187)*u+r*(l+1))) ∧
        (W ≤ M → ∀ h, Priced hr ha D l K M
          (fun d => powerRate N * Real.sqrt ((d:ℝ)*W))
          (logPrice N * Real.sqrt ((K:ℝ)*M)) δ (print s t ha B O m hne h K M))) ∧
      ∀ h, Priced hr ha D l K (2*D*N) price (price K) δ (print s t ha B O m hne h K (2*D*N))

theorem works (hG : G.IsAcyclic) (hr : G.Reachable s t) (hne : s ≠ t)
    (ha : a+22 ≤ digits n) (hd : 0 < D) (hD : D ≤ population n)
    (hp : ∀ v, ports G v ≤ D)
    {B : Adapter (Fin n) A (Nat.clog 2 D) r l} {O : A → Word r} (ho : B.Supplies O P)
    (hA : Fintype.card A ≤ 2^(2*digits n)) {δ : ℝ} (he : 1/(population n:ℝ)^a ≤ δ) :
    Works hr hne ha D (slotPrice (population n) D) δ B O := by
  refine ⟨pairWidth_le (Classical.choice hr) ha,pairTicket_exact _ _,fun m =>
    ⟨powered s t ha B O m hne hd hD hp ho,fun K hk => ⟨?_,fun h =>
      print_priced hr hne ha hd hD hp ho m h he hG hk⟩⟩⟩
  intro M hm
  exact ⟨deadline_room (by change 20 ≤ digits n; omega) hk hm,
    fun i => Event.stored s ha hm (packet_room s t ha B O m hne hD hA i) hk,
    fun hw h => volume_priced hr hne ha hd hD hp ho m h he hG hk hw hm⟩

end PathPrinting.Forest.Arbor
