module

public import PathPrinting.PortalLast

@[expose] public section
noncomputable section
namespace PathPrinting.Blocks.Portal
open SimpleGraph Inspection

variable {V : Type} [DecidableEq V] {G : SimpleGraph V} {x a b u : V}
    {S : Set V} {es : List (Sym2 V)} {J L w : ℕ}

structure History (G : SimpleGraph V) (x a b : V) (S : Set V) (J L w : ℕ)
    (es : List (Sym2 V)) : Prop where
  peel : Peel G S es
  count : es.length ≤ w
  members : ∀ v ∈ points a b es, v ∈ S
  radius : ∀ v ∈ points a b es, ClockReuse.Ball G x v (J+es.length*L:ℕ)

omit [DecidableEq V] in
private theorem ball_mono {v : V} {R T : ℕ} (h : ClockReuse.Ball G x v R)
    (hRT : R ≤ T) : ClockReuse.Ball G x v T := by
  obtain ⟨p, hp, hl⟩ := h
  exact ⟨p, hp, hl.trans (by exact_mod_cast hRT)⟩

private theorem ball_append {v : V} {R T : ℕ} (hu : ClockReuse.Ball G x u R)
    (hv : ClockReuse.Ball G u v T) : ClockReuse.Ball G x v (R+T:ℕ) := by
  obtain ⟨p, _, hp⟩ := hu
  obtain ⟨q, _, hq⟩ := hv
  have hp' : p.length ≤ R := by exact_mod_cast hp
  have hq' : q.length ≤ T := by exact_mod_cast hq
  have hlen : (p.append q).bypass.length ≤ R + T :=
    (p.append q).length_bypass_le_length.trans (by
      rw [Walk.length_append]
      exact Nat.add_le_add hp' hq')
  exact ⟨(p.append q).bypass, (p.append q).bypass_isPath, by exact_mod_cast hlen⟩

theorem History.beginAt (ha : a ∈ S) (hb : b ∈ S) (hax : ClockReuse.Ball G x a J)
    (hbx : ClockReuse.Ball G x b J) : History G x a b S J L w [] := by
  have hpoint (v : V) (hv : v ∈ points a b []) : v ∈ S ∧ ClockReuse.Ball G x v J := by
    have hv' : v = a ∨ v = b := by simpa [mem_points] using hv
    rcases hv' with rfl | rfl
    · exact ⟨ha, hax⟩
    · exact ⟨hb, hbx⟩
  refine ⟨.nil, Nat.zero_le _, fun v hv => (hpoint v hv).1, fun v hv => ?_⟩
  simpa only [List.length_nil, Nat.zero_mul, Nat.add_zero] using (hpoint v hv).2

theorem History.extend (h : History G x a b S J L w es) (hu : u ∈ points a b es)
    {e : Sym2 V} (hr : Restart G S es w u L e) : History G x a b S J L w (e :: es) := by
  have hlen : J + (e :: es).length * L = (J + es.length * L) + L := by
    simp [Nat.add_mul, Nat.add_assoc]
  have hpoint (v : V) (hv : v ∈ points a b (e :: es)) :
      v ∈ S ∧ ClockReuse.Ball G x v (J + (e :: es).length * L : ℕ) := by
    have hcases : v ∈ points a b es ∨ v ∈ e := by
      rcases mem_points.mp hv with hva | hvb | ⟨f, hf, hvf⟩
      · exact .inl (mem_points.mpr (.inl hva))
      · exact .inl (mem_points.mpr (.inr (.inl hvb)))
      · rcases List.mem_cons.mp hf with rfl | hf
        · exact .inr hvf
        · exact .inl (mem_points.mpr (.inr (.inr ⟨f, hf, hvf⟩)))
    rw [hlen]
    rcases hcases with hv | hv
    · exact ⟨h.members v hv, ball_mono (h.radius v hv) (Nat.le_add_right _ _)⟩
    · have he : e ∈ inside G S := hr.1.subset_inside (List.mem_cons_self ..)
      exact ⟨he.2 v hv, ball_append (h.radius u hu) (hr.2.2 v hv)⟩
  exact ⟨hr.1, Nat.succ_le_of_lt hr.2.1, fun v hv => (hpoint v hv).1,
    fun v hv => (hpoint v hv).2⟩

theorem History.covers (h : History G x a b S J L w es) (hu : u ∈ points a b es)
    {v : V} (hv : ClockReuse.Ball G u v L) : ClockReuse.Ball G x v (J+(w+1)*L:ℕ) := by
  apply ball_mono (ball_append (h.radius u hu) hv)
  rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right L h.count) J) L

theorem History.edges (h : History G x a b S J L w es) {v : V}
    (he : s(u,v) ∈ es) : G.Adj u v :=
  (inside_mk.mp (h.peel.subset_inside he)).1

end PathPrinting.Blocks.Portal
