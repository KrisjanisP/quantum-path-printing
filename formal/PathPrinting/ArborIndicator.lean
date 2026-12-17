module

public import PathPrinting.ArborSignalWire

@[expose] public section
namespace PathPrinting.Physical.Halo

variable {n u d : ℕ}

/-- Reject identical readings and addresses outside the live bus. -/
def endpoints (h : n ≤ 2^u) (p : ℕ) :
    {d : ℕ} → Panel n u p d → Word d → Word d → Option (Sym2 (Fin n))
  | _, .idle, _, _ => none
  | _, .live q _, x, y =>
    let d := u+1+(p+q)
    if (empty d).bit (indexBits d (xorWord x y)) then none else do
      let v ← vertex q x
      let w ← vertex q y
      return s(v, w)
where
  vertex (q : ℕ) (x : Word (u+1+(p+q))) : Option (Fin n) :=
    let z := room u p q x
    if ok : (below u n).bit z.1 && (z.2.1 || (below (p+q) (2^p)).bit z.2.2) then
      some ⟨z.1.val, of_decide_eq_true (by
        simpa only [below_bit h] using (Bool.and_eq_true_iff.mp ok).1)⟩
    else none

private theorem equal_bit (x y : Word d) :
    (empty d).bit (indexBits d (xorWord x y)) = decide (x = y) := by
  have hz : digits d 0 = zero d := by
    funext i
    simp [digits_val, zero]
  have hi : indexBits d (zero d) = 0 := hz ▸ indexBits_digits d 0
  rw [empty_bit, ← hi]
  apply Bool.decide_congr
  rw [Equiv.apply_eq_iff_eq]
  constructor
  · intro h
    funext i
    have hb : (x i ^^ y i) = false := congrFun h i
    cases hx : x i <;> cases hy : y i <;> simp_all
  · rintro rfl
    funext i
    simp [xorWord, zero]

private theorem endpointVertex_eq (h : n ≤ 2^u) (p q : ℕ)
    (x : Word (u+1+(p+q))) :
    endpoints.vertex h p q x = (parseBus h p q x).map Prod.fst := by
  set z := room u p q x with hz
  have hp : parseBus h p q x =
      if hv : z.1.val < n then
        if z.2.1 then some (⟨z.1.val,hv⟩, Sum.inr z.2.2)
        else if hs : z.2.2.val < 2^p then some (⟨z.1.val,hv⟩, Sum.inl ⟨z.2.2.val,hs⟩)
        else none
      else none := rfl
  have hslot : 2^p ≤ 2^(p+q) := Nat.pow_le_pow_right (by decide) (by omega)
  simp only [endpoints.vertex, hp, ← hz, below_bit h, below_bit hslot]
  by_cases hv : z.1.val < n
  · by_cases ha : z.2.1 = true
    · simp [hv, ha]
    · have hf : z.2.1 = false := Bool.eq_false_iff.mpr ha
      by_cases hs : z.2.2.val < 2^p <;> simp [hv, hf, hs]
  · simp [hv]

theorem endpoints_eq (h : n ≤ 2^u) (p : ℕ) (J : Panel n u p d) :
    endpoints h p J = J.finish h := by
  cases J with
  | idle => rfl
  | live q pins =>
    funext x y
    simp only [endpoints, Panel.finish, busEndpoints, equal_bit, endpointVertex_eq]
    by_cases hxy : x = y
    · simp [hxy]
    · simp only [hxy, decide_false, Bool.false_eq_true, ↓reduceIte]
      cases parseBus h p q x <;> cases parseBus h p q y <;> rfl

/-- XOR taps, reversible tests, and flag operations for the endpoint readout. -/
def endpointCost (n u p : ℕ) : {d : ℕ} → Panel n u p d → ℕ
  | _, .idle => 0
  | _, .live q _ =>
    let d := u+1+(p+q)
    d + (empty d).cost + 2*((below u n).cost +
      (below (p+q) (2^p)).cost) + 10

theorem endpointCost_le {p : ℕ} (J : Panel n u p d) :
    endpointCost n u p J ≤ 40*d+80 := by
  cases J with
  | idle => exact Nat.zero_le _
  | live q pins =>
    simp only [endpointCost, Test.cost_eq, empty, below, Ripple.program_length]
    omega

end PathPrinting.Physical.Halo
