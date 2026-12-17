module

public import PathPrinting.NumberedRead
public import PathPrinting.EndRead

@[expose] public section
namespace PathPrinting.Physical

def parseBus {n u : ℕ} (_h : n ≤ 2^u) (p q : ℕ)
    (x : Word (u+1+(p+q))) : Option (Fin n × Loc p q) :=
  let parts := (SeedWalk.joinDigits (u+1) (p+q)).symm x
  let fields := (SeedWalk.joinDigits u 1).symm parts.1
  let v := indexBits u fields.1
  let s := indexBits (p+q) parts.2
  if hv : v.val < n then
    if fields.2 0 then some (⟨v.val, hv⟩, .inr s)
    else if hs : s.val < 2^p then some (⟨v.val, hv⟩, .inl ⟨s.val, hs⟩)
    else none
  else none

private theorem indexBits_testBits (k : ℕ) (j : Fin (2^k)) :
    indexBits k (fun i => j.val.testBit i.val) = j := by
  apply (indexBits k).symm.injective
  rw [Equiv.symm_apply_apply]
  funext i
  exact (indexBits_symm_testBit k j i).symm

theorem parseBus_bus {n u : ℕ} (h : n ≤ 2^u) (p q : ℕ)
    (a : Fin n × Loc p q) :
    parseBus h p q (bus (indexLabel h) p q a) = some a := by
  rcases a with ⟨v, j⟩
  cases j with
  | inl j =>
    have hs : j.val < 2^(p+q) :=
      lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by omega) (by omega))
    have he := indexBits_testBits (p+q) ⟨j.val, hs⟩
    simp [parseBus, bus, SeedWalk.joinDigits, indexLabel, indexBits_digits,
      slotNumber, auxiliary, he, j.isLt]
  | inr j =>
    simp [parseBus, bus, SeedWalk.joinDigits, indexLabel, indexBits_digits,
      slotNumber, auxiliary, indexBits_testBits]

theorem parseBus_some {n u : ℕ} (h : n ≤ 2^u) (p q : ℕ)
    (x : Word (u+1+(p+q))) (a : Fin n × Loc p q)
    (ha : parseBus h p q x = some a) :
    bus (indexLabel h) p q a = x := by
  let parts := (SeedWalk.joinDigits (u+1) (p+q)).symm x
  let fields := (SeedWalk.joinDigits u 1).symm parts.1
  let v := indexBits u fields.1
  let s := indexBits (p+q) parts.2
  have hr : (if hv : v.val < n then
      if fields.2 0 then some (⟨v.val, hv⟩, Sum.inr s)
      else if hs : s.val < 2^p then some (⟨v.val, hv⟩, Sum.inl ⟨s.val, hs⟩)
      else none else none) = some a := by
    simpa [parseBus, parts, fields, v, s] using ha
  split at hr <;> try contradiction
  rename_i hv
  split at hr
  · rename_i hb
    have he : a = (⟨v.val, hv⟩, Sum.inr s) := (Option.some.inj hr).symm
    subst a
    apply (SeedWalk.joinDigits (u+1) (p+q)).symm.injective
    apply Prod.ext
    · apply (SeedWalk.joinDigits u 1).symm.injective
      apply Prod.ext
      · funext i
        simpa [bus, SeedWalk.joinDigits, indexLabel_testBit, v, fields, parts] using
          (indexBits_symm_testBit u v i).symm
      · funext i
        have : i = 0 := Fin.eq_zero i
        subst i
        simpa [bus, SeedWalk.joinDigits, auxiliary, fields, parts] using hb.symm
    · funext i
      simpa [bus, SeedWalk.joinDigits, slotNumber, s, parts] using
        (indexBits_symm_testBit (p+q) s i).symm
  · rename_i hb
    split at hr <;> try contradiction
    rename_i hs
    have he : a = (⟨v.val, hv⟩, Sum.inl ⟨s.val, hs⟩) := (Option.some.inj hr).symm
    subst a
    apply (SeedWalk.joinDigits (u+1) (p+q)).symm.injective
    apply Prod.ext
    · apply (SeedWalk.joinDigits u 1).symm.injective
      apply Prod.ext
      · funext i
        simpa [bus, SeedWalk.joinDigits, indexLabel_testBit, v, fields, parts] using
          (indexBits_symm_testBit u v i).symm
      · funext i
        have : i = 0 := Fin.eq_zero i
        subst i
        have hf : fields.2 0 = false := Bool.eq_false_iff.mpr hb
        simpa [bus, SeedWalk.joinDigits, auxiliary, fields, parts] using hf.symm
    · funext i
      simpa [bus, SeedWalk.joinDigits, slotNumber, s, parts] using
        (indexBits_symm_testBit (p+q) s i).symm

theorem parseBus_eq {n u : ℕ} (h : n ≤ 2^u) (p q : ℕ)
    (x : Word (u+1+(p+q))) :
    parseBus h p q x = Adapter.parse (bus (indexLabel h) p q) x := by
  classical
  by_cases hx : ∃ a, bus (indexLabel h) p q a = x
  · obtain ⟨a, rfl⟩ := hx
    rw [parseBus_bus, Adapter.parse, (bus (indexLabel h) p q).injective.extend_apply]
  · rw [Adapter.parse, Function.extend_apply' _ _ _ hx]
    cases hr : parseBus h p q x with
    | none => rfl
    | some a => exact (hx ⟨a, parseBus_some h p q x a hr⟩).elim

def busRequest {n u : ℕ} (h : n ≤ 2^u) (p q : ℕ) (fallback : Fin n)
    (x : Word (u+1+(p+q))) : Request (Fin n) p :=
  match parseBus h p q x with
  | some (v, .inl i) => (v, i)
  | _ => (fallback, 0)

def busDeliver {n u : ℕ} (h : n ≤ 2^u) (p q : ℕ)
    (retain : Fin n → Fin n → Bool) (x : Word (u+1+(p+q)))
    (y : Option (Request (Fin n) p)) : Word (u+1+(p+q)) :=
  match parseBus h p q x, y with
  | some (v, .inl _), some (w, j) =>
    if retain v w then bus (indexLabel h) p q (w, .inl j) else x
  | _, _ => x

def busEndpoints {n u : ℕ} (h : n ≤ 2^u) (p q : ℕ)
    (x y : Word (u+1+(p+q))) : Option (Sym2 (Fin n)) :=
  if x = y then none else do
    let a ← parseBus h p q x
    let b ← parseBus h p q y
    return s(a.1,b.1)

theorem busRequest_eq {n u : ℕ} (h : n ≤ 2^u) (p q : ℕ)
    (fallback : Fin n) (x : Word (u+1+(p+q))) :
    busRequest h p q fallback x = Adapter.redirect (bus (indexLabel h) p q) fallback x := by
  unfold busRequest Adapter.redirect
  rw [parseBus_eq]
  cases he : Adapter.parse (bus (indexLabel h) p q) x with
  | none => rfl
  | some a => rcases a with ⟨v, j⟩; cases j <;> rfl

theorem busDeliver_eq {n u : ℕ} (h : n ≤ 2^u) (p q : ℕ)
    (retain : Fin n → Fin n → Bool) (x : Word (u+1+(p+q)))
    (y : Option (Request (Fin n) p)) :
    busDeliver h p q retain x y = Adapter.deliver (bus (indexLabel h) p q) retain x y := by
  unfold busDeliver Adapter.deliver
  rw [parseBus_eq]
  cases he : Adapter.parse (bus (indexLabel h) p q) x with
  | none => cases y <;> rfl
  | some a =>
    rcases a with ⟨v, j⟩
    cases j <;> cases y <;> rfl

theorem busEndpoints_eq {n u : ℕ} (h : n ≤ 2^u) (p q : ℕ)
    (x y : Word (u+1+(p+q))) :
    busEndpoints h p q x y = endpoints (bus (indexLabel h) p q) x y := by
  simp [busEndpoints, endpoints, parseBus_eq]

end PathPrinting.Physical
