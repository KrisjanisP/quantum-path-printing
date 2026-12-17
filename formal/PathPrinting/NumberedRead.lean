module

public import PathPrinting.FieldCodec
public import PathPrinting.OracleWord
public import PathPrinting.MatrixAdapter
public import PathPrinting.ListAdapter

@[expose] public section
namespace PathPrinting.Physical

def indexBits (u : ℕ) : Word u ≃ Fin (2^u) :=
  (SeedWalk.boolWord u).symm.trans (Hash.numeral u)

theorem indexBits_symm_testBit (u : ℕ) (x : Fin (2^u)) (i : Fin u) :
    (indexBits u).symm x i = x.val.testBit i.val := by
  change SeedWalk.bitBool ((Hash.numeral u).symm x i) = _
  rw [Hash.numeral_symm_apply]
  cases x.val.testBit i.val <;> decide

def indexLabel {n u : ℕ} (h : n ≤ 2^u) : Fin n ↪ Word u :=
  (Fin.castLEEmb h).trans (digits u)

theorem indexLabel_testBit {n u : ℕ} (h : n ≤ 2^u) (x : Fin n) (i : Fin u) :
    indexLabel h x i = x.val.testBit i.val := rfl

theorem indexLabel_eq {n u : ℕ} (h : n ≤ 2^u) :
    indexLabel h = (Fin.castLEEmb h).trans (digits u) := rfl

theorem indexBits_digits (u : ℕ) (x : Fin (2^u)) : indexBits u (digits u x) = x := by
  apply (indexBits u).symm.injective
  rw [Equiv.symm_apply_apply]
  funext i
  exact (indexBits_symm_testBit u x i).symm

def readFlag {n u : ℕ} (_h : n ≤ 2^u) (w : Word (1+u)) : Option (Fin n) :=
  let parts := (SeedWalk.joinDigits 1 u).symm w
  let x := indexBits u parts.2
  if parts.1 0 then if hx : x.val < n then some ⟨x.val, hx⟩ else none else none

def readJoined {n u : ℕ} (_h : n ≤ 2^u) (p : ℕ)
    (w : Word (1+(u+p))) : Option (Fin n × Fin (2^p)) :=
  let parts := (SeedWalk.joinDigits 1 (u+p)).symm w
  let fields := (SeedWalk.joinDigits u p).symm parts.2
  let x := indexBits u fields.1
  if parts.1 0 then if hx : x.val < n then some (⟨x.val, hx⟩, indexBits p fields.2) else none else none

theorem readFlag_false {n u : ℕ} (h : n ≤ 2^u) (w : Word (1+u))
    (hf : ((SeedWalk.joinDigits 1 u).symm w).1 0 = false) : readFlag h w = none := by
  simp [readFlag, hf]

theorem readFlag_invalid {n u : ℕ} (h : n ≤ 2^u) (w : Word (1+u))
    (hx : n ≤ (indexBits u ((SeedWalk.joinDigits 1 u).symm w).2).val) :
    readFlag h w = none := by
  simp [readFlag, Nat.not_lt.mpr hx]

theorem readJoined_false {n u : ℕ} (h : n ≤ 2^u) (p : ℕ) (w : Word (1+(u+p)))
    (hf : ((SeedWalk.joinDigits 1 (u+p)).symm w).1 0 = false) :
    readJoined h p w = none := by
  simp [readJoined, hf]

theorem readJoined_invalid {n u : ℕ} (h : n ≤ 2^u) (p : ℕ) (w : Word (1+(u+p)))
    (hx : n ≤ (indexBits u ((SeedWalk.joinDigits u p).symm
      ((SeedWalk.joinDigits 1 (u+p)).symm w).2).1).val) :
    readJoined h p w = none := by
  simp [readJoined, Nat.not_lt.mpr hx]

theorem readFlag_flagged {n u : ℕ} (h : n ≤ 2^u) (x : Option (Fin n)) :
    readFlag h (flagged (indexLabel h) x) = x := by
  cases x with
  | none => simp [readFlag, flagged, SeedWalk.joinDigits]
  | some x => simp [readFlag, flagged, SeedWalk.joinDigits, indexLabel, indexBits_digits]

theorem readJoined_flagged {n u : ℕ} (h : n ≤ 2^u) (p : ℕ)
    (x : Option (Fin n × Fin (2^p))) :
    readJoined h p (flagged (joined (indexLabel h) p) x) = x := by
  cases x with
  | none => simp [readJoined, flagged, SeedWalk.joinDigits]
  | some x =>
    rcases x with ⟨a,b⟩
    simp [readJoined, flagged, joined, SeedWalk.joinDigits, indexLabel, indexBits_digits]

theorem readFlag_some {n u : ℕ} (h : n ≤ 2^u) (w : Word (1+u)) (a : Fin n)
    (hr : readFlag h w = some a) : flagged (indexLabel h) (some a) = w := by
  let q := (SeedWalk.joinDigits 1 u).symm w
  have hw : SeedWalk.joinDigits 1 u q = w := Equiv.apply_symm_apply _ _
  have hr' : q.1 0 = true ∧ ∃ hx : (indexBits u q.2).val < n,
      (⟨(indexBits u q.2).val, hx⟩ : Fin n) = a := by
    simpa [readFlag, q] using hr
  have he : indexBits u q.2 = Fin.castLE h a := by
    apply Fin.ext
    exact congrArg (fun z : Fin n => z.val) hr'.2.choose_spec
  have hp : indexLabel h a = q.2 := by
    apply (indexBits u).injective
    change indexBits u (digits u (Fin.castLE h a)) = _
    rw [indexBits_digits]
    exact he.symm
  rw [← hw]
  change Fin.append (fun _ : Fin 1 => true) (indexLabel h a) = Fin.append q.1 q.2
  rw [hp]
  congr 1
  funext i
  have : i = 0 := Fin.eq_zero i
  subst i
  exact hr'.1.symm

theorem readJoined_some {n u : ℕ} (h : n ≤ 2^u) (p : ℕ)
    (w : Word (1+(u+p))) (a : Fin n × Fin (2^p))
    (hr : readJoined h p w = some a) : flagged (joined (indexLabel h) p) (some a) = w := by
  let q := (SeedWalk.joinDigits 1 (u+p)).symm w
  let r := (SeedWalk.joinDigits u p).symm q.2
  have hw : SeedWalk.joinDigits 1 (u+p) q = w := Equiv.apply_symm_apply _ _
  have hq : SeedWalk.joinDigits u p r = q.2 := Equiv.apply_symm_apply _ _
  have hr' : q.1 0 = true ∧ ∃ hx : (indexBits u r.1).val < n,
      ((⟨(indexBits u r.1).val, hx⟩ : Fin n), indexBits p r.2) = a := by
    simpa [readJoined, q, r] using hr
  have he : indexBits u r.1 = Fin.castLE h a.1 := by
    apply Fin.ext
    exact congrArg (fun z : Fin n × Fin (2^p) => z.1.val) hr'.2.choose_spec
  have hp : indexLabel h a.1 = r.1 := by
    apply (indexBits u).injective
    change indexBits u (digits u (Fin.castLE h a.1)) = _
    rw [indexBits_digits]
    exact he.symm
  have hs : digits p a.2 = r.2 := by
    apply (indexBits p).injective
    rw [indexBits_digits]
    exact (congrArg Prod.snd hr'.2.choose_spec).symm
  rw [← hw]
  change Fin.append (fun _ : Fin 1 => true) (Fin.append (indexLabel h a.1) (digits p a.2)) = Fin.append q.1 q.2
  rw [← hq]
  change Fin.append (fun _ : Fin 1 => true) (Fin.append (indexLabel h a.1) (digits p a.2)) =
    Fin.append q.1 (Fin.append r.1 r.2)
  rw [hp, hs]
  congr 1
  funext i
  have : i = 0 := Fin.eq_zero i
  subst i
  exact hr'.1.symm

theorem readFlag_eq_unpack {n u : ℕ} (h : n ≤ 2^u) (w : Word (1+u)) :
    readFlag h w = unpack (indexLabel h) w := by
  classical
  by_cases hw : ∃ x, flagged (indexLabel h) x = w
  · obtain ⟨x, rfl⟩ := hw
    rw [readFlag_flagged, unpack_flagged]
  · rw [unpack, Function.extend_apply' _ _ _ hw]
    cases hr : readFlag h w with
    | none => rfl
    | some a => exact (hw ⟨some a, readFlag_some h w a hr⟩).elim

theorem readJoined_eq_unpack {n u : ℕ} (h : n ≤ 2^u) (p : ℕ) (w : Word (1+(u+p))) :
    readJoined h p w = unpack (joined (indexLabel h) p) w := by
  classical
  by_cases hw : ∃ x, flagged (joined (indexLabel h) p) x = w
  · obtain ⟨x, rfl⟩ := hw
    rw [readJoined_flagged, unpack_flagged]
  · rw [unpack, Function.extend_apply' _ _ _ hw]
    cases hr : readJoined h p w with
    | none => rfl
    | some a => exact (hw ⟨some a, readJoined_some h p w a hr⟩).elim

theorem extend_castLE_numeric {n u : ℕ} (h : n ≤ 2^u) (x : Fin (2^u)) :
    Function.extend (Fin.castLEEmb h) some (fun _ => none) x =
      if hx : x.val < n then some ⟨x.val, hx⟩ else none := by
  classical
  split
  · rename_i hx
    have he : Fin.castLEEmb h ⟨x.val, hx⟩ = x := Fin.ext rfl
    conv_lhs => rw [← he]
    exact (Fin.castLEEmb h).injective.extend_apply _ _ _
  · rename_i hx
    rw [Function.extend_apply']
    intro ⟨a, ha⟩
    apply hx
    simp [← congrArg Fin.val ha]

end PathPrinting.Physical
