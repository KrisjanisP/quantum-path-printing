module

public import PathPrinting.Restore
public import PathPrinting.TagCodec

@[expose] public section
noncomputable section
namespace PathPrinting.Forest

open Direction

def putArray (w : ℕ) {m : ℕ} (a : Fin m → ℕ) : List Bool :=
  (List.ofFn a).flatMap (put w)

def getArray (w : ℕ) : (m : ℕ) → List Bool → (Fin m → ℕ) × List Bool
  | 0, xs => (Fin.elim0, xs)
  | m+1, xs =>
    let (n, xs) := get w xs
    let (a, xs) := getArray w m xs
    (Fin.cons n a, xs)

theorem array_length (w : ℕ) {m : ℕ} (a : Fin m → ℕ) :
    (putArray w a).length = m*w := by
  induction m with
  | zero => simp [putArray]
  | succ m ih =>
    simp only [putArray, List.ofFn_succ, List.flatMap_cons, List.length_append, put_length]
    change w + (putArray w (fun i => a i.succ)).length = (m+1)*w
    rw [ih, Nat.succ_mul, Nat.add_comm]

theorem get_put_array (w : ℕ) {m : ℕ} (a : Fin m → ℕ)
    (ha : ∀ i, a i < 2^w) (xs : List Bool) :
    getArray w m (putArray w a ++ xs) = (a,xs) := by
  induction m generalizing xs with
  | zero =>
    simp only [putArray, List.ofFn_zero, List.flatMap_nil, List.nil_append, getArray]
    congr 1
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    have ht : ∀ i : Fin m, a i.succ < 2^w := fun i => ha i.succ
    simp only [putArray, List.ofFn_succ, List.flatMap_cons, List.append_assoc]
    rw [getArray, get_put _ _ (ha 0)]
    change (let (f, rest) := getArray w m (putArray w (fun i => a i.succ) ++ xs)
      (Fin.cons (a 0) f, rest)) = (a, xs)
    rw [ih _ ht]
    exact congrArg (fun f => (f, xs)) (Fin.cons_self_tail (q := a))

variable {V : Type} [Fintype V] {G : SimpleGraph V} {s t : V}

theorem live_stamps (p : G.Walk s t) (T a : ℕ)
    (hn : a+17 ≤ Nat.clog 2 (Fintype.card V)) (hv : (scheme p T a).Valid) :
    let n := Fintype.card V
    let Q := scheme p T a
    let w := 3*baseLog n
    ∀ σ x k, k ≤ Q.m → ∀ xs, let A := Q.stamps σ x k
      (putArray w A).length ≤ 3*(10+2*(a+7))*Nat.clog 2 n ∧
      getArray w Q.L (putArray w A ++ xs) = (A,xs) := by
  obtain ⟨hl, hf⟩ := CutPlan.stamp_space p T a hn hv
  dsimp only
  intro σ x k hk xs
  exact ⟨(array_length _ _).le.trans hl, get_put_array _ _ (hf σ x k hk) xs⟩

end PathPrinting.Forest
