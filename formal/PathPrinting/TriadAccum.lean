module

public import PathPrinting.TriadBundle

@[expose] public section
namespace PathPrinting.Blocks.Triad

variable {k e d : ℕ}

def copies (q : Circuit k e) (d : ℕ) : (m : ℕ) → m ≤ d → Script k e d
  | 0, _ => []
  | i+1, h => copies q d i (by omega) ++ q.map (Pin.query ⟨i,h⟩)

theorem copies_length (q : Circuit k e) (m : ℕ) (hm : m ≤ d) :
    (copies q d m hm).length = m*q.length := by
  induction m with
  | zero => simp [copies]
  | succ i ih => rw [copies,List.length_append,ih,List.length_map,Nat.succ_mul i]

def stepBits (f : Hash.Bits d) (m : ℕ) : Hash.Bits d :=
  fun j => if j.val < m then f j else 0

theorem stepBits_update (f : Hash.Bits d) (i : ℕ) (hi : i < d) :
    Function.update (stepBits f i) ⟨i,hi⟩ (stepBits f i ⟨i,hi⟩+f ⟨i,hi⟩) =
      stepBits f (i+1) := by
  funext j
  by_cases h : j = ⟨i,hi⟩
  · subst j
    simp [stepBits]
  · have hn : j.val ≠ i := fun hz => h (Fin.ext hz)
    have he : j.val < i+1 ↔ j.val < i := by omega
    simp only [Function.update_of_ne h,stepBits,he]

theorem copies_run (q : Circuit k e) (p : Fin d → Addr e)
    (t : B) (f : Hash.Bits d)
    (hq : ∀ j v, run q (p j) (0,0,0,v) = (0,0,0,v+f j)) (m : ℕ) (hm : m ≤ d) :
    execute (copies q d m hm) p (0,0,0,0,0,t) = (0,0,0,stepBits f m,0,t) := by
  induction m with
  | zero =>
    have hz : stepBits f 0 = 0 := by funext j; simp [stepBits]
    rw [hz]; rfl
  | succ i ih =>
    rw [copies,execute_append,ih]
    let j : Fin d := ⟨i,hm⟩
    have h := query_run q p j (stepBits f i) 0 t (0,0,0,stepBits f i j)
    rw [hq,insert,Function.update_eq_self,insert] at h
    exact h.trans (by rw [stepBits_update f i hm])

theorem clear_iff (s : Hash.Bits d) :
    (Hash.numeral d s).val = 0 ↔ ∀ i, s i = 0 := by
  have hz : (Hash.numeral d).symm 0 = 0 := by
    funext j
    simp [Hash.numeral_symm_apply]
  change (Hash.numeral d s).val = (0 : Addr d).val ↔ _
  rw [← Fin.ext_iff,← Equiv.eq_symm_apply,hz]
  exact funext_iff

def maskScript (q : Circuit k e) (d : ℕ) : Script k e d :=
  let l := copies q d d le_rfl
  l ++ (zeroCircuit k d 1).map Pin.test ++ l.reverse

theorem script_length (q : Circuit k e) (d : ℕ) :
    (maskScript q d).length = 2*(d*q.length)+(2*(d+1)+1) := by
  simp only [maskScript,List.length_append,List.length_reverse,copies_length,
    List.length_map,zero_length]
  omega

theorem script_run (q : Circuit k e) (p : Fin d → Addr e)
    (t : B) (f : Hash.Bits d)
    (hq : ∀ j v, run q (p j) (0,0,0,v) = (0,0,0,v+f j)) :
    execute (maskScript q d) p (0,0,0,0,0,t) =
      (0,0,0,0,0,t+(if ∀ j, f j = 0 then 1 else 0)) := by
  have h (u : B) : execute (copies q d d le_rfl) p (0,0,0,0,0,u) = (0,0,0,f,0,u) := by
    rw [copies_run q p u f hq,show stepBits f d = f by funext j; simp [stepBits,j.isLt]]
  have ht := test_run (zeroCircuit k d 1) p 0 f (0,0,0,t)
  rw [zero_run,keep,keep] at ht
  simp only [clear_iff] at ht
  rw [maskScript,execute_append,execute_append,h,ht,← h,reverse]

end PathPrinting.Blocks.Triad
