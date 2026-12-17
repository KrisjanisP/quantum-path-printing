module

public import PathPrinting.TableLists
public import PathPrinting.BallStack

@[expose] public section
noncomputable section
namespace PathPrinting.Balls.Table

variable {V : Type} {m R : ℕ}

abbrev Desk (V : Type) (R m : ℕ) :=
  Fin (R+m+2) → Option (V ⊕ Fin (m+1) × V × V)

def commandCode (m : ℕ) : Stream.Command V → V ⊕ Fin (m+1) × V × V
  | .write x => .inl x
  | .call k x y => .inr (capNat m k, x, y)

def desk (R m : ℕ) (z : Stream.Stack V) : Desk V R m :=
  packList (R+m+2) (commandCode m) z

theorem tail_call_le {lo hi k : ℕ} {x y : V} {z : Stream.Stack V}
    (h : Stream.Tail lo hi z) (hm : Stream.Command.call k x y ∈ z) : k ≤ hi := by
  induction h with
  | nil => simp at hm
  | cons hlow hhigh ht ih =>
    simp only [List.mem_cons] at hm
    rcases hm with he | hm
    · cases he; exact hhigh
    · exact ih hm

theorem plan_call_le {k : ℕ} {x y : V} {z : Stream.Stack V}
    (h : Stream.Plan m R z) (hm : Stream.Command.call k x y ∈ z) : k ≤ m := by
  rcases h with ⟨l, rest, hl, ht, rfl⟩ | ⟨j, a, b, rest, hj, ht, rfl⟩
  · simp only [List.mem_append, List.mem_map] at hm
    rcases hm with ⟨v, _, he⟩ | hm
    · cases he
    · exact tail_call_le ht hm
  · simp only [List.mem_cons] at hm
    rcases hm with he | hm
    · cases he; exact hj
    · exact tail_call_le ht hm

theorem desk_inj {z w : Stream.Stack V} (hz : Stream.Plan m R z)
    (hw : Stream.Plan m R w) (he : desk R m z = desk R m w) : z = w := by
  apply packList_inj hz.length_le hw.length_le _ he
  intro a ha b hb hab
  cases a with
  | write x =>
    cases b with
    | write y => simpa [commandCode] using hab
    | call k y z => simp [commandCode] at hab
  | call k x y =>
    cases b with
    | write z => simp [commandCode] at hab
    | call j a b =>
      simp only [commandCode, Sum.inr.injEq, Prod.mk.injEq] at hab
      obtain ⟨hk, hx, hy⟩ := hab
      have hkj := capNat_inj (plan_call_le hz ha) (plan_call_le hw hb) hk
      subst j
      subst a
      subst b
      rfl

def readDesk (w : Desk V R m) : Stream.Stack V := by
  classical
  exact if h : ∃ z, Stream.Plan m R z ∧ desk R m z = w then Classical.choose h else []

theorem read_desk {z : Stream.Stack V} (hz : Stream.Plan m R z) :
    readDesk (desk R m z) = z := by
  have h : ∃ w, Stream.Plan m R w ∧ desk R m w = desk R m z := ⟨z, hz, rfl⟩
  simp only [readDesk, dite_eq_left h]
  exact desk_inj (Classical.choose_spec h).1 hz (Classical.choose_spec h).2

def deskWidth (R m u : ℕ) := (R+m+2)*(u+(m+(u+u))+2)

theorem desk_card [Fintype V] {u : ℕ} (hv : Fintype.card V ≤ 2^u) (R m : ℕ) :
    Fintype.card (Desk V R m) ≤ 2^deskWidth R m u := by
  have hd : m + 1 ≤ 2^m := Nat.lt_two_pow_self
  have hp : 0 < 2^u := by positivity
  have hm : 0 < 2^m := by positivity
  have hb : Fintype.card (Option (V ⊕ Fin (m+1) × V × V)) ≤
      2^(u+(m+(u+u))+2) := by
    have ht : (m+1) * (Fintype.card V * Fintype.card V) ≤
        2^m * (2^u * 2^u) :=
      Nat.mul_le_mul hd (Nat.mul_le_mul hv hv)
    have hbig : 0 < 2^m * (2^u * 2^u) := by positivity
    simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_prod,
      Fintype.card_fin, pow_add, pow_succ]
    nlinarith
  simp only [Desk, Fintype.card_fun, Fintype.card_fin, deskWidth]
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left hb _

end PathPrinting.Balls.Table
