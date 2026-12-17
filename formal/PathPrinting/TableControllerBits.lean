module

public import PathPrinting.TableCycleBits

@[expose] public section
noncomputable section
namespace PathPrinting.Balls

variable {P : Settings} {V : Type} [Fintype V] {b A K k : ℕ} {α a C M : ℝ}

set_option synthInstance.maxSize 4096 in
/-- The two stacks have a quadratic log factor. The debit and cycle
counters together have only a linear one, even at the full cap K=N. -/
theorem Settings.Sized.console_bound
    (hs : P.Sized b A α (Fintype.card V) ((Fintype.card V:ℝ)^(-a)))
    (h : P.Ready b A α) (hn : 1 ≤ Fintype.card V) (hk : K ≤ Fintype.card V)
    (hm : M ≤ 4*(Fintype.card V:ℝ)^2) (hb : 1 ≤ b) (hA : b ≤ A)
    (ha : 0 < α) (ha' : α ≤ 1) (ha0 : 0 ≤ a) (hc : 0 ≤ C)
    (hbound : (A:ℝ) ≤ C*(widthLog (Fintype.card V):ℝ)^k) :
    let N := Fintype.card V
    let d := P.timer (P.repetitions b A α N ((N:ℝ)^(-a))) b A α N K M
    Fintype.card (ConsoleState V P b A α d) ≤
      2^(stackBits b A α N + counterFactor b k α a C * widthLog N) := by
  intro N d
  have hl : 1 ≤ widthLog N := by exact_mod_cast (widthLog_bound hn).1
  have hd := hs.timer_power h hn hk hm ha ha0 hc hbound
  apply ((hs.storage hn hb hA ha ha').counters d).trans
  exact Nat.pow_le_pow_right (by decide)
    (Nat.add_le_add_left (cycle_bits (b := b) hl hd) _)

end PathPrinting.Balls
