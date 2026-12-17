module

public import PathPrinting.FastReach
public import PathPrinting.Settle

@[expose] public section
noncomputable section
namespace PathPrinting.Plan

open Flat
variable {V S : Type} {P : Pricing} {d m w : ℕ}
  {M : Plan P (Option (Tick V S)) d} {s t : Register d}
  (q : S → ℕ → Output V)

/-- Continuation value at an interior register. The extra option
introduced by the finite simulation is removed before settlement. -/
def suffix (M : Plan P (Option (Tick V S)) d) (s : Register d) (m : ℕ) :=
  settle q m ((M.execute (m+1) s).send Option.join)

theorem suffix_halt {o : Option (Tick V S)} (he : M.step s = .halt o) :
    M.suffix q s m = post q m (o,0) := by
  rw [suffix,execute,he,Paid.send_ret,settle,Paid.ret,PMF.pure_bind]
  rfl

theorem Viable.suffix_spend (h : M.Viable s m) (he : M.step s = .spend w t) :
    M.suffix q s m =
      (M.suffix q t (m-w)).map (fun y => (Scribe.keep none y.1,w+y.2)) := by
  obtain ⟨hw,hp,hv⟩ := h.spend he
  rw [suffix,execute,he,Paid.send_seq,settle_spend q m hw]
  rw [hv.stable (j := m) (k := m-w+1) (by omega) (by omega)]
  rfl

theorem Viable.suffix_ask (h : M.Viable s m) {Y : Type} {p : PMF Y}
    {ok : P Y p w} {next : Y → Register d} (he : M.step s = .ask p w ok next) :
    M.suffix q s m =
      (ticket p w).seq (fun i => M.suffix q (next i) (m-w)) := by
  obtain ⟨hw,hp,hv⟩ := h.ask he
  rw [suffix,execute,he,Paid.send_seq,settle_ticket q m p hw]
  apply Paid.seq_congr
  intro i j hij
  obtain ⟨y,hy,heq⟩ := (PMF.mem_support_map_iff _ _ _).mp hij
  have : y = i := (Prod.mk.inj heq).1
  subst i
  rw [(hv y hy).stable (j := m) (k := m-w+1) (by omega) (by omega)]
  rfl

end PathPrinting.Plan
