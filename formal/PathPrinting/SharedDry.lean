module

public import PathPrinting.TypedCheck

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical.Runner
open SimpleGraph Paid

variable {V I S : Type} [DecidableEq V] {P : Inventory} {j k : ℕ}

def bankJob {limit : ℕ} (step : Scribe (Arrow V I) S) (fee : ℕ)
    (read : Fetch V I) (y : V) (e f : Sym2 V) (n : ℕ)
    (c : Channel P read) (hk : 0 < k) (hf : 0 < fee)
    (tick : ∀ (_ : Fin (limit+2)) (_ : Verifier.Bank V n) (s : S), Job P j k 0 (step s)) :
    ∀ (fuel : ℕ) (_ : fuel ≤ limit) (s : S) (bank : Verifier.Bank V n),
      Job P j k 0 (((step.surcharge fee).run fuel s).send
        (fun z => if z.1 then Verifier.close y (z.2.foldl (Verifier.accept read e f) bank) else none))
  | 0, _, s, bank => by
      simpa [Scribe.run, Paid.send_ret] using
        (Job.pure (P := P) (d := j) (k := k) (a := 0) (none : Option Slip))
  | fuel+1, hFuel, s, bank => by
      let u : ∀ (z : Tick (Arrow V I) S) (bank' : Verifier.Bank V n), Job P j k 0 (match z with
        | .inl b => Paid.ret (if b then Verifier.close y bank' else none)
        | .inr (_,s') => ((step.surcharge fee).run fuel s').send
            (fun z => if z.1 then Verifier.close y (z.2.foldl (Verifier.accept read e f)
              bank') else none)) := fun z bank' => by
        cases z with
        | inl b => exact Job.pure _
        | inr p => exact bankJob step fee read y e f n c hk hf tick fuel (by omega) p.2 bank'
      apply Job.same ((tick ⟨fuel+1, by omega⟩ bank s).seq fun z =>
        (c.bill fee hk hf e f z bank).seq fun q => u z q.2)
      simp only [Scribe.run, Paid.send_seq]
      simp only [Paid.seq, Scribe.surcharge, PMF.bind_map]
      congr 1
      funext w
      rcases w with ⟨z,w⟩
      rcases z with b | ⟨v,s'⟩
      · simp [Paid.send, Paid.ret, PMF.pure_bind, PMF.pure_map]
      · cases v <;> simp [Paid.ret, PMF.pure_bind, Paid.send,
          PMF.map_comp, Function.comp_def, Scribe.append, List.foldl_cons, Nat.add_assoc]

def attemptJob {d : ℕ} (r : Runner V I S) (D : SimpleGraph V) (a : Fetch V I)
    (x y : V) (n m : ℕ) (e f b : D.edgeSet) (hj : j < d) (hk : 0 < k)
    (c : Channel P (remove a b.val)) (hf : 0 < r.fee)
    (tick : ∀ (_ : Fin (r.fuel+2)) (_ : Verifier.Bank V n) (s : S),
      Job P j k 0 (r.writer (D.deleteEdges {b.val}) (remove a b.val) s))
    (u : ℕ := k*m) (hu : u = k*m := by rfl) :
    Job P d k 1 (r.attempt D a x y n m e f b) := by
  let step := r.writer (D.deleteEdges {b.val}) (remove a b.val)
  let read := remove a b.val
  let child := bankJob (limit := r.fuel) step r.fee read y e.val f.val n c hk hf tick r.fuel (le_refl _)
    (r.start (D.deleteEdges {b.val}) x y) (Verifier.init x n)
  apply Job.same ((child.enter hj hk m u hu).map Option.join)
  dsimp only [child, step, read, attempt]
  rw [dry_eq, Paid.timeout_send, Paid.send_send]
  congr 1
  funext z
  cases z with
  | none => rfl
  | some z =>
    rcases z with ⟨b,l⟩
    cases b <;> simp [verify, Verifier.close, Verifier.unpack_foldl, Verifier.unpack_init]

theorem attemptJob_law {d : ℕ} (r : Runner V I S) (D : SimpleGraph V) (a : Fetch V I)
    (x y : V) (n m : ℕ) (e f b : D.edgeSet) (hj : j < d) (hk : 0 < k)
    (c : Channel P (remove a b.val)) (hf : 0 < r.fee)
    (tick : ∀ (_ : Fin (r.fuel+2)) (_ : Verifier.Bank V n) (s : S),
      Job P j k 0 (r.writer (D.deleteEdges {b.val}) (remove a b.val) s))
    (u : ℕ) (hu : u = k*m) :
    (attemptJob r D a x y n m e f b hj hk c hf tick u hu).code.flat.law =
      (r.attempt D a x y n m e f b).map (fun z => (z.1, 1+k*z.2)) :=
  (attemptJob r D a x y n m e f b hj hk c hf tick u hu).correct

end PathPrinting.Electrical.Runner
