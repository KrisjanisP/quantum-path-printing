module

public import PathPrinting.ReadLoop

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical

/-- Relabeling states commutes with the retry loop when it preserves the guard and step law. -/
theorem retryJump_map {X Y : Type} (decode : X → Y)
    {g : X → Bool} {g' : Y → Bool}
    {f : X → PMF (Option X)} {f' : Y → PMF (Option Y)}
    (hg : ∀ a, g a = g' (decode a))
    (hf : ∀ a, (f a).map (Option.map decode) = f' (decode a))
    (n : ℕ) (a : X) :
    (retryJump g f n a).map (Option.map decode) = retryJump g' f' n (decode a) := by
  induction n generalizing a with
  | zero =>
    simp only [retryJump, hg a]
    split <;> simp only [PMF.pure_map, Option.map_none, Option.map_some]
  | succ n ih =>
    simp only [retryJump, hg a]
    split
    · rw [PMF.map_bind, ← hf a, PMF.bind_map]
      congr 1
      funext o
      cases o with
      | none => simp only [Function.comp_apply, Option.map_none, PMF.pure_map]
      | some t => exact ih t
    · simp only [PMF.pure_map, Option.map_some]

/-- Decoding the readout commutes with monitoring if the read law, guard and step agree. -/
theorem monitored_map {S X Y : Type} (decode : X → Y)
    {r : S → PMF X} {r' : S → PMF Y}
    {g : S × X → Bool} {g' : S × Y → Bool}
    {f : S × X → PMF (Option S)} {f' : S × Y → PMF (Option S)}
    (hr : ∀ s, (r s).map decode = r' s)
    (hg : ∀ a, g a = g' (a.1, decode a.2))
    (hf : ∀ a, f a = f' (a.1, decode a.2))
    (n : ℕ) (s : S) :
    (monitored r g f n s).map (Option.map (fun a => (a.1, decode a.2))) =
      monitored r' g' f' n s := by
  let e : S × X → S × Y := fun a => (a.1, decode a.2)
  have hInspect (t : S) : (inspect r t).map e = inspect r' t := by
    unfold inspect
    rw [← hr t, PMF.map_comp, PMF.map_comp]
    rfl
  have hRescan (a : S × X) :
      (rescan r f a).map (Option.map e) = rescan r' f' (e a) := by
    unfold rescan
    rw [hf a, PMF.map_bind]
    congr 1
    funext o
    cases o with
    | none => simp only [PMF.pure_map, Option.map_none]
    | some t =>
      change ((inspect r t).map some).map (Option.map e) = (inspect r' t).map some
      rw [← hInspect t, PMF.map_comp, PMF.map_comp]
      rfl
  change (monitored r g f n s).map (Option.map e) = _
  unfold monitored
  rw [PMF.map_bind, ← hInspect s, PMF.bind_map]
  congr 1
  funext a
  exact retryJump_map e hg hRescan _ a

end PathPrinting.Electrical
