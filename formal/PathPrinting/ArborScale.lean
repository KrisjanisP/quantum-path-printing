module

public import PathPrinting.ArborGuard
public import PathPrinting.ArborRetry

@[expose] public section
noncomputable section
namespace PathPrinting.Forest.Arbor
open SimpleGraph SeedWalk CutPlan Scribe

def clamp (n : ℕ) (hn : 0 < n) (x : ℕ) : ScaleSlot n :=
  if h : x ≤ 8*n ∧ x = 2^Nat.log 2 x then
    ⟨x,by omega,_,h.2⟩
  else ⟨1,by omega,0,rfl⟩

theorem clamp_eq (n : ℕ) (hn : 0 < n) (x : ℕ) : clamp n hn x = scaleSlot n hn x := by
  have h : (∃ i : ℕ, x = 2^i) ↔ x = 2^Nat.log 2 x := by
    constructor
    · rintro ⟨i,rfl⟩
      rw [Nat.log_pow (by decide : 1 < 2)]
    · exact fun he => ⟨_,he⟩
  unfold scaleSlot clamp
  by_cases hx : x ≤ 8*n ∧ x = 2^Nat.log 2 x
  · rw [dite_eq_left hx,dite_eq_left ⟨hx.1,h.mpr hx.2⟩]
  · rw [dite_eq_right hx,dite_eq_right (fun hs => hx ⟨hs.1,h.mp hs.2⟩)]

variable {V : Type} [Fintype V] (b : Setup V) (T a : ℕ)

def relay : Relay (alphabet V a) V (Symbol V a) (WorkCell V T a) where
  draw := ask .draw
  root z := ask (.root T z)
  pass z w := tick b T z (memory (Fintype.card V) (a+3)) (counterCap (Fintype.card V) T) w
  start := ((shape b.s T a).start (names V) (tags V a)).store
    (memory (Fintype.card V) (a+3)) (counterCap (Fintype.card V) T) 0
  source := b.s
  fuel := 2*counterCap (Fintype.card V) T+1
  count := attempts (Fintype.card V) a

/-- A single transition table at the component-call interface, shared
across graphs, capacities, distance caps, and oracle encodings. -/
def program : StreamState V a → Script V (a+2) (Tick V (StreamState V a))
  | none =>
    (ask (.scale : Call V (a+2))).post fun v =>
      let n := Fintype.card V
      let i := clamp n (Fintype.card_pos_iff.mpr ⟨b.s⟩) v
      .inr (none,some ⟨i,(counter (attempts n (a+2)) (attempts n (a+2)),none)⟩)
  | some ⟨i,x⟩ => ((relay b i.val (a+2)).step x).post
    (liftTick fun y => some ⟨i,y⟩)

variable {G : SimpleGraph V} (c : V → ℕ) (p : G.Walk b.s b.t)

theorem relay_eq :
    (relay b T a).toRetry (respond b G c) = atDesk p T a c b.f b.e b.g := by
  unfold relay Relay.toRetry atDesk Meter.writer
  dsimp only
  erw [Retry.mk.injEq]
  refine ⟨?_,?_,rfl,rfl,rfl,rfl⟩
  · funext z
    exact (serve_ask (respond b G c) (.root T z)).trans (root_eq b c p T z)
  · funext z w r
    exact tick_eq b T z _ _ w c p r

theorem relay_step (x : Desk V T a) :
    ((relay b T a).step x).serve (respond b G c) =
      (atDesk p T a c b.f b.e b.g).step x := by
  have hd : (relay b T a).draw.serve (respond b G c) = uniformCall (Symbol V a) :=
    serve_ask (respond b G c) (.draw : Call V a)
  have ht {A S : Type} [Fintype A] [Nonempty A] {P R : Retry V A S}
      (he : P = R) : HEq P.step R.step := by cases he; rfl
  have h : (relay b T a |>.toRetry (respond b G c)).step =
      (atDesk p T a c b.f b.e b.g).step := eq_of_heq (ht (relay_eq b T a c p))
  exact ((relay b T a).serve_step (respond b G c) hd x).trans (congrFun h x)

theorem program_eq (x : StreamState V a) :
    (program b a x).serve (respond b G c) = writerStep p a c b.f b.e b.g x := by
  rcases x with _ | ⟨i,x⟩
  · rw [program,Dialogue.serve_post]
    have he := serve_ask (respond b G c) (.scale : Call V (a+2))
    erw [he]
    simp only [respond,writerStep,branch,Paid.send_send]
    congr 1
    funext v
    erw [clamp_eq]
    rfl
  · rw [program,Dialogue.serve_post]
    erw [relay_step b i.val (a+2) c p x]
    rfl

end PathPrinting.Forest.Arbor
