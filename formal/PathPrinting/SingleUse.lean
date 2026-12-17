module

public import PathPrinting.Dialogue

@[expose] public section
noncomputable section
namespace PathPrinting.Dialogue

variable {Ω A B : Type} {q : Menu Ω} {S T U : q.Index → Prop}

/-- Every reply removes the address of the query that produced it.
This tests the syntax, even at replies that the sampling law excludes. -/
def Once : Dialogue q A → (q.Index → Prop) → Prop
  | .stop _, _ => True
  | .ask i next, S => S i ∧ ∀ a, (next a).Once (fun j => S j ∧ j ≠ i)

theorem Once.mono {t : Dialogue q A} (h : t.Once S) (hs : ∀ i, S i → T i) : t.Once T := by
  induction t generalizing S T with
  | stop => trivial
  | ask i next ih =>
    exact ⟨hs i h.1,fun a => ih a (h.2 a) (fun j hj => ⟨hs j hj.1,hj.2⟩)⟩

theorem Once.bind {t : Dialogue q A} {k : A → Dialogue q B} (h : t.Once S)
    (hk : ∀ a, (k a).Once T) (hs : ∀ i, S i → U i) (ht : ∀ i, T i → U i)
    (hd : ∀ i, S i → T i → False) : (t.bind k).Once U := by
  induction t generalizing S U with
  | stop a => exact (hk a).mono ht
  | ask i next ih =>
    refine ⟨hs i h.1,fun a => ih a (h.2 a) ?_ ?_ ?_⟩
    · exact fun j hj => ⟨hs j hj.1,hj.2⟩
    · exact fun j hj => ⟨ht j hj,by rintro rfl; exact hd _ h.1 hj⟩
    · exact fun j hj => hd j hj.1

theorem Once.congr {t : Dialogue q A} (h : t.Once S) {u v : Ω}
    (he : ∀ i, S i → q.read i u = q.read i v) : t.eval u = t.eval v := by
  induction t generalizing S with
  | stop => rfl
  | ask i next ih =>
    rw [eval,eval,he i h.1]
    exact ih _ (h.2 _) (fun j hj => he j hj.1)

/-- A request with an immediate deterministic postprocessing. -/
def get (q : Menu Ω) (i : q.Index) (f : q.Answer i → A) : Dialogue q A :=
  .ask i (fun x => .stop (f x))

theorem once_get {i : q.Index} {f : q.Answer i → A} (h : S i) :
    (get q i f).Once S := ⟨h,fun _ => trivial⟩

/-- A pointwise work bound that also restricts where a block may read. -/
def Block (t : Dialogue q A) (S : q.Index → Prop) (b : ℕ) :=
  t.Once S ∧ ∀ w, t.work w ≤ b

theorem Block.stop (x : A) (S : q.Index → Prop) (b : ℕ) :
    (Dialogue.stop (q := q) x).Block S b := ⟨trivial,fun _ => Nat.zero_le _⟩

theorem Block.get {i : q.Index} {f : q.Answer i → A} {b : ℕ}
    (h : S i) (hp : q.price i ≤ b) : (Dialogue.get q i f).Block S b :=
  ⟨once_get h,fun _ => hp⟩

theorem Block.mono {t : Dialogue q A} {b c : ℕ} (h : t.Block S b)
    (hs : ∀ i, S i → T i) (hc : b ≤ c) : t.Block T c :=
  ⟨h.1.mono hs,fun w => (h.2 w).trans hc⟩

theorem Block.bind {t : Dialogue q A} {k : A → Dialogue q B} {b c : ℕ}
    (h : t.Block S b) (hk : ∀ a, (k a).Block T c) (hs : ∀ i, S i → U i)
    (ht : ∀ i, T i → U i) (hd : ∀ i, S i → T i → False) :
    (t.bind k).Block U (b+c) :=
  ⟨h.1.bind (fun a => (hk a).1) hs ht hd,fun w => by
    rw [work_bind]; exact Nat.add_le_add (h.2 _) ((hk _).2 _)⟩

end PathPrinting.Dialogue
