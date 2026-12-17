module

public import PathPrinting.Dialogue
public import PathPrinting.Recipe

@[expose] public section
noncomputable section
namespace PathPrinting.Dialogue
variable {Ω A B : Type} {q : Menu Ω}

/-- Each request receives a fresh draw, including repeated uses of the
same address. The world reader of `Menu` is not used in this interpretation. -/
def serve (f : ∀ i, Paid (q.Answer i)) : Dialogue q A → Paid A
  | .stop a => Paid.ret a
  | .ask i k => (f i).seq fun x => serve f (k x)

def request (q : Menu Ω) (i : q.Index) : Dialogue q (q.Answer i) :=
  .ask i .stop

def post (d : Dialogue q A) (g : A → B) : Dialogue q B :=
  d.bind fun x => .stop (g x)

variable (f : ∀ i, Paid (q.Answer i))

theorem serve_request (i : q.Index) : (request q i).serve f = f i := by
  simp only [request,serve,Paid.seq_ret]

theorem serve_bind (d : Dialogue q A) (k : A → Dialogue q B) :
    (d.bind k).serve f = (d.serve f).seq (fun a => (k a).serve f) := by
  induction d with
  | stop a => simp only [bind,serve,Paid.ret_seq]
  | ask i next ih => simp only [bind,serve,ih,Paid.seq_assoc]

theorem serve_post (d : Dialogue q A) (g : A → B) :
    (d.post g).serve f = (d.serve f).send g := by
  rw [post,serve_bind,← Paid.seq_ret ((d.serve f).send g),Paid.seq_send]
  simp only [serve]

end PathPrinting.Dialogue
