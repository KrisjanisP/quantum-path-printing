module

public import PathPrinting.PortRange
public import PathPrinting.PortTerminal
public import PathPrinting.AddressBus
public import PathPrinting.ListAdapter
public import PathPrinting.MatrixAdapter

@[expose] public section
noncomputable section
namespace PathPrinting.Electrical
open Physical SimpleGraph Forest Ten
open scoped GraphFlow

variable {V A : Type} [Fintype V] {G D : SimpleGraph V} {p q l r u : ℕ}
  {P : Ports G p} {C : Dial V} {x y : V}

/-- Choose the layout wiring before the raw adapter, answers and
deletion mask. This concerns the terminal read only. -/
def Socket.Equipped (P : Ports G p) :=
  ∀ D : SimpleGraph V, D ≤ G → ∀ C : Dial V, C.c = (fun _ => 2^p) →
    ∀ x y, x ≠ y → ∀ q : ℕ, ∃ e : Wiring (Balls.pair D C.c x y (2^q)) p q, P.Fits e ∧
      ∀ {A : Type} {r l u : ℕ} (label : V ↪ Word u) (B : Adapter V A p r l)
        (O : A → Word r), B.Supplies O P → ∀ keep, Adapter.Keeps G D keep →
          ∀ fallback home, Socket.Recorded P D C x y (2^q) e B O keep (bus label p q) fallback home

theorem Socket.equipped (P : Ports G p) (hp : ∀ v, Forest.ports G v ≤ 2^p) :
    Socket.Equipped P := by
  intro D hd C hc x y hne q
  obtain ⟨e,hf⟩ := Socket.wiring P hd hc hp hne q
  exact ⟨e,hf,fun label B O hb keep hk fallback home =>
    Socket.logged (C := C) hd hf hb hk (bus label p q) fallback home⟩

theorem Socket.Equipped.filtered [DecidableEq V] (h : Equipped P)
    {keep : V → V → Bool} (hd : D ≤ G) (hk : Adapter.Keeps G D keep)
    (ls : List (Spool.Frame V (Fin (2^p)))) (hc : C.c = fun _ => 2^p)
    (hne : x ≠ y) (q : ℕ) (label : V ↪ Word u) {B : Adapter V A p r l}
    {O : A → Word r} (hb : B.Supplies O P) (fallback : V) (home : A) :
    ∃ e : Wiring (Balls.pair (Spool.graph D ls) C.c x y (2^q)) p q, P.Fits e ∧
      Recorded P (Spool.graph D ls) C x y (2^q) e B O (Spool.retain keep ls)
        (bus label p q) fallback home := by
  obtain ⟨e,hf,hr⟩ := h _ ((Spool.graph_le D ls).trans hd) C hc x y hne q
  exact ⟨e,hf,hr label B O hb _ (Spool.keep_stack hk ls) fallback home⟩

variable [DecidableEq V] {R : Rules} {g n : ℕ} {β α : ℝ} {a : Fetch V (Fin (2^p))}

theorem dyadic_ports (h : Public R g n β α) (hn : Fintype.card V = n)
    (P : Ports G p) (hlo : 2 ≤ 2^p) (hhi : 2^p ≤ 2*n)
    (hc : ∀ v, ports G v ≤ 2^p) (ha : Numbering G a P.atPort) (s t : V) :
    Spool.Matched R g n β α P s t a ∧ Socket.Equipped P :=
  ⟨h.matched hn P hlo hhi hc ha s t,Socket.equipped P hc⟩

end PathPrinting.Electrical
