module

public import Proofs.BeeKEM.Security.PoolSelection
public import Proofs.BeeKEM.Security.PoolRefresh

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Pool

variable {P : Suite} {W : Type} {N : Nat}

abbrev Register (P : Suite) (W : Type) (N : Nat) := W × Pair P × (Fin N → Pair P)
abbrev Extra (P : Suite) (N : Nat) := (Fin N → P.DK) × (Fin N → P.Coins)

def registered (x : Register P W N) : Public P N :=
  ⟨x.2.1.1, fun i ↦ (x.2.2 i).1⟩

def separate (t : Tape P W N) : Register P W N × Extra P N := ((t.1, t.2.1), t.2.2)

def localTape (s : Selection N) (x : Register P W N) (u : Extra P s.width) :
    Tape P W s.width := (x.1, (x.2.1, s.read x.2.2), u)

def Selection.extra (s : Selection N) (u : Extra P N) : Extra P s.width :=
  (s.read u.1, s.read u.2)

theorem local_view (s : Selection N) (x : Register P W N) (u : Extra P s.width) :
    view (localTape s x u) = s.publicView (registered x) := rfl

theorem local_derived (s : Selection N) (b : Bool) (t : Tape P W N) :
    derived (localTape s (separate t).1 (s.extra (separate t).2)) b =
      s.read (derived t b) := by
  cases b <;> rfl

structure KeyTest (P : Suite) (W : Type) (N : Nat) where
  select : W → Public P N → Selection N
  finish : ∀ w p, (Fin (select w p).width → P.Coins) → (Fin (select w p).width → P.DK) → Bool

namespace KeyTest

variable (B : KeyTest P W N)

def chosen (x : Register P W N) := B.select x.1 (registered x)

def run (b : Bool) (x : Register P W N) (u : Extra P (B.chosen x).width) : Bool :=
  B.finish x.1 (registered x) u.2 (derived (localTape (B.chosen x) x u) b)

def compile : HKR P W where
  count := N
  finish w p coins keys := B.finish w p ((B.select w p).read coins) ((B.select w p).read keys)

theorem exact_run (b : Bool) (t : Tape P W N) :
    B.compile.run b t =
      B.run b (separate t).1 ((B.chosen (separate t).1).extra (separate t).2) := by
  cases b <;> rfl

end KeyTest

structure MessageTest (P : Suite) (W : Type) (N : Nat) where
  select : W → Public P N → Selection N
  choose : W → Public P N → Bool → P.SK
  finish : ∀ w p, (Fin (select w p).width → P.CT) → Bool

namespace MessageTest

variable (C : MessageTest P W N)

def chosen (x : Register P W N) := C.select x.1 (registered x)

def run (b : Bool) (x : Register P W N) (u : Extra P (C.chosen x).width) : Bool :=
  C.finish x.1 (registered x)
    (encrypt (P := P) u.1 (C.choose x.1 (registered x) b) u.2)

def compile : CPA P W where
  count := N
  choose := C.choose
  finish w p ct := C.finish w p ((C.select w p).read ct)

theorem exact_run (b : Bool) (t : Tape P W N) :
    C.compile.run b t =
      C.run b (separate t).1 ((C.chosen (separate t).1).extra (separate t).2) := rfl

theorem legal (len : P.SK → Nat)
    (h : ∀ w p, len (C.choose w p true) = len (C.choose w p false)) :
    C.compile.EqualLength len := h

end MessageTest

end Proofs.BeeKEM.Security.Batch.Pool
