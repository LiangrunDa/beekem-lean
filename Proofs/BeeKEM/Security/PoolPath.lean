module

public import Proofs.BeeKEM.Security.PoolBranchLaw
public import Proofs.BeeKEM.Security.PathContext

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Pool

open IdealSecret

abbrev width (h N : Nat) : Fin h → Nat := fun _ ↦ N

abbrev Local (P : Suite) (N : Nat) := Pair P × Extra P N

abbrev Private (P : Suite) (W : Type) (n h N : Nat) :=
  (Root.Seed P n × W) × (Fin h → Local P N)

abbrev Sample (P : Suite) (W : Type) (n h N : Nat) :=
  Private P W n h N × (Fin N → P.PK)

variable {P : Suite} {W : Type} {n h N : Nat}

def place (fill : P.SK) (pool : Fin N → P.PK) (x : Fin h → Local P N) :
    Path.Blocks P (width h N) :=
  fun i ↦ (((x i).1, fun j ↦ (pool j, fill)), (x i).2)

def extend (fill : P.SK) (pool : Fin N → P.PK) (x : Private P W n h N) :
    Path.Sample P W n (width h N) :=
  (x.1, place fill pool x.2)

def expand (fill : P.SK) (t : Tape P (Private P W n h N) N) :
    Tape P (Path.Sample P W n (width h N)) N :=
  (extend fill (view t).peer t.1, (t.2.1.1, fun j ↦ ((view t).peer j, fill)), t.2.2)

def refresh (i : Fin h) (t : Tape P (Private P W n h N) N) : Sample P W n h N :=
  ((t.1.1, Function.update t.1.2 i (t.2.1.1, t.2.2)), (view t).peer)

theorem expand_refresh (fill : P.SK) (i : Fin h) (t : Tape P (Private P W n h N) N) :
    FiniteRefresh.refresh (X := fun _ : Fin h ↦ Path.Block P N) i (expand fill t) =
      extend fill (refresh i t).2 (refresh i t).1 := by
  refine Prod.ext rfl ?_
  funext j
  by_cases eq : j = i
  · subst j
    simp [FiniteRefresh.refresh, expand, extend, place, refresh]
  · simp [FiniteRefresh.refresh, expand, extend, place, refresh, Function.update_of_ne eq]

structure Delivery (P : Suite) (W : Type) (n h N : Nat) where
  encode : P.SK ↪ Bits n
  fill : P.SK
  observe : (Fin N → P.PK) → Path.Observer P W n h

namespace Delivery

variable (D : Delivery P W n h N)

def fixed (pool : Fin N → P.PK) : Path.Delivery P W n h :=
  ⟨D.encode, D.fill, D.observe pool⟩

def run (k : Nat) (b : Bool) (x : Sample P W n h N) : Bool :=
  (D.fixed x.2).run k b (extend D.fill x.2 x.1)

def context (b : Bool) (i : Fin h) : Context P (Private P W n h N) where
  count := N
  parent x p :=
    ((D.fixed p.peer).context (width h N) b i).parent (extend D.fill p.peer x) p
  message x p :=
    ((D.fixed p.peer).context (width h N) b i).message (extend D.fill p.peer x) p
  observe x p :=
    ((D.fixed p.peer).context (width h N) b i).observe (extend D.fill p.peer x) p

theorem legal (b : Bool) (i : Fin h) (len : P.SK → Nat)
    (same : ∀ m, len m = len D.fill) :
    (D.context b i).se.EqualLength len := by
  intro x p
  exact same _

theorem accept_expand (b : Bool) (i : Fin h) (key msg : Bool)
    (t : Tape P (Private P W n h N) N) :
    (D.context b i).accept key msg t =
      ((D.fixed (view t).peer).context (width h N) b i).accept key msg (expand D.fill t) := rfl

theorem accept_eq (b : Bool) (i : Fin h) (real : Bool)
    (t : Tape P (Private P W n h N) N) :
    (D.context b i).accept real real t =
      D.run (if real then i.val else i.val + 1) b (refresh i t) := by
  exact (D.accept_expand b i real real t).trans
    (((D.fixed (view t).peer).accept_eq (width h N) b i real (expand D.fill t)).trans
      (congrArg ((D.fixed (view t).peer).run (if real then i.val else i.val + 1) b)
        (expand_refresh D.fill i t)))

end Delivery
end Proofs.BeeKEM.Security.Batch.Pool
