module

public import Proofs.BeeKEM.Security.FlexLaw
public import Proofs.BeeKEM.Security.RawOutput

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch.Path.Boundary

open MeasureTheory IdealSecret
open scoped ENNReal

variable {P : Suite} {W : Type} {n h N : Nat}

structure Source (P : Suite) (W : Type) (h N : Nat) where
  depth : Nat
  top : W → Pair P
  rest : W → Fin h → Pool.Local P N

variable (J : Source P W h N)

def Source.put (s : Pool.Private P W n h N) : Pool.Private P W n h N :=
  let w := s.1.2
  ((((s.1.1.1.1,J.top w),s.1.1.2),w),
    fun l ↦ if l.val < J.depth then s.2 l else J.rest w l)

def Source.load {Y : Type} (x : Pool.Sample P W n h N × Y) : Pool.Sample P W n h N × Y :=
  ((J.put x.1.1,x.1.2),x.2)

def Source.localTape {Y : Type} (s : Pool.Private P W n h N × Y) :
    Pool.Private P W n h N × Y := (J.put s.1,s.2)

def Source.trial {Y : Type} {d : Nat} (t : Tape P (Pool.Private P W n h N × Y) d) :
    Tape P (Pool.Private P W n h N × Y) d := (J.localTape t.1,t.2)

theorem put_update (i : Fin h) (live : i.val < J.depth)
    (s : Pool.Private P W n h N) (a : Pool.Local P N) :
    J.put (s.1,Function.update s.2 i a) =
      ((J.put s).1,Function.update (J.put s).2 i a) := by
  refine Prod.ext rfl ?_
  funext j
  by_cases hit : j = i
  · subst j
    simp only [Source.put,Function.update_self,live,↓reduceIte]
  · simp only [Source.put,Function.update_of_ne hit]

theorem flex_refresh (i : Fin h) (live : i.val < J.depth) (t : Flex.Tape P W n h N) :
    Flex.refresh i (J.trial t) = J.load (Flex.refresh i t) := by
  unfold Flex.refresh Source.load Pool.refresh
  rw [put_update J i live t.1.1]
  rfl

theorem raw_refresh (i : Fin h) (live : i.val < J.depth) (t : Raw.Tape P W n h N) :
    Raw.refresh i (J.trial t) = J.load (Raw.refresh i t) := by
  unfold Raw.refresh Source.load Pool.refresh
  rw [put_update J i live t.1.1]
  rfl

theorem shrink (i : Fin h) (t : Flex.Extended P W n h N) :
    Flex.shrink i (J.trial t) = J.trial (Flex.shrink i t) := rfl

theorem plug (i : Fin h) (live : i.val < J.depth) (w : Raw.Sample P W n h N)
    (a : Pool.Local P N) (r : Bits n) :
    J.load (Raw.plug i w a r) = Raw.plug i (J.load w) a r := by
  unfold Source.load Raw.plug
  rw [put_update J i live w.1.1]

def Source.side (u : Raw.Side P W n h N) : Raw.Side P W n h N := (J.load u.1,u.2)

theorem reseed (i : Fin h) (live : i.val < J.depth)
    (u : Root.Seed P n × Raw.Side P W n h N) :
    J.load (Raw.reseed i u) = Raw.reseed i (u.1,J.side u.2) := plug J i live _ _ _

end Proofs.BeeKEM.Security.Batch.Path.Boundary
