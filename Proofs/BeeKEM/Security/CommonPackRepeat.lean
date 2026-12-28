module

public import Proofs.BeeKEM.Security.CommonPackLink
public import Proofs.BeeKEM.Security.CommonPackThrough
public import Proofs.BeeKEM.Security.CommonPackSupport

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

variable (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n)

theorem through {s : Slot q} {W N : Mask m q} (j : Slot q) (b : Bool) (v : Input P n m q h)
    (clean : Agrees v.side.1.1.1) (same : Before s W N)
    (yes : (transcript W hh g fill k A pad j b v).guess = true) :
    throughRow s (transcript (partialMask s N) hh g fill k A pad j b v).log =
      throughRow s (transcript W hh g fill k A pad j b v).log := by
  rw [transcript_eq] at yes
  rw [transcript_eq,transcript_eq]
  let D := device W hh g fill pad j v
  let E := device (partialMask s N) hh g fill pad j v
  have eq : D.src.initial = E.src.initial := same.truncated.initial hh fill j v
  have ok := same.matches_until hh g fill pad j v clean (tape pad v b) k
  have t := D.prefix_eq E _ k s ok 0 (none,∅) (A v.tags (.inl (.ready D.src.initial)))
    (Limited.start _) yes
  exact (congrArg (fun y ↦ throughRow s (E.trace (tape pad v b) k 0 (none,∅)
    (A v.tags (.inl (.ready y)))).log) eq.symm).trans t

def Causal (f : Slice m q) : Prop :=
  ∀ (s : Slot q) (xs ys : List (Query (User m))),
    throughRow s xs = throughRow s ys → f s xs = f s ys

theorem causal_before : Causal (m := m) (q := q) beforeRow :=
  fun _ _ _ eq ↦ before_of_through_eq eq

theorem causal_through : Causal (m := m) (q := q) throughRow := fun _ _ _ eq ↦ eq

variable (J : Design m q k (B*2^(q+1)) M)

theorem repeatsWith {f : Slice m q} (valid : Causal f) :
    ScanRows.RepeatsWith f hh g fill k A pad J := by
  intro j b r v clean yes s N same
  exact valid s _ _ (through hh g fill k A pad j b v clean same
    ((active_iff J hh g fill A pad j b r v).mp yes).2.1.2)

theorem repeats : ScanRows.Repeats hh g fill k A pad J :=
  repeatsWith hh g fill k A pad J causal_before

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack
