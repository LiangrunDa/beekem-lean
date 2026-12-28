module

public import Proofs.BeeKEM.Security.PhaseCostGroupedSelect
public import Proofs.BeeKEM.Security.PhaseGroupedOriginal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Grouped.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Wide.Select.Common.Pack.Meter (UnitCode)
open Cost (Tick)
open Lottery (Short)

open Phase.Auto (serial Cuts)
open Phase.Meter (Schedule word word_steps)
open Wide.Select.Meter.Log (fillBound fill_poly)
open Cost.Path (table table_value table_steps)

section Single

variable {n N Q b : Nat} {I : Partition Q N} (R : Schedule I)

abbrev Record (n : Nat) (I : Partition Q N) :=
  Σ i : Fin N, Fin (I.left i) → Bits n

def record (I : Partition Q N) (d : Seed n N Q) : Record n I :=
  let x := ticket n N Q d
  ⟨x.1,truncate ((I.ord x.1).trans (I.le x.1)) x.2⟩

def read (d : Seed n N Q) : Tick (Record n I) :=
  let x : Fin N × Fin (2^(n*Q)) := finProdFinEquiv.symm d
  let w := R.load x.1
  let p := table fun j : Fin w.value.lo ↦ word n Q x.2 (j.castLE (w.value.ordered.trans w.value.limit))
  have eq : I.left x.1 = w.value.lo := by simp only [w,R.correct]; rfl
  ⟨⟨x.1,fun i ↦ p.value (i.cast eq)⟩,w.steps+p.steps+12⟩

theorem read_value (d : Seed n N Q) : (read R d).value = record I d := by
  simp only [read,record,table_value,word]
  refine congrArg (Sigma.mk _) ?_
  funext j a
  rfl

theorem read_steps (d : Seed n N Q) (fee : R.Within b) :
    (read R d).steps ≤ b + fillBound Q (fillBound n 10) + 12 := by
  let x : Fin N × Fin (2^(n*Q)) := finProdFinEquiv.symm d
  let w := R.load x.1
  apply Nat.add_le_add_right _ 12
  apply Nat.add_le_add (fee x.1)
  have le := w.value.ordered.trans w.value.limit
  exact (table_steps (fun i : Fin w.value.lo ↦ word_steps x.2 (i.castLE le))).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) 2)

theorem record_serial (i : Fin N) (p : Fin (I.left i) → Bits n) (s : Fin Q → Bits n) :
    record I (serial i (overwrite s p)) = ⟨i,p⟩ := by
  let a : Fin N × (Fin Q → Bits n) → Record n I := fun x ↦
    ⟨x.1,truncate ((I.ord x.1).trans (I.le x.1)) x.2⟩
  exact (congrArg a ((ticket n N Q).apply_symm_apply (i,overwrite s p))).trans
    (congrArg (Sigma.mk i) (truncate_overwrite ((I.ord i).trans (I.le i)) s p))

end Single

variable {bits m q N B : Nat → Nat} {J : Cuts q N}

abbrev Records (bits : Nat → Nat) (J : Cuts q N) := fun z ↦ Record (bits z) (J z)

def history (bits : Nat → Nat) (J : Cuts q N) : Selectors bits q N (Records bits J) :=
  fun z ↦ record (J z)

def readPrefix (bits : Nat → Nat) (R : Schedules J) : Reader (history bits J) where
  read z := read (R z)
  correct z := read_value (R z)

theorem readPrefix_fast (pn : PolyBound bits) (pq : PolyBound q) (R : Schedules J)
    (load : Timely R) : (readPrefix bits R).Fast := by
  obtain ⟨b,pb,fee⟩ := load
  let size := fill_poly (pq.add (PolyBound.const 1)) (fill_poly pn (PolyBound.const 10))
  exact ⟨_,(pb.add size).add (PolyBound.const 12),fun z d ↦ read_steps (R z) d (fee z)⟩

def byPrefix {F : Choices (Records bits J) m q B} (V : Builders F) (R : Schedules J) :
    Generators (specialize F (history bits J)) :=
  select V (readPrefix bits R)

theorem byPrefix_fast {F : Choices (Records bits J) m q B}
    (V : Builders F) (R : Schedules J) (pn : PolyBound bits) (pq : PolyBound q)
    (ok : Ready V) (load : Timely R) : Fast (byPrefix V R) :=
  select_fast V (readPrefix bits R) ok (readPrefix_fast pn pq R load)

theorem prefixOnly (F : Choices (Records bits J) m q B) :
    PrefixOnly J (specialize F (history bits J)) := by
  intro z k i p s t
  simp only [specialize,history,record_serial]

theorem indexOnly (bits : Nat → Nat) (J : Cuts q N) (F : IndexChoices m q N B) :
    PrefixOnly J (specialize F (index bits q N)) := by
  apply PrefixOnly.stage
  intro z k i s t
  simp only [specialize,index,serial,Equiv.apply_symm_apply]

theorem fixedOnly (bits : Nat → Nat) (J : Cuts q N) (D : Pack.Online.Schedule m q B) :
    PrefixOnly J (fixed bits N D) :=
  PrefixOnly.constant J fun _ _ _ _ ↦ rfl

end Proofs.BeeKEM.Security.Live.Phase.Grouped.Meter
