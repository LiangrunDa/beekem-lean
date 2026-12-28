module

public import Proofs.BeeKEM.Security.PhaseLearningPruneAdvice
public import Proofs.BeeKEM.Security.PhaseLearningColorPruneFit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Advice

open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open HeldOut (Trace)

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide.Select.Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open scoped ENNReal
open Pack.Keyed (Policy)
open Neighborhood (Coord value)
open Pack.Labeling (coor Site permitted)
open Joint (limits)

section Shapes

variable {m q k B W : Nat} {pool : Set (Trace m)}

def lower (q : Nat) (v : Trace m) : Coord m q → Bool :=
  value (Common.least q (Common.all m) v)

def upper (q k : Nat) (v : Trace m) : Coord m q → Bool :=
  permitted k v

def signature (q k : Nat) (base : Coord m q → Bool) (v : Trace m) (c : Coord m q) :=
  if base c then upper q k v c else lower q v c

def Counted (q k B : Nat) (pool : Set (Trace m)) : Prop :=
  (∀ v ∈ pool, Possible q k v) ∧ ∃ base : Coord m q → Bool,
    Nat.card (Set.range fun v : pool ↦ signature q k base v.val) ≤ B

theorem Counted.of_lower (valid : ∀ v ∈ pool, Possible q k v)
    (few : Nat.card (Set.range fun v : pool ↦ lower q v.val) ≤ B) :
    Counted q k B pool :=
  ⟨valid,fun _ ↦ false,few⟩

theorem Counted.of_upper (valid : ∀ v ∈ pool, Possible q k v)
    (few : Nat.card (Set.range fun v : pool ↦ upper q k v.val) ≤ B) :
    Counted q k B pool :=
  ⟨valid,fun _ ↦ true,few⟩

theorem fit_signature (F : Feature m q W) (v : Trace m) (base : Coord m q → Bool)
    (ok : Possible q k v) :
    (limits F k v).Fits (signature q k base v ∘ coor) := by
  intro c
  rw [Function.comp_apply,Labeling.Limits.coor_site]
  have sound := (Joint.sound_iff (F := F) (k := k) v).mpr ok c
  unfold signature
  split
  · exact ⟨sound,id⟩
  exact ⟨id,sound⟩

theorem Counted.feasible (ok : Counted q k B pool) (F : Feature m q W) :
    Feasible F k B pool := by
  classical
  obtain ⟨valid,base,few⟩ := ok
  let a := fun v : pool ↦ signature q k base v.val
  let I := Set.range a
  let : Fintype I := Fintype.ofFinite _
  have le : Fintype.card I ≤ Fintype.card (Fin B) := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card]
    exact few
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
  let rules := Function.extend f (fun i : I ↦ i.val ∘ coor)
    (fun _ : Fin B ↦ fun _ : Site m q ↦ false)
  apply feasible_rules.mpr
  refine ⟨rules,fun v hv ↦ ?_⟩
  let i : I := ⟨_,⟨v,hv⟩,rfl⟩
  refine ⟨f i,?_⟩
  rw [show rules (f i) = i.val ∘ coor from f.injective.extend_apply _ _ i]
  exact fit_signature F v base (valid v hv)

theorem Counted.of_labels {ι : Type} [Finite ι] (size : Nat.card ι ≤ B)
    (base : Coord m q → Bool) (label : pool → ι)
    (valid : ∀ v ∈ pool, Possible q k v)
    (same : ∀ v w : pool, label v = label w →
      signature q k base v.val = signature q k base w.val) :
    Counted q k B pool := by
  classical
  let a := fun v : pool ↦ signature q k base v.val
  let I := Set.range a
  let rep : I → pool := fun i ↦ i.property.choose
  have rep_eq (i : I) : a (rep i) = i.val := i.property.choose_spec
  have inj : Function.Injective (label ∘ rep) := by
    intro i j eq
    exact Subtype.ext ((rep_eq i).symm.trans ((same _ _ eq).trans (rep_eq j)))
  exact ⟨valid,base,(Nat.card_le_card_of_injective _ inj).trans size⟩

theorem Counted.of_expired (expired : ∀ v ∈ pool, ∀ c, upper q k v c = true) :
    Counted q k 1 pool := by
  apply Counted.of_labels (ι := Unit) (by simp) (fun _ ↦ true) (fun _ ↦ ())
  · intro v hv
    apply (Joint.sound_iff (F := ⟨fun _ _ ↦ (0 : Fin 1)⟩) (k := k) (q := q) v).mp
    exact fun c _ ↦ expired v hv c
  intro v w _
  funext c
  exact (expired _ v.2 c).trans (expired _ w.2 c).symm

theorem Counted.of_no_compromise
    (none : ∀ v ∈ pool, ∀ x s, Query.compromise x s ∉ v.log) :
    Counted q k 1 pool := by
  apply Counted.of_expired
  intro v hv c
  cases c with
  | inl x => exact Labeling.permitted_initial.mpr fun s h ↦ False.elim (none _ hv x s h)
  | inr _ => exact Labeling.permitted_row.mpr fun x s h ↦ False.elim (none _ hv x s h)

end Shapes

variable {P : Nat → Suite} {bits m q N B h W : Nat → Nat}
    {J : Cuts q N} {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q}

section Pools

variable (J : Cuts q N) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

def byStage (z k : Nat) (i : Fin (N z)) : Set (Trace (m z)) :=
  {v | ∃ d : Seeds bits q N z, (ticket (bits z) (N z) (q z+1) d).1 = i ∧
    v ∈ Joint.scored k (Joint.outputs J hh K e f A z k d)}

def Counts (B : Nat → Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ i, Counted (q z) k (B z) (byStage J hh K e f A z k i)

end Pools

theorem Counts.full (ok : Counts J hh K e f A B) (F : Fields bits m q N W) :
    Full J hh K e f A F B := by
  intro z k hk d
  let i := (ticket (bits z) (N z) (q z+1) d).1
  obtain ⟨D,valid⟩ := (ok z k hk i).feasible (F z k d)
  exact ⟨D,fun v hv ↦ valid v ⟨d,rfl,hv⟩⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Advice
