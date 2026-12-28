module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSampleValidate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online.Adaptive.Learning

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Scheme

open scoped Classical

variable {d w N : Nat} (E : Scheme d w)

variable (c : E.Code N)

noncomputable def used : Finset (Fin N) := (univ.image c.2).eraseNone

theorem used_le : (E.used c).card ≤ d :=
  (card_eraseNone_le _).trans (card_image_le.trans ((card_univ.trans E.size).le))

noncomputable def recover (y : ↥(E.used c) → E.Value) : E.Advice :=
  E.decode c.1 fun i ↦ (c.2 i).bind fun j ↦ if h : j ∈ E.used c then some (y ⟨j,h⟩) else none

theorem recover_eq (x : Fin N → E.Space) :
    E.recover c (fun j ↦ E.read (x j.val)) =
      E.decode c.1 (fun i ↦ (c.2 i).map fun l ↦ E.read (x l)) := by
  apply congrArg (E.decode c.1)
  funext i
  cases eq : c.2 i with
  | none => rfl
  | some j =>
    have mem : j ∈ E.used c := mem_eraseNone.mpr (mem_image.mpr ⟨i,mem_univ _,eq⟩)
    simp only [Option.bind_some,dite_eq_left mem,Option.map_some]

noncomputable def success : Set (Fin N → E.Space) :=
  (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ E.Space) (fun j ↦ j ∈ E.used c)) ⁻¹'
    E.validate (E.recover c) {j : Fin N // j ∉ E.used c}

theorem success_of {x : Fin N → E.Space} (ok :
    ∀ j, x j ∈ E.good (E.decode c.1 fun i ↦ (c.2 i).map fun l ↦ E.read (x l))) :
    x ∈ E.success c := by
  apply Set.mem_iUnion.mpr
  refine ⟨(fun j ↦ E.read (x j.val)),E.mem_train.mpr fun _ ↦ rfl,?_⟩
  rw [E.recover_eq]
  exact fun j _ ↦ ok j.val

theorem cover : E.common N ⊆ ⋃ c : E.Code N, E.success c := by
  intro x good
  obtain ⟨b,refs,ok⟩ := E.compress N x ((E.mem_common x).mp good)
  exact Set.mem_iUnion.mpr ⟨(b,refs),E.success_of _ ok⟩

end Scheme

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online.Adaptive.Learning
