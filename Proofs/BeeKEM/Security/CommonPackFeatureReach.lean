module

public import Proofs.BeeKEM.Security.CommonPackFeatureSmall

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature

open MeasureTheory IdealSecret SingleChallenge Batch.Path

theorem groups_iff {α : Type} {m q W B : Nat} (F : Feature m q W)
    (use : Access m) (k : Nat) (trace : α → Transcript (User m)) (pos : 0 < B) :
    (∃ g : α → Fin B, (F.data trace g use).LocalChecks k) ↔ F.AllSmall use k trace B := by
  rw [← F.exists_iff trace use k pos,F.all_small_iff _ _ _ pos]
  exact exists_congr fun T ↦ forall_congr' fun a ↦
    (F.accepts_earliest use k T (trace a) pos).symm

namespace Schema

variable {α : Nat → Nat → Type} {m q W B : Nat → Nat} (D : Schema m q B W)

theorem classifies_iff_small (trace : ∀ z k, α z k → Transcript (User (m z))) :
    D.Classifies trace ↔
      ∀ z k, 1 ≤ k → (D.field z k).AllSmall (D.use z k) k (trace z k) (B z) := by
  constructor
  · rintro ⟨g,ok⟩ z k positive
    exact ((D.field z k).groups_iff _ _ _ (D.pos z)).mp ⟨g z k,ok z k positive⟩
  intro each
  have one (z k : Nat) : ∃ g : α z k → Fin (B z), 1 ≤ k →
      ((D.field z k).data (trace z k) g (D.use z k)).LocalChecks k := by
    by_cases hk : 1 ≤ k
    · obtain ⟨g,ok⟩ := ((D.field z k).groups_iff _ _ _ (D.pos z)).mpr (each z k hk)
      exact ⟨g,fun _ ↦ ok⟩
    exact ⟨fun _ ↦ ⟨0,D.pos z⟩,fun h ↦ (hk h).elim⟩
  choose g ok using one
  exact ⟨g,ok⟩

variable {P : Nat → Suite} {bits h : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

def Small (skip : Exclusions P m q h) : Prop :=
  ∀ z k, 1 ≤ k →
    (D.field z k).AllSmall (D.use z k) k
      (fun t : Reachable hh K e S f A skip z k ↦ t.val) (B z)

theorem small_iff (skip : Exclusions P m q h) :
    D.Small hh K e S f A skip ↔ D.Possible hh K e S f A skip :=
  (D.classifies_iff_small _).symm

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]

theorem covered_iff_small :
    (∃ T, (D.schedule T).Covered hh K e S f A) ↔ D.Small hh K e S f A (fun _ _ ↦ ∅) :=
  (D.covered_iff hh K e S f A).trans (D.small_iff hh K e S f A _).symm

theorem rare_iff_small :
    (∃ T, (D.schedule T).Rare hh K e S f A) ↔
      ∃ skip : Exclusions P m q h,
        UniformSmall (fun z k ↦ draws (S z) (m z) (q z) (h z) (skip z k)) ∧
          D.Small hh K e S f A skip := by
  simp only [D.small_iff,D.rare_iff]

end Schema
end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature
