module

public import Proofs.BeeKEM.Security.CommonPackSyntaxFit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax

open MeasureTheory IdealSecret SingleChallenge Batch.Path

variable {m q B W : Nat → Nat}

abbrev Forms (m : Nat → Nat) := ∀ z : Nat, Nat → Form (User (m z))

namespace Forms

variable (S : Forms m) (D : Feature.Schema m q B W)

def Checked : Prop :=
  ∀ z k, 1 ≤ k → ((S z k).build (D.field z k) (D.use z k) k (B z)).isSome = true

def tables : Feature.Tables m q B W := fun z k ↦
  ((S z k).build (D.field z k) (D.use z k) k (B z)).getD
    (Feature.tabulate _ ⟨fun _ _ ↦ false,fun _ _ _ ↦ false⟩)

theorem qualifies (ok : S.Checked D) {z k : Nat} (hk : 1 ≤ k)
    {t : Transcript (User (m z))} (hit : t ∈ (S z k).scored k) :
    (D.schedule (S.tables D)).Qualifies z k t := by
  obtain ⟨T,eq⟩ := Option.isSome_iff_exists.mp (ok z k hk)
  have val : S.tables D z k = T := by rw [tables,eq]; rfl
  change (D.field z k).Accepts (D.use z k) k (S.tables D z k) t
  rw [val]
  exact (S z k).build_ok _ _ _ _ (D.pos z) eq hit

theorem checked_iff :
    S.Checked D ↔ ∃ T, ∀ z k, 1 ≤ k → ∀ t ∈ (S z k).scored k, (D.schedule T).Qualifies z k t := by
  constructor
  · exact fun ok ↦ ⟨S.tables D,fun _ _ hk _ hit ↦ S.qualifies D ok hk hit⟩
  rintro ⟨T,ok⟩ z k hk
  exact ((S z k).build_iff _ _ _ _ (D.pos z)).mpr ⟨T z k,ok z k hk⟩

variable {P : Nat → Suite} {bits : Nat → Nat} (A : Derived.Actors P bits m q)

def Allows : Prop := ∀ z k, 1 ≤ k → ∀ tag, (S z k).Allows (A z tag)

theorem bounded (actor : S.Allows A) (small : ∀ z, (S z 1).limit ≤ q z + 1) :
    ∀ z tag, Game.QueryBound (A z tag) (q z+1) :=
  fun z tag ↦ (actor z 1 le_rfl tag).bound.mono (small z)

variable {h : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (sources : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))

theorem covered (ok : S.Checked D) (actor : S.Allows A) :
    (D.schedule (S.tables D)).Covered hh K e sources f A := by
  intro z k hk
  refine Filter.Eventually.of_forall fun x y ↦ ?_
  intro sim t win
  exact S.qualifies D ok hk ((actor z k hk (Derived.tags x)).scored
    k sim (f z) x y (fun _ ↦ false) win)

end Forms
end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Syntax
