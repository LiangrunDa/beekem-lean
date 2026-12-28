module

public import Proofs.BeeKEM.Security.SelectLevelsSharePair

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Share

open Attention Concentration
open History (Tables Label region)

variable {d : Target.Selectors m q} {W : Law m} {p r : PublicEvent m}
    {C : References m q} {a b z k : Nat} {R U : Nat → Nat}
    {t : Transcript (User (m z))} {i : Tables m q z}

noncomputable def agreement (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m)
    (z k : Nat) :=
  let j := clipped q z k
  (W z j).together (p z j) (owner W d z j)

theorem diffuse_iff (sub : ∀ z k t, p z k t → Attention.eligible d z k t) :
    Diffuse W d p ↔ UniformSmall (agreement W d p) := by
  rw [diffuse_iff_slice sub]
  constructor
  · intro all
    obtain ⟨c,ok⟩ := maximum W d p
    exact ((all c).add (all c)).mono fun z k _ ↦
      (W z (clipped q z k)).twice _ _ (ok z _)
  intro few c
  exact small_of_square few fun z k _ ↦
    (W z (clipped q z k)).square_le _ _ (c z _)

def Paired (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∀ r : PublicEvent m, (∀ z k t, r z k t → region d p z k t) →
    UniformSmall (agreement W d r) → UniformSmall (mass q W r)

theorem focus_iff : Focus W d p ↔ Paired W d p := by
  constructor
  · intro ok r sub small
    have pass : Diffuse W d r := (diffuse_iff fun z k t h ↦ (sub z k t h).2).mpr small
    exact (ok r pass).mono (mass_mono fun z k _ _ t h ↦ ⟨(sub z k t h).1,h⟩)
  intro all r ok
  let s : PublicEvent m := fun z k t ↦ p z k t ∧ r z k t
  have pass : Diffuse W d s := ok.sub fun _ _ _ h ↦ h.2
  exact all s (fun z k t h ↦ ⟨h.1,pass.1 z k t h⟩) ((diffuse_iff pass.1).mp pass)

theorem paired_iff : Detectable W d ↔
    ∀ r : PublicEvent m, (∀ z k t, r z k t → Attention.eligible d z k t) →
      UniformSmall (agreement W d r) → UniformSmall (mass q W r) :=
  ⟨fun yes r sub few ↦ yes r sub ((diffuse_iff sub).mpr few).2,
    fun all r sub none ↦ all r sub ((diffuse_iff sub).mp ⟨sub,none⟩)⟩

theorem pair_negligible (W : Law m) (d : Target.Selectors m q) (rise : Growing R) :
    UniformSmall (agreement W d (tail W d R)) :=
  let ok := diffuse_tail W d rise
  (diffuse_iff ok.1).mp ok

end Share

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
