module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPickCompare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Survives.Position (record)
open Cost (Tick ViewBound scanBound scan_poly)

variable {E : Condition m q} {u v : Many.Test m q}

namespace Supported

open Storage.Many (Follows follows)

namespace UniformTests

namespace Certificates

namespace Local

open Wide.Select.Meter (Classifier)

variable {M Q n c : Nat} {F H : EndFilter.Test (User M)} {part : Partition M Q n}
    {g : Score m} {δ : ℝ≥0∞}

namespace Choice

open Finset
variable {u l : Nat} {p : 0 < u} {tag : Partition M Q l}
    {B : Fin l → Menu M Q c}

open Recovery.Vary (Initial one one_le code yes)

def Small (g : Score m) (q : Nat → Nat) :=
  ∃ U, Growing U ∧ ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → k ≤ q z+2 →
    ∀ c ≤ z^(U z), ∀ ⦃n l : Nat⦄ ⦃part : Partition (m z) (q z) n⦄ ⦃tag : Partition (m z) (q z) l⦄
      (D : Classifier part) (C : Classifier tag) (i : Slot (q z))
      (F : EndFilter.Test (User (m z))) (B : Fin l → Menu (m z) (q z) c),
        n ≤ c → D.Within c → l ≤ c → C.Within c → Charged (q z) c F →
        ENNReal.ofReal |amount (g z k) (part i)
          (remainder F tag B (Varying.positive q z) k)| ≤ ε z

theorem small (ok : Uniform g q) (all : Groups.Tests g q) (add : ∀ z k, Additive (g z k)) :
    Small g q := by
  obtain ⟨U,grow,δ,sd,cmp⟩ := ok
  obtain ⟨V,rise,ε,se,low⟩ := Recovery.Vary.all_groups all add
  let R := fun z ↦ min (U z) (V z)
  refine ⟨R,Attention.growing_min grow rise,_,se.add sd,?_⟩
  intro z k pos cap c le n l part tag D C i F B ne rd he rc paid
  have hi := le.trans (Recovery.Vary.pow_mono (min_le_right ..) (rise.2.1 z))
  have lo := le.trans (Recovery.Vary.pow_mono (min_le_left ..) (grow.2.1 z))
  have start := low z k pos cap D i F (ne.trans hi) (fun j t a b ↦ (rd j t a b).trans hi)
    (fun t a b ↦ (paid t a b).trans (Nat.succ_le_succ hi))
  have endp := cmp z k pos cap D C i F (fun j ↦ Recovery.pad lo (B j)) (ne.trans lo)
    (fun j t a b ↦ (rd j t a b).trans lo) (he.trans lo) (fun j t a b ↦ (rc j t a b).trans lo)
    (fun t a b ↦ (paid t a b).trans (Nat.succ_le_succ lo))
  exact Recovery.Vary.estimate start endp.1

theorem always (tag : Partition M Q l) (B : Fin l → Menu M Q c) (p : 0 < u) (k : Nat) :
    remainder (yes M) tag B p k = fun t ↦ missed B p k t tag := by
  funext t
  apply propext
  refine ⟨fun h ↦ h.2,fun miss ↦ ⟨⟨?_,rfl⟩,miss⟩⟩
  obtain ⟨_,hit,_⟩ := miss
  exact hit.1

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
