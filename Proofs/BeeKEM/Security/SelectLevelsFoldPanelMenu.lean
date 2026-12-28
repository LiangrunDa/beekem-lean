module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPanelPoint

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

namespace Census

open Phase.Learning Phase.Learning.BatchFit.Prune
open Lottery.Retry (mean)
open Tally (yes portion margin)
open Joint (Pair)
variable {I : Type}

namespace Panel

open Adaptive (Encoder)
open Adaptive.CommonBits (BitsAt Pattern)
open PartialCover (Directory)

variable {N w b d : Nat} {Y : I → Pair M} {a : Transcript (User M) → Prop}
    {C : Fin w → Encoder M Q N} {t : Transcript (User M)} {i : Slot Q}

def budget (M Q N w l d : Nat) :=
  (Q+1) * (w*l) + Encoder.fee M Q N d + 1

theorem budget_pos (M Q N w l d : Nat) : 1 ≤ budget M Q N w l d :=
  Nat.succ_pos _

theorem budget_poly {N w l d : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pn : PolyBound N) (pw : PolyBound w) (pl : PolyBound l) (pd : PolyBound d) :
    PolyBound fun z ↦ budget (m z) (q z) (N z) (w z) (l z) (d z) :=
  (((pq.add (PolyBound.const 1)).mul (pw.mul pl)).add
    (Encoder.fee_poly pm pq pn pd)).add (PolyBound.const 1)

variable (C : Fin w → Encoder M Q N) (F₀ : Fin l → BitsAt N)
    (fast : ∀ j, (C j).Within d)

def index (Q w l : Nat) : Slot Q × Fin w × Fin l ≃ Fin ((Q+1)*(w*l)) :=
  (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def menu (C : Fin w → Encoder M Q N) (F₀ : Fin l → BitsAt N) (fast : ∀ j, (C j).Within d) :
    Menu M Q (budget M Q N w l d) where
  size := (Q+1)*(w*l)
  bound := (Nat.le_add_right _ _).trans (Nat.le_succ _)
  entry x :=
    let v := (index Q w l).symm x
    (C v.2.1).policy v.1 (F₀ v.2.2)
  read x :=
    let v := (index Q w l).symm x
    (C v.2.1).reader v.1 (F₀ v.2.2)
  fee x t len views :=
    let v := (index Q w l).symm x
    ((C v.2.1).steps v.1 (F₀ v.2.2) (fast v.2.1) t len views).trans
      ((Nat.le_add_left _ _).trans (Nat.le_succ _))

def make (C : Fin w → Encoder M Q N) (F₀ : Fin l → BitsAt N) (fast : ∀ j, (C j).Within d) :
    Plan M Q (budget M Q N w l d) :=
  ⟨1,Recovery.Vary.one _ _,Recovery.Vary.code _ _,fun _ ↦ menu C F₀ fast,
    budget_pos ..,fun _ _ _ _ ↦ budget_pos ..⟩

theorem at_index (i : Slot Q) (j : Fin w) (f : Fin l) :
    (menu C F₀ fast).entry (index Q w l (i,j,f)) = (C j).policy i (F₀ f) := by
  simp only [menu,Equiv.symm_apply_apply]

end Panel

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
