module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPanelBatch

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

open Adaptive (Reader)

theorem unchanged {C₀ : Adaptive.Policy M Q} (reader : Reader C₀)
    (r : Transcript (User M)) (yes : Covers (C₀.atLog r) p k i t) :
    (inspected (Adaptive.Policy.separate reader) r).invert p k i t = ∅ := by
  let A := ByRequest.Static.fixed (C₀.atLog r)
  have labels : (inspected (Adaptive.Policy.separate reader) r).label t =
      (Adaptive.Policy.separate A.read).label t := by
    funext v
    change (Adaptive.Policy.separate reader).label r v = _
    rw [Adaptive.Policy.label_sep,Adaptive.Policy.label_sep]
    rfl
  rw [Encoder.invert,labels]
  exact Adaptive.Policy.unchanged A.read yes

def encode (U : Menu M Q c) (j : Fin U.size) : Encoder M Q (M+1+Q) :=
  Adaptive.Policy.separate (U.read j)

theorem quick (U : Menu M Q c) (j : Fin U.size) :
    (encode U j).Within (Adaptive.Policy.sepFee M Q c) :=
  Adaptive.Policy.separate_steps _ (U.fee j)

theorem Matches.cover {D : Plan M Q c} (ok : Matches Y a p k D)
    (run : ∀ j, Replay.RealLog Q p k (Y j false)) (x : Vertex I Q) (yes : wanted Y a p k x) :
    Adaptive.CommonBits.serves (demand Y p k (encode (pack D.menu D.width))) ∅ x := by
  obtain ⟨keep,clear,hit,seen⟩ := yes
  let t := Y x.1 false
  let r := x.2.1
  have offered : ∃ v, Covers (((D.menu (D.tag r t)).entry v).atLog (record r.val t)) p k x.2.2 t := by
    by_contra no
    exact clear ((ok x.1 keep).mp
      ⟨x.2.2,hit,r,seen,Native.present_of_hit (run x.1) hit,no⟩)
  obtain ⟨v,good⟩ := offered
  obtain ⟨j,eq⟩ := inside D.menu D.width (D.tag r t) v
  rw [← eq] at good
  have h : (demand Y p k (encode (pack D.menu D.width)) x j).1 = ∅ :=
    unchanged ((pack D.menu D.width).read j) (record r.val t) good
  exact ⟨j,h.subset,disjoint_empty_left _⟩

theorem Matches.batch {D : Plan M Q c} (ok : Matches Y a p k D)
    (run : ∀ j, Replay.RealLog Q p k (Y j false)) :
    Batch Y a p k (encode (pack D.menu D.width)) 1 := by
  have dir : Directory (wanted Y a p k)
      (Adaptive.CommonBits.serves (demand Y p k (encode (pack D.menu D.width)))) 1 :=
    ⟨fun _ ↦ ∅,fun x yes ↦ ⟨0,ok.cover run x yes⟩⟩
  obtain ⟨one,many⟩ := Adaptive.CommonBits.of_directory dir (Nat.succ_pos 0) le_rfl
  exact ⟨one,many _ (Nat.succ_pos _)⟩

end Panel

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
