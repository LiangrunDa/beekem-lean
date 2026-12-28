module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSignedCut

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

namespace Counters

open RunBook.Restriction.Personal (Addr request policy preserved fit_iff)
open PairCount (traceAt)
open Twin.Rank (score sample_iff)
open Branching (fits)
variable {U : I → Transcript (User M)} {e : Nat} {allHits : Bool}
    {B₁ : Fin l → Addr M Q → Bool} {D₁ : Finset (Addr M Q → Bool)}

namespace Difference

open RunBook.Restriction
open RunBook.Restriction.Personal (some_cut)

abbrev Book (M Q l : Nat) := Frequencies.Learned.Plans M Q l
open Branching

variable [Fintype I] {D₀ : Book M Q l} {y : Transcript (User M)}

def price (M Q l : Nat) := (Q+1)*l + Personal.bill M Q + 1

theorem price_poly (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L) :
    PolyBound (fun z ↦ price (m z) (q z) (L z)) :=
  ((((pq.add (PolyBound.const 1)).mul pl).add (Personal.bill_poly pm pq)).add (PolyBound.const 1))

noncomputable def compile (D : Book M Q l) : Menu M Q (price M Q l) where
  size := (Q+1)*l
  bound := (Nat.le_add_right _ _).trans (Nat.le_succ _)
  entry a :=
    let v : Slot Q × Fin l := finProdFinEquiv.symm a
    policy v.1 (D v.2)
  read a :=
    let v : Slot Q × Fin l := finProdFinEquiv.symm a
    Personal.read v.1 (D v.2)
  fee a :=
    let v : Slot Q × Fin l := finProdFinEquiv.symm a
    fun _ len views ↦ (Personal.bound v.1 (D v.2) _ len views).trans
      ((Nat.le_add_left _ _).trans (Nat.le_succ _))

noncomputable def plan (D : Book M Q l) : Choice.Plan M Q (price M Q l) :=
  ⟨1,Recovery.Vary.one M Q,Recovery.Vary.code M Q,fun _ ↦ compile D,
    Nat.succ_pos _,fun _ _ _ _ ↦ Nat.succ_pos _⟩

def paid (p : 0 < u) (k : Nat) (D : Book M Q l) (i : Slot Q) (t : Transcript (User M)) :=
  ∃ j, ∀ a bit, request p k i t a bit → D j a = bit

def omitted (p : 0 < u) (k : Nat) (D : Book M Q l) (t : Transcript (User M)) :=
  ∃ i : Slot Q, Screen.Accept k i.val t ∧ ¬paid p k D i t

theorem compile_iff (run : Replay.RealLog Q p k t) (hit : Screen.Accept k i.val t)
    (same : Follows t y) :
    (∃ a, Covers (((compile D₀).entry a).atLog y) p k i t) ↔ paid p k D₀ i t := by
  constructor
  · rintro ⟨a,ok⟩
    let v : Slot Q × Fin l := finProdFinEquiv.symm a
    exact ⟨v.2,(some_cut run hit same).mp ⟨v.1,ok⟩⟩
  rintro ⟨b,ok⟩
  obtain ⟨j,h⟩ := (some_cut run hit same).mpr ok
  refine ⟨finProdFinEquiv (j,b),?_⟩
  simpa only [compile,Equiv.symm_apply_apply] using h

theorem rest_iff (run : Replay.RealLog Q p k t) :
    (plan D₀).rest p k t ↔ omitted p k D₀ t := by
  constructor
  · rintro ⟨i,hit,r,_,_,no⟩
    exact ⟨i,hit,fun ok ↦ no ((compile_iff run hit
      (Survives.Position.follows r.val t)).mpr ok)⟩
  rintro ⟨i,hit,none⟩
  obtain ⟨r,mark⟩ := Typical.Balance.Coverage.at_request run hit.2
  exact ⟨i,hit,r,mark,Native.present_of_hit run hit,
    fun ok ↦ none ((compile_iff run hit (Survives.Position.follows r.val t)).mp ok)⟩

end Difference

end Counters

end Panel

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
