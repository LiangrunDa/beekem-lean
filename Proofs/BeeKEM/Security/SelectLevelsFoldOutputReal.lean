module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFixedPolicyResult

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

namespace Output

open Attention (Law)
open Cutoff (vote)
open Many.Trees.Signed.Leaf.Pack.Column (flex_weight raw_weight)
open Pinned (selectFlex selectRaw)

def Sub (u v : Many.Test m q) :=
  ∃ N, ∀ ⦃z k⦄, N ≤ z → 1 ≤ k → k ≤ q z+2 →
    ∀ ⦃i : Slot (q z)⦄ ⦃t : Transcript (User (m z))⦄,
      Replay.RealLog (q z) (Varying.positive q z) k t → Screen.Accept k i.val t →
      u z k i t → v z k i t

def never (m q : Nat → Nat) : Many.Test m q := fun _ _ _ _ ↦ False

section
variable {hh : ∀ z, 0 < h z} {S : Setup P bits}

theorem flex_real (C : FlexCase P bits m q) {w : Schedule q}
    (yes : Many.Isolated.FlexYes hh S w u C.player)
    (sub : ∀ ⦃z k⦄, 1 ≤ k → k ≤ q z+2 →
      ∀ ⦃i : Slot (q z)⦄ ⦃t : Transcript (User (m z))⦄,
        Replay.RealLog (q z) (Varying.positive q z) k t → Screen.Accept k i.val t →
        u z k i t → v z k i t) :
    Many.Isolated.FlexYes hh S w v C.player := by
  intro z j bit ω t ht
  obtain ⟨i,hit,ok⟩ := yes z j bit ω ht
  refine ⟨i,hit,sub (w.pos z) (w.cap z) ?_ hit ok⟩
  exact Replay.Script.endpoint (Varying.positive q z) (Family.space q z)
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    (Derived.transform (S.enc z) (S.decode z)) (fun x ↦ flexPlayer C.player j.val z (Derived.tags x))
    (fun x ↦ Actor.tagged_limit (fix C.player j.val) z (Derived.tags x)) _ _ _

theorem raw_real (C : RawCase P bits m q) {w : Schedule q}
    (yes : Many.Isolated.RawYes hh S w u C.player)
    (sub : ∀ ⦃z k⦄, 1 ≤ k → k ≤ q z+2 →
      ∀ ⦃i : Slot (q z)⦄ ⦃t : Transcript (User (m z))⦄,
        Replay.RealLog (q z) (Varying.positive q z) k t → Screen.Accept k i.val t →
        u z k i t → v z k i t) :
    Many.Isolated.RawYes hh S w v C.player := by
  intro z j bit ω t ht
  obtain ⟨i,hit,ok⟩ := yes z j bit ω ht
  refine ⟨i,hit,sub (w.pos z) (w.cap z) ?_ hit ok⟩
  exact Replay.Script.endpoint (Varying.positive q z) (Family.space q z)
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    Data.unchanged (fun _ ↦ rawPlayer q C.player j.val z)
    (fun _ ↦ Actor.originals_limit q (fix C.player j.val) z) _ _ _

end

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include pq in
theorem Sub.flex (sub : Sub u v) (test : FlexTarget hh S v) : FlexTarget hh S u := by
  obtain ⟨N,more⟩ := sub
  intro C w yes a
  let p : Nat → Bool := fun z ↦ decide (N ≤ z)
  let B := selectFlex pq w (switch m q p) C
  have kept : Many.Isolated.FlexYes hh S w (active u (N ≤ ·)) B.player :=
    flex_select (C := C) pq w yes (switch m q p) (fun _ _ on ↦ of_decide_eq_true on)
  have ok : Many.Isolated.FlexYes hh S w v B.player :=
    flex_real B kept fun _ _ pos cap _ _ run hit x ↦ more x.2 pos cap run hit x.1
  obtain ⟨l,late⟩ := test B w ok a
  refine ⟨max l N,fun z hz ↦ ?_⟩
  obtain ⟨hl,hN⟩ := max_le_iff.mp hz
  have eq : flexGap hh S B w z = flexGap hh S C w z := by
    rw [flex_eq (C := B) ok,flex_eq (C := C) yes]
    exact flex_on pq C w (show p z = true from decide_eq_true hN)
  change (z : ℝ≥0∞)^a * flexGap hh S C w z ≤ 1
  rw [← eq]
  exact late z hl

theorem flex_never : FlexTarget hh S (never m q) := by
  intro C w yes
  have stop : Many.Isolated.FlexYes hh S w (early m q 0) C.player := by
    intro z j bit ω t ht
    obtain ⟨_,_,bad⟩ := yes z j bit ω ht
    exact False.elim bad
  intro a
  refine ⟨0,fun z _ ↦ ?_⟩
  change (z : ℝ≥0∞)^a * flexGap hh S C w z ≤ 1
  rw [flex_eq (C := C) yes,flex_stop (C := C) stop (Nat.zero_le z),mul_zero]
  exact zero_le

include pq in
theorem Sub.raw (sub : Sub u v) (test : RawTarget hh S v) : RawTarget hh S u := by
  obtain ⟨N,more⟩ := sub
  intro C w yes a
  let p : Nat → Bool := fun z ↦ decide (N ≤ z)
  let B := selectRaw pq w (switch m q p) C
  have kept : Many.Isolated.RawYes hh S w (active u (N ≤ ·)) B.player :=
    raw_select (C := C) pq w yes (switch m q p) (fun _ _ on ↦ of_decide_eq_true on)
  have ok : Many.Isolated.RawYes hh S w v B.player :=
    raw_real B kept fun _ _ pos cap _ _ run hit x ↦ more x.2 pos cap run hit x.1
  obtain ⟨l,late⟩ := test B w ok a
  refine ⟨max l N,fun z hz ↦ ?_⟩
  obtain ⟨hl,hN⟩ := max_le_iff.mp hz
  have eq : rawGap hh S B w z = rawGap hh S C w z := by
    rw [raw_eq (C := B) ok,raw_eq (C := C) yes]
    exact raw_on pq C w (show p z = true from decide_eq_true hN)
  change (z : ℝ≥0∞)^a * rawGap hh S C w z ≤ 1
  rw [← eq]
  exact late z hl

theorem raw_never : RawTarget hh S (never m q) := by
  intro C w yes
  have stop : Many.Isolated.RawYes hh S w (early m q 0) C.player := by
    intro z j bit ω t ht
    obtain ⟨_,_,bad⟩ := yes z j bit ω ht
    exact False.elim bad
  intro a
  refine ⟨0,fun z _ ↦ ?_⟩
  change (z : ℝ≥0∞)^a * rawGap hh S C w z ≤ 1
  rw [raw_eq (C := C) yes,raw_stop (C := C) stop (Nat.zero_le z),mul_zero]
  exact zero_le

end Output

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
