module

public import Proofs.BeeKEM.PPT.Covered
public import Proofs.BeeKEM.Security.PhasePrivateWindowBookLast
public import Proofs.BeeKEM.Security.PhasePrivateWindowUpTo

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT

open MeasureTheory IdealSecret
open Live Live.Wide Live.Wide.Select Levels Levels.Family
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning.BatchFit.Prune.Filtered.Direct (cuts)
open Wide.Select.Meter (Actor)
open Oracle Oracle.RandomBits
open Residual (magnitude rawTotal flexTotal)

variable {P : Nat → Suite} {bits m q h r L w : Nat → Nat} {σ : Nat → Type}

section
variable (H : Book m q L w) (S : Setup P bits)
    (U : Nat → Tagged P bits m q σ r) (B : Nat → Phase.Private.Original P bits m σ r)

def auditFlex (b : Bool) :=
  flexDevices (D := H.flexBranch (Varying.positive q) S U b)
    (menu q U) (H.flexCode (Varying.positive q) S U b)

def auditRaw (b : Bool) :=
  rawDevices (D := H.rawBranch (Varying.positive q) S B b)
    (menu q B) (H.rawCode (Varying.positive q) S B b)
end

private theorem pick_flex (n : Nat → Nat) (D : Nat → Phase.Randomize.Derived P bits m q h L)
    (b : Bool) :
    Phase.Randomize.flex n (fun i _ ↦ D i b) false = Phase.Randomize.flex n D b := rfl

private theorem pick_raw (n : Nat → Nat) (D : Nat → Phase.Randomize.Original P bits m q h L)
    (b : Bool) :
    Phase.Randomize.raw n (fun i _ ↦ D i b) false = Phase.Randomize.raw n D b := rfl

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S : Setup P bits} {hh : ∀ z, 0 < h z}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    (pm : PolyBound m) (pq : PolyBound q)

include pm pq

section
variable (H : Book m q L w)

theorem audit_flex_small (U : Nat → Tagged P bits m q σ r) (b : Bool)
    (exec : FlexGaps S q (auditFlex H S U b)) :
    UniformSmall (magnitude (Phase.Randomize.flexTerm
      (Phase.Randomize.flex (count r) (H.flexTests (Varying.positive q) S U)) S.S b)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have stable : RandomBits.Tagged.Stable (Issued (auditFlex H S U b)) (clipped q) :=
    H.flex_directory (Varying.positive q) S U (fun _ ↦ 1) b
  obtain ⟨G, fit⟩ := flex_games (S := S) pq (auditFlex H S U b) (stable .same) exec.1 exec.2
  have eq : Phase.Randomize.flex (count r) (H.flexBranch (Varying.positive q) S U b) false =
      Phase.Randomize.flex (count r) (H.flexTests (Varying.positive q) S U) b := pick_flex _ _ _
  rw [eq] at fit
  exact Phase.Randomize.flex_small (D := H.flexTests (Varying.positive q) S U) (w := count r)
    S.consistent pm pq (Varying.poly_height pq) G b fit

theorem audit_raw_small (B : Nat → Phase.Private.Original P bits m σ r) (b : Bool)
    (exec : RawGaps S q (auditRaw H S B b)) :
    UniformSmall (magnitude (Phase.Randomize.rawTerm
      (Phase.Randomize.raw (count r) (H.rawTests (Varying.positive q) S B)) S.S b)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have stable : RandomBits.Original.Stable (Issued (auditRaw H S B b)) (clipped q) :=
    H.raw_directory (Varying.positive q) S B (fun _ ↦ 1) b
  obtain ⟨G, fit⟩ := raw_games (S := S) pq (auditRaw H S B b) (stable .same) exec.1 exec.2.1 exec.2.2
  have eq : Phase.Randomize.raw (count r) (H.rawBranch (Varying.positive q) S B b) false =
      Phase.Randomize.raw (count r) (H.rawTests (Varying.positive q) S B) b := pick_raw _ _ _
  rw [eq] at fit
  have shape : Phase.Randomize.Aligned (H.rawTests (Varying.positive q) S B) S.e := by
    intro j c z k l x
    exact Phase.ByKey.raw_shape (cuts q) (H.choices P bits (Varying.height q) j)
      (Varying.positive q) S.e S.fill S.pad (rawPlayer q (B (clipped q z k)) j) c z k l x
  exact Phase.Randomize.raw_small (w := count r)
    S.consistent pm pq (Varying.poly_height pq) G shape b fit

variable (pL : PolyBound L)
include pL

theorem audit_flex_up (T : Nat → Tagged P bits m q σ r)
    (exec : ∀ b, FlexGaps S q (auditFlex H S T b)) :
    UpTo (fun z k ↦ flexKI S (Varying.positive q) (T (clipped q z k)) z k)
      (magnitude (H.missed (Varying.positive q) S
        (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (fun a ↦ flexPlayer (T a)))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  let h := Varying.height q
  let hh := Varying.positive q
  have room : ∀ z, Nat.clog 2 (q z + 2) < h z := fun _ ↦ Nat.lt_succ_self _
  have pair := Book.flex_estimate (r := r) (N := fun _ ↦ 1) (B := L) (S := S.S)
    (a := fun j z k ↦ flexTotal hh S.K S.e S.S (flexPlayer (T (clipped q z k)) j) S.enc S.decode z k)
    (u := fun j z k ↦ Phase.ByKey.averageError (cuts q) (Phase.ByKey.lift (H.choices P bits h j))
      hh S.K S.e S.S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer (T (clipped q z k)) j) z k)
    (v := fun j z k ↦ Phase.ByKey.averageMiss (cuts q) (Phase.ByKey.lift (H.choices P bits h j))
      hh S.K S.e S.S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (flexPlayer (T (clipped q z k)) j) z k)
    (fun _ ↦ Nat.zero_lt_one) (H.flexTests hh S T)
    (fun j z k hk ↦ by
      have lim := Actor.tagged_limit (fix (T (clipped q z k)) j)
      have step := Phase.ByKey.flex_estimate (hh := hh) (e := S.e) (cuts q) S.fill S.pad S.consistent
        room S.independent (Phase.ByKey.lift (H.choices P bits h j)) S.parse S.uniformKey lim
        (H.reads P bits h j _) z k hk
      simp only [Phase.Auto.charge] at step ⊢
      rw [H.flex_term hh S T j false z k,H.flex_term hh S T j true z k]
      exact step)
  have est := UpTo.estimate pair pq (Varying.poly_height pq) pL
    (fun b ↦ audit_flex_small pm pq H T b (exec b))
  exact est.left fun z k _ ↦ le_of_eq
    (congrFun (congrFun (Phase.Private.flex_eq S hh (T (clipped q z k))) z) k)

theorem audit_raw_up (A : Nat → Phase.Private.Original P bits m σ r)
    (exec : ∀ b, RawGaps S q (auditRaw H S A b)) :
    UpTo (fun z k ↦ rawKI S (Varying.positive q) (A (clipped q z k)) q z k)
      (magnitude (H.missed (Varying.positive q) S
        (fun _ ↦ Data.unchanged) r (fun a j z _ ↦ rawPlayer q (A a) j z))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  let h := Varying.height q
  let hh := Varying.positive q
  have room : ∀ z, Nat.clog 2 (q z + 2) < h z := fun _ ↦ Nat.lt_succ_self _
  have pair := Book.raw_estimate (r := r) (N := fun _ ↦ 1) (B := L) (S := S.S)
    (a := fun j z k ↦ rawTotal m q h hh S.K S.e S.S (rawPlayer q (A (clipped q z k)) j) z k)
    (u := fun j z k ↦ Phase.ByKey.averageError (cuts q) (Phase.ByKey.lift (H.choices P bits h j))
      hh S.K S.e S.S (fun _ ↦ Data.unchanged) (fun a _ ↦ rawPlayer q (A (clipped q z k)) j a) z k)
    (v := fun j z k ↦ Phase.ByKey.averageMiss (cuts q) (Phase.ByKey.lift (H.choices P bits h j))
      hh S.K S.e S.S (fun _ ↦ Data.unchanged) (fun a _ ↦ rawPlayer q (A (clipped q z k)) j a) z k)
    (fun _ ↦ Nat.zero_lt_one) (H.rawTests hh S A)
    (fun j z k hk ↦ by
      have lim := Actor.originals_limit q (fix (A (clipped q z k)) j)
      have step := Phase.ByKey.raw_estimate (hh := hh) (e := S.e) (cuts q) S.fill S.pad S.consistent
        room S.independent (H.choices P bits h j) lim
        (H.reads P bits h j _) z k hk
      simp only [Phase.Auto.charge] at step ⊢
      rw [H.raw_term hh S A j false z k,H.raw_term hh S A j true z k]
      exact step)
  have est := UpTo.estimate pair pq (Varying.poly_height pq) pL
    (fun b ↦ audit_raw_small pm pq H A b (exec b))
  exact est.left fun z k _ ↦ le_of_eq
    (congrFun (congrFun (Phase.Private.raw_eq S hh (A (clipped q z k)) q) z) k)

end

variable (ph : PolyBound h) (room : ∀ z, Nat.clog 2 (q z + 2) ≤ h z)
    (small : Negligible S.honestError) (H : Book m q L w) (pL : PolyBound L)

include ph room small pL

theorem ideal_flex
    (exec : ∀ b, FlexGaps S q (auditFlex H S (Last.tagOnly T) b))
    (test : H.FlexMostly (Varying.positive q) S r T) :
    FlexSecure hh S T := by
  apply flex_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) pm pq ph small
  rw [← Last.flex_ki]
  apply (audit_flex_up pm pq H pL (Last.tagOnly T) exec).small
  rw [H.fold_last (Varying.positive q) S _ r (fun a ↦ flexPlayer (Last.tagOnly T a)) (flexPlayer T)
    (fun a j ↦ Actor.tagged_limit (fix (Last.tagOnly T a) j))
    (fun a j z ↦ funext fun t ↦ Last.fixed_flex a T j z t)]
  exact test

theorem ideal_raw
    (exec : ∀ b, RawGaps S q (auditRaw H S (Last.plainOnly q A) b))
    (test : H.RawMostly (Varying.positive q) S r A) :
    RawSecure hh S A q := by
  apply raw_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) pm pq ph small
  rw [← Last.raw_ki]
  apply (audit_raw_up pm pq H pL (Last.plainOnly q A) exec).small
  rw [H.fold_last (Varying.positive q) S _ r
    (fun a j z _ ↦ rawPlayer q (Last.plainOnly q A a) j z) (fun j z _ ↦ rawPlayer q A j z)
    (fun a j z _ ↦ Actor.originals_limit q (fix (Last.plainOnly q A a) j) z)
    (fun a j z ↦ funext fun _ ↦ Last.fixed_raw a A q j z)]
  exact test

end Proofs.BeeKEM.Security.PPT
