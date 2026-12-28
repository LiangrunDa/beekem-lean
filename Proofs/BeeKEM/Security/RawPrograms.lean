module

public import Proofs.BeeKEM.Security.RawEfficient

@[expose] public section

namespace Proofs.BeeKEM.Security.Raw.Machine

open MeasureTheory IdealSecret Batch.Path
open _root_.Proofs.BeeKEM.Security.Batch
open scoped ENNReal

abbrev KeyFamily (P : Nat → Suite) (W : Nat → Type) (n h N : Nat → Nat) :=
  ∀ z, Nat → KeyCode (P z) (W z) (n z) (h z) (N z)

abbrev EncFamily (P : Nat → Suite) (W : Nat → Type) (n h N : Nat → Nat) :=
  ∀ z, Nat → EncCode (P z) (W z) (n z) (h z) (N z)

abbrev OutFamily (P : Nat → Suite) (W : Nat → Type) (n h N : Nat → Nat) :=
  ∀ z, Nat → OutCode (P z) (W z) (n z) (h z) (N z)

variable {P : Nat → Suite} {W : Nat → Type} {n h N Q p unit : Nat → Nat}
    {D : Plans P W n h N Q} (V : Devices D)

def keyCode : KeyFamily P W n h N := fun z k ↦ hk (decode (V z k))

def encCode : EncFamily P W n h N := fun z k ↦ se (decode (V z k))

def outCode : OutFamily P W n h N := fun z k ↦ out (decode (V z k))

def EqualLength (len : ∀ z, (P z).SK → Nat) (A : EncFamily P W n h N) : Prop :=
  ∀ z k, 1 ≤ k → ∀ a s y r, (A z k a s y).value = some r → len z r.left = len z r.right

theorem equal_length {len : ∀ z, (P z).SK → Nat} (fixed : ∀ z x y, len z x = len z y) :
    EqualLength len (encCode V) :=
  fun z k _ ↦ legal (decode (V z k)) (len z) (fixed z)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (W z)] [∀ z, MeasurableSpace (P z).DK]
    [∀ z, MeasurableSpace (P z).Coins] (S : ∀ z, Path.Sources (P z) (W z))

structure SecurePrograms (h N Q unit : Nat → Nat)
    (len : ∀ z, (P z).SK → Nat) (e : ∀ z, (P z).SK ↪ Bits (n z))
    (permitH : KeyFamily P W n h N → Prop) (permitE : EncFamily P W n h N → Prop)
    (permitO : OutFamily P W n h N → Prop) : Prop where
  keys : ∀ A, permitH A →
    (∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → KeyTime (A z k) (unit z+1) (b z)) →
    UniformSmall (fun z k ↦ ENNReal.ofReal |diff (keyGame (S z) (Q z * Q z) (A z k))|)
  cipher : ∀ A, permitE A → EqualLength len A →
    (∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → EncTime (A z k) (unit z+1) (b z)) →
    UniformSmall (fun z k ↦ ENNReal.ofReal |diff (encGame (S z) (Q z * Q z) (A z k))|)
  final : ∀ A, permitO A →
    (∃ b, PolyBound b ∧ ∀ z k, 1 ≤ k → OutTime (A z k) (unit z+1) (b z)) →
    UniformSmall (fun z k ↦ ENNReal.ofReal |diff (outGame (S z) (Q z * Q z) (e z) (A z k))|)

variable [∀ z, Countable (W z)] [∀ z, MeasurableSingletonClass (W z)]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).DK]
    [∀ z, MeasurableSingletonClass (P z).Coins]
    [∀ z, Countable (P z).SK] [∀ z, MeasurableSingletonClass (P z).SK]
    {e : ∀ z, (P z).SK ↪ Bits (n z)} {len : ∀ z, (P z).SK → Nat}
    {permitH : KeyFamily P W n h N → Prop} {permitE : EncFamily P W n h N → Prop}
    {permitO : OutFamily P W n h N → Prop}

theorem of_programs (ph : PolyBound h) (pn : PolyBound N) (pp : PolyBound p) (pu : PolyBound unit)
    (budget : Bounded V p) (fixed : ∀ z x y, len z x = len z y)
    (root : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (align : ∀ z k, 1 ≤ k → ∀ i j b, (D z k i j b).Aligned)
    (same : ∀ z k, 1 ≤ k → ∀ i j b, (D z k i j b).encode = e z)
    (sec : SecurePrograms S h N Q unit len e permitH permitE permitO)
    (a : permitH (keyCode V)) (b : permitE (encCode V)) (c : permitO (outCode V)) :
    Small D S := by
  obtain ⟨kt, ct, ot⟩ := timed ph pn pp pu budget
  refine ⟨root, align, (sec.final _ c ot).mono ?_, (sec.keys _ a kt).mono ?_,
    (sec.cipher _ b (equal_length V fixed) ct).mono ?_⟩
  · intro z k pos
    have unif : ∀ l d, (twin (D z k) l d).encode = e z :=
      fun _ _ ↦ same z k pos _ _ _
    rw [outCode, out_law _ _ unif]
  · intro z k _
    rw [keyCode, hk_law]
  · intro z k _
    rw [encCode, se_law]

end Proofs.BeeKEM.Security.Raw.Machine
