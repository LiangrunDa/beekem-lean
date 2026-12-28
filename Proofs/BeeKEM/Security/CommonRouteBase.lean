module

public import Proofs.BeeKEM.Security.CommonRouteSplit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

abbrev Branch (P : Suite) (m q h : Nat) (X : Type) := Draw P m q h → X

abbrev RawPick (P : Suite) (m q h : Nat) (X : Type) :=
  Slot q → (Index m q h → P.PK) → Draw P m q h → X

abbrev FlexPick (P : Suite) (m q h : Nat) (X : Type) :=
  Slot q → (Index m q h → P.PK) → Draw P m q h → P.PK → X

variable (R : Branch P m q h X) (F : X → Component m q)

def Stable : Prop :=
  ∀ i x, R x = i ↔ R (recoinAll (F i).mask.allow x) = i

def RawMatch (K : Keys P) (pick : RawPick P m q h X) : Prop :=
  ∀ i j, (F i).mask.row j = true → ∀ {n} (w : Sample P n m q h),
    pick j w.2 w.1.1.2.1.1 = i ↔ R (world (F i).mask K j w) = i

def FlexMatch (K : Keys P) (pick : FlexPick P m q h X) : Prop :=
  ∀ i j, (F i).mask.row j = true → ∀ {n} (w : Sample P n m q h),
    pick j w.2 w.1.1.2.1.1 w.1.1.1.1.1 = i ↔ R (world (F i).mask K j w) = i

variable (hh : 0 < h) (g : MapKey P n) (fill : P.SK) (k : Nat)
    (A : Derived.Tagged P n m q) (pad : Bits n)

def run (s : Nat) (b : Bool) (w : Plain.Reserve P n m q h) : Bool :=
  full (F (R w.1.1.1)) hh g fill k A pad s b w

def live (j : Slot q) (w : Plain.Reserve P n m q h) : Prop :=
  (F (R w.1.1.1)).mask.row j = true

def wrap (s : Nat) (b : Bool) : Set (Plain.Reserve P n m q h) :=
  {w | run R F hh g fill k A pad s b w = true}

def kept (j : Slot q) (s : Nat) (b : Bool) : Set (Plain.Reserve P n m q h) :=
  {w | live R F j w ∧ w ∈ wrap R F hh g fill k A pad s b}

theorem off (j : Slot q) (b : Bool) (w : Plain.Reserve P n m q h)
    (no : ¬ live R F j w) :
    run R F hh g fill k A pad j.val b w = run R F hh g fill k A pad (j.val+1) b w :=
  idle_run _ hh g fill k A pad j (Bool.eq_false_iff.mpr no) b w _ (by omega)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)

noncomputable def rate (s : Nat) (b : Bool) : ℝ :=
  (Plain.reserve S n m q h).real (wrap R F hh g fill k A pad s b)

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem discount (j : Slot q) (b : Bool) :
    rate R F hh g fill k A pad S j.val b - rate R F hh g fill k A pad S (j.val+1) b =
      (Plain.reserve S n m q h).real (kept R F hh g fill k A pad j j.val b) -
      (Plain.reserve S n m q h).real (kept R F hh g fill k A pad j (j.val+1) b) := by
  let E := fun s ↦ wrap R F hh g fill k A pad s b
  let T := fun s ↦ kept R F hh g fill k A pad j s b
  have sub (s) : T s ⊆ E s := fun _ h ↦ h.2
  have eq : E j.val \ T j.val = E (j.val+1) \ T (j.val+1) := by
    ext w
    simp only [E, T, wrap, kept, Set.mem_sdiff, Set.mem_ofPred_eq]
    by_cases h : live R F j w
    · simp [h]
    · rw [off R F hh g fill k A pad j b w h]
  have same := congrArg (Plain.reserve S n m q h).real eq
  rw [measureReal_sdiff (sub _) (Set.to_countable (T _)).measurableSet,
      measureReal_sdiff (sub _) (Set.to_countable (T _)).measurableSet] at same
  unfold T E at same
  unfold rate
  linarith only [same]

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route
