module

public import Proofs.BeeKEM.Security.LiveWaveFamily
public import Proofs.BeeKEM.Security.WideLinearFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wave

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open _root_.Proofs.BeeKEM.Security.Wave (Random PublicSide Observers OutputSecure batch publicSide)
open scoped ENNReal

abbrev slots (m p : Nat → Nat) := Wide.sizes m (budget m p) (height m)
abbrev data (P : Nat → Suite) (bits m p : Nat → Nat) :=
  Wide.Randomness P bits m (budget m p) (height m)
abbrev tape (P : Nat → Suite) (bits m p : Nat → Nat) :=
  Random P (data P bits m p) bits (height m) (slots m p)
abbrev side (P : Nat → Suite) (bits m p : Nat → Nat) :=
  PublicSide P (data P bits m p) (height m) (slots m p)

variable {P : Nat → Suite} {bits m p : Nat → Nat}

abbrev rows (p : Nat → Nat) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (fill : ∀ z, (P z).SK) (tail : Tails P bits m) :=
  Wide.rowPlans m (budget m p) (height m) (heightPos m) e fill (actors tail)

abbrev roots (p : Nat → Nat) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (fill : ∀ z, (P z).SK) (tail : Tails P bits m) :=
  Wide.rootPlans m (budget m p) (height m) (heightPos m) e fill (actors tail)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

noncomputable abbrev inputs (bits m p : Nat → Nat) (S : ∀ z, Sources (P z) Unit) :=
  Wide.inputs m (budget m p) (height m) S bits

def Secure (p : Nat → Nat) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit) (tail : Tails P bits m) : Prop :=
  UniformSmall (Wide.advantage m (budget m p) (height m) (heightPos m) K e S (actors tail)) ∧
    Wide.Reliable m (budget m p) (height m) (heightPos m) K e S (actors tail)

structure Games (p : Nat → Nat) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit) (fill : ∀ z, (P z).SK) (len : ∀ z, (P z).SK → Nat)
    (tail : Tails P bits m)
    (fastH : Batch.NikePrograms P (tape P bits m p) → Prop)
    (fastE : Batch.SePrograms P (tape P bits m p) → Prop)
    (fastO : Observers P bits (side P bits m p) → Prop) : Prop where
  lengths : ∀ z x y, len z x = len z y
  nike : Averaging.Secure (batch (inputs bits m p S) bits (height m) (slots m p) len).nikeGame
      (fun a ↦ fastH a ∧ Batch.HKR.Admissible a)
  enc : Averaging.Secure (batch (inputs bits m p S) bits (height m) (slots m p) len).encryptionGame
      (fun a ↦ fastE a ∧ Batch.CPA.Admissible len a)
  output : OutputSecure (fun z ↦ (S z).root) e
      (fun z ↦ publicSide (inputs bits m p S z) (height m z) (slots m p z) (budget m p z + 1)) fastO
  allowedH : fastH (Linear.left (rows p e fill tail))
  allowedE : fastE (Linear.right (rows p e fill tail))
  allowedO : fastO (Linear.terminal (roots p e fill tail))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {ε : Nat → ℝ≥0∞}
    {fill : ∀ z, (P z).SK} {len : ∀ z, (P z).SK → Nat}
    {tail : Tails P bits m}
    {fastH : Batch.NikePrograms P (tape P bits m p) → Prop}
    {fastE : Batch.SePrograms P (tape P bits m p) → Prop}
    {fastO : Observers P bits (side P bits m p) → Prop}

theorem of_tests (v : Dual.Consistent K S) (pm : PolyBound m) (pp : PolyBound p)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (ok : ∀ z, Policy (tail z))
    (rest : ∀ z h, (tail z h).Within (p z))
    (tests : Linear.Small (rows p e fill tail) (roots p e fill tail) (inputs bits m p S)) :
    Secure p K e S tail :=
  Wide.linear_of_tests v pm (budget_poly pm pp) (height_poly pm) fixed small
    (queries rest) (scope p K e S ok) tests

theorem of_scope (v : Dual.Consistent K S) (pm : PolyBound m) (pp : PolyBound p)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (heightOk : Wide.Scope m (budget m p) (height m) (heightPos m) K e S (actors tail))
    (rest : ∀ z h, (tail z h).Within (p z))
    (games : Games p e S fill len tail fastH fastE fastO) :
    Secure p K e S tail :=
  Wide.linear_main v pm (budget_poly pm pp) (height_poly pm) fixed small
    (queries rest) heightOk games.lengths games.nike games.enc games.output
    games.allowedH games.allowedE games.allowedO

theorem main (v : Dual.Consistent K S) (pm : PolyBound m) (pp : PolyBound p)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (ok : ∀ z, Policy (tail z))
    (rest : ∀ z h, (tail z h).Within (p z))
    (games : Games p e S fill len tail fastH fastE fastO) :
    Secure p K e S tail :=
  of_scope v pm pp fixed small (scope p K e S ok) rest games

theorem Round.main {guess : Round.Judges P bits m}
    {fastH : Batch.NikePrograms P (tape P bits m (Round.cost m)) → Prop}
    {fastE : Batch.SePrograms P (tape P bits m (Round.cost m)) → Prop}
    {fastO : Observers P bits (side P bits m (Round.cost m)) → Prop}
    (v : Dual.Consistent K S) (pm : PolyBound m) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (games : Games (Round.cost m) e S fill len (Round.tails guess) fastH fastE fastO) :
    Secure (Round.cost m) K e S (Round.tails guess) :=
  Live.Wave.main v pm (Round.cost_poly pm) fixed small (Round.tails_ok guess) (Round.tails_bound guess) games

end Proofs.BeeKEM.Security.Live.Wave
