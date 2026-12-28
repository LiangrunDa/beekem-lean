module

public import Proofs.BeeKEM.Security.CommonRouteConcrete
public import Proofs.BeeKEM.Security.CommonMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

open AllowedTargets

variable (C : X → Menu m q L) (use : X → Access m) (k : Nat)

def menus (i : X) := (C i).design k (use i)

theorem stable_initial (sel : Initial P m → X) :
    Uniform (h := h) (initial sel) (menus C use k) :=
  fun _ ↦ initial_stable _ _

theorem stable_header (sel : Tags P q → Initial P m → X) :
    Uniform (h := h) (header sel) (menus C use k) :=
  fun _ ↦ header_stable _ _

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable {R : Branch P m q h X} {S : Sources P Unit} {A : Derived.Tagged P n m q}

theorem menu_reads (enough : ∀ᵐ x ∂draws S m q h, Public.Reads (fun a c ↦ use (R x) a c = true)
      (A (Derived.tags x))) :
    Reads R (menus C use k) S A :=
  enough.mono fun x h ↦ ⟨_, (C (R x)).sound k (use (R x)), h⟩

variable [Countable X]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

variable {hh : 0 < h} {K : Keys P} {e : P.SK ↪ Bits n}
    (fill : P.SK) (pad : Bits n) (v : Two.Consistent S K) (room : Nat.clog 2 (q+2) < h)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    {ε : ℝ≥0∞}
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)

include v room independent fixed

theorem raw_initial (sel : Initial P m → X)
    (mark : Fin L → User m → Bool)
    (same : ∀ r i, ((C i).mask r).initial = mark r)
    {B : Player P n m} (limit : Game.QueryBound B (q+1))
    (reads : ∀ᵐ x ∂draws S m q h, Public.Reads (fun a c ↦ use (initial sel x) a c = true)
      B)
    (yes : Full (initial sel) (menus C use k) (generate m q h hh K e) Data.unchanged
      (fun _ ↦ B) S) :
    let D := combine (rawSet (menus C use k) (fun r ↦ fromInitial (mark r) sel)
      hh e fill B pad)
    let S' := Plain.supply S n m q h
    OriginalResult q hh K e S B k
      (2 * (L : ℝ) * ((q+1 : Nat) : ℝ) * h * Raw.oneBound D S') ε :=
  raw_full fill pad v room (by decide) (one_mul L).symm independent
    (stable_initial C use k sel) fixed limit (menu_reads C use k reads)
    (fun r ↦ initial_match (branch (menus C use k) r) K (mark r) sel (same r)) yes

theorem flex_initial (sel : Initial P m → X)
    (mark : Fin L → User m → Bool)
    (same : ∀ r i, ((C i).mask r).initial = mark r)
    {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (reads : ∀ᵐ x ∂draws S m q h, Public.Reads (fun a c ↦ use (initial sel x) a c = true)
      (A (Derived.tags x)))
    (yes : Full (initial sel) (menus C use k) (generate m q h hh K e) (Derived.transform enc decode)
      A S) :
    let D := combine (flexSet (menus C use k) (fun r ↦ fromInitialFlex (mark r) sel)
      hh enc fill A pad)
    let S' := Plain.supply S n m q h
    DerivedResult hh K e enc decode S A k
      (2 * (L : ℝ) * ((q+1 : Nat) : ℝ) * h * Flex.oneBound D S') ε :=
  flex_full fill pad v room (by decide) (one_mul L).symm independent
    (stable_initial C use k sel) fixed parse uniformKey limit (menu_reads C use k reads)
    (fun r ↦ initial_flex (branch (menus C use k) r) K (mark r) sel (same r)) yes

theorem flex_header (sel : Tags P q → Initial P m → X)
    (mark : Fin L → Tags P q → User m → Bool)
    (same : ∀ r t keys, ((C (sel t keys)).mask r).initial = mark r t)
    {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (limit : ∀ t, Game.QueryBound (A t) (q+1))
    (reads : ∀ᵐ x ∂draws S m q h, Public.Reads (fun a c ↦ use (header sel x) a c = true)
      (A (Derived.tags x)))
    (yes : Full (header sel) (menus C use k) (generate m q h hh K e) (Derived.transform enc decode)
      A S) :
    let D := combine (flexSet (menus C use k) (fun r ↦ fromHeader (mark r) sel)
      hh enc fill A pad)
    let S' := Plain.supply S n m q h
    DerivedResult hh K e enc decode S A k
      (2 * (L : ℝ) * ((q+1 : Nat) : ℝ) * h * Flex.oneBound D S') ε :=
  flex_full fill pad v room (by decide) (one_mul L).symm independent
    (stable_header C use k sel) fixed parse uniformKey limit (menu_reads C use k reads)
    (fun r ↦ header_match (branch (menus C use k) r) K (mark r) sel (same r)) yes

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route
