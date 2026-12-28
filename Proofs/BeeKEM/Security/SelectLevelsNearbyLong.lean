module

public import Proofs.BeeKEM.Security.SelectLevelsNearbyBudget

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Nearby

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Cover (touched)
open Neighborhood (Coord)
open Mixed (Seed encode Agrees)

def Long (q h k R : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t ∧ (Evidence.byLog q h k t).optimal.keep i = h ∧
    ¬ (Profile.entire m q).OutsideWallet t.log k ∧
    R < (Wallet.necessary i t).card ∧ R < min ((t.dag.past (i.val+1)).card+1) (i.val+1)

section Actual

open Wallet (necessary)
open Lineage (plan Review)

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (i : Slot q)
    (x : Draw P m q h) (y : Nat → Bits n) (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "Y" => Game.run (Source.game (Data.derived D f)) B k w (x,y)
local notation "V" => Data.derivedFinal D f B k w (x,y)
local notation "tr" => Public.visible (Y)
local notation "E" => Evidence.byLog q h k (tr)

local notation "M₀" => plan q hh V (i.val+1)
local notation "review" => Review V (i.val+1) (Transcript.log Y) k

variable (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (inj : Function.Injective (table x))
include limit room inj

theorem long_of_pending {R : Nat} (no : pending (origin m q h) k R i (tr))
    (good : ¬ Mixed.Denied q h k i (tr)) : Long q h k R i (tr) := by
  have rest := ((pending_iff hh K e f k i x y w B limit room inj R).mp no).resolve_left good
  obtain ⟨hit,clear,large,off⟩ := rest
  exact ⟨hit,(full_iff_review hh K e f k i x y w B limit room inj hit).mpr clear,off,
    large.trans_le (card_le_card (inside_roster hh K e f k i x y w B limit room inj hit.2.2)),
    large.trans_le (active_le hh K e f k i x y w B limit room inj hit.2.2)⟩

end Actual

open Groups Phase.Private.Single

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)
local notation "μ" => law (draws S m q h) (uniform n)
local notation "D" => generate m q h hh K e
local notation "B" => (fun x : Draw P m q h ↦ A (Derived.tags x))
local notation "ε" => repeats S m q h
local notation "prob" => originalRate hh K e f k A S

variable {R L : Nat} {C : Deck m q h L}

theorem long_zero (early : i.val+1 ≤ R) :
    mass (prob (fun _ ↦ Long q h k R i)) = 0 := by
  apply mass_zero
  intro b
  let p := fun (_ : Draw P m q h) ↦ Long (m := m) q h k R i
  have empty : Endpoint.actual D f B k p b = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro w hit
    exact hit.2.2.2.2.not_ge (le_trans (min_le_right _ _) early)
  change (μ).real (Endpoint.actual D f B k p b) = 0
  rw [empty,measureReal_empty]

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) (room : Nat.clog 2 (q+2) < h)
    (locked : ∃ c : Target.Choice m q, i = c.2.2.1 ∧ ∀ tags, Target.Before c (A tags))

include limit room locked in
theorem history_error (rich : C.Rich (origin m q h) R) :
    ENNReal.ofReal |diff ((C.groups hh k R i).missedRate hh K e f k A i S) -
      diff (prob (fun _ ↦ Mixed.Denied q h k i))| ≤
      ε + ε + mass (prob (fun _ ↦ Long q h k R i)) := by
  rw [missed_original _ hh K e f k A i limit room S locked]
  refine signed hh K e f k A S _ _ _ fun b v inj ↦ ?_
  have same := Deck.omitted_iff rich hh K e f k i v.1 v.2 (fun _ ↦ b) (B v.1) (limit _) room inj
  constructor
  · exact fun bad ↦ same.mpr (denied_pending hh K e f k i v.1 v.2 (fun _ ↦ b)
      (B v.1) (limit _) room inj R bad)
  intro lost
  apply or_iff_not_imp_left.mpr
  exact long_of_pending hh K e f k i v.1 v.2 (fun _ ↦ b) (B v.1) (limit _) room inj (same.mp lost)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Nearby
