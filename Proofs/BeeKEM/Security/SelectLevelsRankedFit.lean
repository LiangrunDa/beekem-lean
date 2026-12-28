module

public import Proofs.BeeKEM.Security.SelectLevelsRankedDeck

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Ranked

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Cover (touched)
open Neighborhood (Coord)
open Mixed (Seed encode Agrees)
open Nearby (Deck edits different before)

section

open Nearby (edits_eq)
open Nearby.Deck (groups profile)
variable {L W R U : Nat} {C : Deck m q h L} {ref : Fin W → Code m q h}
variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (i : Slot q)
    (x : Draw P m q h) (y : Nat → Bits n) (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "Y" => Game.run (Source.game (Data.derived D f)) B k w (x,y)
local notation "V" => Data.derivedFinal D f B k w (x,y)
local notation "tr" => Public.visible (Y)
local notation "E" => Evidence.byLog q h k (tr)

variable (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (inj : Function.Injective (table x))
include limit room inj

variable (rich : Rich ref C i R U)
include rich

theorem found_iff (hit : Screen.Accept k i.val (tr)) :
    (C.lookup hh k R i (tr)).value.isSome = true ↔ Near ref k R U i (tr) := by
  have ok := Directory.anchor_actual hh K e f k x y w B limit room
  rw [C.some_iff hh k R i (tr) ok]
  constructor
  · rintro ⟨a,small,adm⟩
    obtain ⟨b,base,paid⟩ := rich.paid a
    rw [base] at small
    refine ⟨b,C.profile i a,?_,Mixed.deep _ _,Mixed.cap _ _,small,paid _⟩
    rw [Evidence.byLog_eq inj]
    rw [Mixed.same_eq inj] at adm
    exact (Profile.admitted_iff_valid hh _ k K e f x y w B limit room (.of_injective inj)).mp adm
  rintro ⟨b,M,valid,deep,cap,small,paid⟩
  have len : (tr).log.length ≤ q+1 := limit.length ((D).derived f).game k w (x,y)
  have early : i.val ≤ q-1 := by
    have seen := (Lineage.update hh K e f k x y w B i hit.2.2).1
    have total := Accounting.derived _ k (x,y) w _ f limit seen
    omega
  obtain ⟨a,base,agree⟩ := rich.get (tr) M b cap early (Biased.touched_le hit len) small paid
  refine ⟨a,?_,Mixed.copy_ok hh K e f k i x y w B limit room inj deep agree valid⟩
  rwa [profile,base,edits_eq agree]

theorem omitted_iff :
    (C.groups hh k R i).omitted hh k i x (tr) ↔ pending ref k R U i (tr) := by
  have small := Directory.anchor_actual hh K e f k x y w B limit room
  have found := found_iff hh K e f k i x y w B limit room inj rich
  simp only [Groups.omitted,groups,pending]
  cases eq : (C.lookup hh k R i (tr)).value with
  | none =>
    have no (hit : Screen.Accept k i.val (tr)) : ¬ Near ref k R U i (tr) := by
      rw [← found hit,eq]
      simp
    have iff := Profile.entire_admitted hh k K e f x y w B limit room
    exact ⟨fun h ↦ ⟨h.1,no h.1,mt iff.mpr h.2⟩,fun h ↦ ⟨h.1,mt iff.mp h.2.2⟩⟩
  | some j =>
    have yes := (C.sound hh k R i (tr) small eq).2
    rw [Mixed.same_eq inj] at yes
    exact ⟨fun h ↦ (h.2 yes).elim,fun h ↦ (h.2.1 ((found h.1).mp (by simp [eq]))).elim⟩

end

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

variable {L W R U : Nat} {C : Deck m q h L} {ref : Fin W → Code m q h}
variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) (room : Nat.clog 2 (q+2) < h)
    (locked : ∃ c : Target.Choice m q, i = c.2.2.1 ∧ ∀ tags, Target.Before c (A tags))

include limit room locked in
theorem error_le (rich : Rich ref C i R U) :
    ENNReal.ofReal |diff ((C.groups hh k R i).missedRate hh K e f k A i S) -
      diff (prob (fun _ ↦ pending ref k R U i))| ≤ ε + ε := by
  rw [missed_original _ hh K e f k A i limit room S locked]
  exact error_of_iff hh K e f k A S _ _ fun b v inj ↦
    (omitted_iff hh K e f k i v.1 v.2 (fun _ ↦ b) (B v.1) (limit _) room inj rich).symm

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Ranked
