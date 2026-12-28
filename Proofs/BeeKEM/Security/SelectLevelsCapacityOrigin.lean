module

public import Proofs.BeeKEM.Security.SelectLevelsCapacityVolume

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

open Nearby (active blank minimum changes full_iff_review)

def natural (m q h : Nat) : Code m q h :=
  ⟨fun _ ↦ false,fun _ ↦ Equiv.refl _⟩

def origin (m q h : Nat) (_ : Fin 1) := natural m q h

theorem base (m q h : Nat) (u : Fin 1) : (origin m q h u).base = blank m q h := rfl

theorem cost_volume {M : Profile m q} (i : Slot q) (t : Transcript (User m)) (b : Fin 1)
    (cap : ∀ j, M.keep j ≤ h) :
    (origin m q h b).cost i t M = Lineage.volume (touched i t.log).toRight M := by
  unfold Code.cost bill Lineage.volume
  apply prod_congr rfl
  intro j _
  rw [Code.index_eq _ _ cap]
  rfl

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

local notation "J" => Finset.toRight (touched i (Transcript.log (tr)))

theorem least_cost (up : IsUpdate (tr).log (i.val+1)) {M : Profile m q}
    (valid : (E).Valid M) (deep : M.keep i = h) :
    Lineage.volume (J) (M₀) ≤ Lineage.volume (J) M := by
  obtain ⟨inside,u,τ,sent⟩ := Lineage.update hh K e f k x y w B i up
  have alloc := allocated_derived hh K e f k x y w B limit room
  rw [Evidence.byLog_eq inj] at valid
  have src := ((Evidence.actual_valid hh K e f k x y w B limit room
    (HeaderLog.equalities_faithful (table x))).mp valid).1
  have full : h ≤ M.keep (Repeated.slot q (i.val+1)) := by rw [slot_number,deep]
  have le := (Lineage.least alloc inside sent src (.of_injective inj) full).2
  unfold Lineage.volume
  exact prod_le_prod fun j _ ↦ max_le_max le_rfl (le j)

variable (R U : Nat)

theorem origin_iff (hit : Screen.Accept k i.val (tr)) :
    Near (origin m q h) k R U i (tr) ↔
      review ∧ (active i (M₀)).card ≤ R ∧ Lineage.volume (J) (M₀) ≤ U := by
  constructor
  · intro yes
    refine ⟨(full_iff_review hh K e f k i x y w B limit room inj hit).mp yes.full,?_⟩
    obtain ⟨b,M,v,deep,high,le,paid⟩ := yes
    rw [base] at le
    rw [cost_volume _ _ b high] at paid
    exact ⟨(card_le_card (minimum hh K e f k i x y w B limit room inj hit.2.2 v deep)).trans le,
      (least_cost hh K e f k i x y w B limit room inj hit.2.2 v deep).trans paid⟩
  rintro ⟨valid,le,paid⟩
  refine ⟨0,M₀,?_,?_,Lineage.cap,?_,?_⟩
  · rw [Evidence.byLog_eq inj]
    exact (Lineage.plan_iff_review hh K e f k x y w B i limit room hit).mpr valid
  · have top := Lineage.top q hh (V) (i.val+1)
    rwa [slot_number] at top
  · rwa [base,changes hh K e f k i x y w B limit room inj hit.2.2]
  rwa [cost_volume _ _ _ Lineage.cap]

theorem pending_iff :
    pending (origin m q h) k R U i (tr) ↔ Mixed.Denied q h k i (tr) ∨
      (Screen.Accept k i.val (tr) ∧ review ∧
        (R < (active i (M₀)).card ∨ U < Lineage.volume (J) (M₀)) ∧
        ¬ (Profile.entire m q).OutsideWallet (tr).log k) := by
  have test := origin_iff hh K e f k i x y w B limit room inj R U
  constructor
  · rintro ⟨hit,no,blocked⟩
    rcases ((E).optimal_le i).lt_or_eq with lt|eq
    · exact .inl ⟨hit,lt⟩
    have ok := (full_iff_review hh K e f k i x y w B limit room inj hit).mp eq
    refine .inr ⟨hit,ok,?_,blocked⟩
    exact or_iff_not_imp_left.mpr fun le ↦ lt_of_not_ge fun paid ↦
      no ((test hit).mpr ⟨ok,le_of_not_gt le,paid⟩)
  rintro (bad|⟨hit,_,many,blocked⟩)
  · have hide := Nearby.denied_pending hh K e f k i x y w B limit room inj R bad
    exact ⟨bad.1,fun good ↦ bad.2.ne good.full,hide.2.2⟩
  refine ⟨hit,fun yes ↦ ?_,blocked⟩
  obtain ⟨_,few,paid⟩ := (test hit).mp yes
  exact many.elim (fun e ↦ e.not_ge few) (fun e ↦ e.not_ge paid)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Ranked
