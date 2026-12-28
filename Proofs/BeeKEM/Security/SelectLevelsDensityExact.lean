module

public import Proofs.BeeKEM.Security.SelectLevelsDensityIff

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Density

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near edits pending)
open Cover (touched)
open Levels.Retention (Good)
open RowBox (CloseTo changes)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {a : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {E : Evidence m q h}
    {M N V : Profile m q} {c : Seed m q h}
variable {T : Finset (Coord m q)} {α : Type} [Fintype α]

open Replay.Mixed (Agrees encode)

theorem agrees_iff :
    (edits i t c M).card ≤ 0 ↔ Agrees (touched i t.log) M c := by
  rw [Nat.le_zero,card_eq_zero,eq_empty_iff_forall_notMem]
  constructor
  · intro no
    constructor
    · intro x mem
      exact not_not.mp fun ne ↦ no (.inl x) (mem_filter.mpr ⟨mem_toLeft.mp mem,decide_eq_true ne⟩)
    intro j mem
    exact not_not.mp fun ne ↦ no (.inr j) (mem_filter.mpr ⟨mem_toRight.mp mem,decide_eq_true ne⟩)
  intro agree a mem
  obtain ⟨seen,bad⟩ := mem_filter.mp mem
  rcases a with x|j
  · exact of_decide_eq_true bad (agree.1 _ (mem_toLeft.mpr seen))
  exact of_decide_eq_true bad (agree.2 _ (mem_toRight.mpr seen))

theorem encode_own (i : Slot q) (t : Transcript (User m)) (c : Seed m q h) :
    Agrees (touched i t.log) (encode i c) c := by
  refine ⟨fun _ _ ↦ rfl,fun j mem ↦ ?_⟩
  have lt := Replay.Nearby.before (t := t) (mem_toRight.mp mem)
  simp [encode,lt,lt.ne]

variable (run : Replay.RealLog q hh k t)
include run

theorem serves_zero : Serves k 0 i c t ↔ (Evidence.byLog q h k t).Valid (encode i c) := by
  constructor
  · rintro ⟨M,⟨valid,deep,_⟩,zero⟩
    rw [RowBox.changes_eq,agrees_iff] at zero
    cases run with
    | mk K e f x y w B limit room inj =>
      obtain ⟨src,free⟩ := (TracePlan.observed_iff hh K e f k x y w B limit room inj).mp valid
      exact (TracePlan.observed_iff hh K e f k x y w B limit room inj).mpr
        ⟨Replay.Mixed.copy_sources hh K e f k i x y w B limit room inj deep zero src,
         zero.wallet deep free⟩
  intro ok
  exact ⟨_,⟨ok,Replay.Mixed.deep ..,Replay.Mixed.cap i c⟩,by
    rw [RowBox.changes_eq,agrees_iff]
    exact encode_own i t c⟩

theorem touched_bound (hit : Screen.Accept k i.val t) : (touched i t.log).card ≤ q-1 := by
  apply Biased.touched_le hit
  cases run with
  | mk K e f x y w B limit _ _ =>
    exact limit.length ((generate m q h hh K e).derived f).game k w (x,y)

theorem expand {F : Fin W → Seed m q h} {L : Nat} {D : Replay.Nearby.Deck m q h L}
    (rich : D.Rich F R) (hit : Screen.Accept k i.val t) (near : Near F k R i t) :
    Near D.trial k 0 i t := by
  obtain ⟨a,M,v,deep,cap,few⟩ := near
  obtain ⟨w,_,agree⟩ := rich.get i t M a cap (touched_bound run hit) few
  exact ⟨w,M,v,deep,cap,agrees_iff.mpr agree⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Density
