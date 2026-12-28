module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorBranch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Bands

open Wide.Select.Common.Pack

variable {r h : Nat}

namespace Mirror

open Neighborhood (Sub)
open Common (ValidMask)
open Learning (Replayed)

variable {X Y Z : Mask m q} {c : Book m q r} {l : Fin r}

namespace Example

open Live.Growing Live.Growing.RepeatedRecovery
open Broadcast.CommonRound
open IdealSecret
variable {P : Suite} {p n : Nat} {xs : List (User m)} {w : Watch}
    {u : User m} {z : Public.Group (User m) P} {y : Query (User m)}

local notation "team" => a :: b :: xs
local notation "startOp" => Growing.RepeatedRecovery.target p xs.length

open Live.Wave
open Syntax (BatchCase)

def Forced (r q k : Nat) (t : Transcript (User m)) (d : Bool) : Prop :=
  (∃ z : Index m q r, Fits k (Common.all m) t z) ∧
    ∀ z : Index m q r, Fits k (Common.all m) t z → forward z = d

theorem forced (actual : Serial 1 t.log) (ok : Test r q k t) {d : Bool}
    (strict : r < count q k (Common.all m) t (!d)) : Forced r q k t d := by
  refine ⟨(fits_iff actual).mpr ok,?_⟩
  intro i hit
  by_contra wrong
  have opp : forward i = !d := by cases d <;> cases eq : forward i <;> simp_all
  have small := hit.size actual
  rw [opp] at small
  exact strict.not_ge small

variable {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (k : Nat) (world : Nat → Bool) (v : Ω) (tape : Nat → Bits n)

theorem chosen (C : BatchCase m) (choose : (User m → P.PK) → Bool) (judge : Bool → Judge m P n)
    (spare : places C < m+1) (room : budget C ≤ q) (pos : 0 < k) :
    let t := Public.visible ((D.derived f).game.run (strategy C choose judge) k world (v,tape))
    Game.Accept k true t → Forced (places C) q k t (choose (D.initial v)) := by
  intro u won
  have actual := Replayed.derived D f (strategy C choose judge) k world v tape
  have ok := tested D f k world v tape C choose judge room pos won
  apply forced actual.serial ok
  unfold u at won
  rw [executed] at won ⊢
  cases d : choose (D.initial v)
  · exact spare.trans_le (unexposed_run D f k world v tape (r := places C) (judge false)
      ((le_max_right _ _).trans room)).2.2
  · rw [d] at won
    exact (exposed_run D f k world v tape C (judge true) ((le_max_left _ _).trans room) pos won).2.2

theorem two_sides (C : BatchCase m) (spare : places C < m+1) (room : budget C ≤ q)
    (pos : 0 < k) (enough : k ≤ C.turns) (d : Bool) :
    let t := Public.visible ((D.derived f).game.run
      (strategy C (fun _ ↦ d) (fun _ _ ↦ true)) k world (v,tape))
    Game.Accept k true t ∧ Forced (places C) q k t d ∧
      (if d then
        Broadcast.Reached P C.first C.second C.guests C.early C.turns C.watch t.dag t.log
        else Whole k t) := by
  intro t
  suffices Game.Accept k true t ∧
      (if d then
        Broadcast.Reached P C.first C.second C.guests C.early C.turns C.watch t.dag t.log
        else Whole k t) by
    exact ⟨this.1,chosen D f k world v tape C (fun _ ↦ d) (fun _ _ ↦ true)
      spare room pos this.1,this.2⟩
  unfold t
  rw [executed]
  cases d
  · obtain ⟨h,_,yes⟩ := whole_run D f k world v tape (fun _ ↦ true)
    exact ⟨⟨h.predicate,yes⟩,⟨⟨h.predicate,h.total,h.updated,h.challenged,h.parents,h.concurrent⟩,
      h.unexposed⟩⟩
  · have first := Broadcast.scored D f k C.early C.turns C.watch C.distinct world (v,tape)
      pos enough 0 (by simp)
    exact ⟨first.1,Broadcast.derived D f k C.early C.turns C.watch C.distinct world (v,tape)
      (fun _ ↦ true)⟩

theorem distinct (C : BatchCase m) (spare : places C < m+1) (room : budget C ≤ q)
    (pos : 0 < k) (enough : k ≤ C.turns) :
    ¬ ∃ sign, ∀ d : Bool,
      let t := Public.visible ((D.derived f).game.run
        (strategy C (fun _ ↦ d) (fun _ _ ↦ true)) k world (v,tape))
      ∃ z : Index m q (places C), forward z = sign ∧ Fits k (Common.all m) t z := by
  rintro ⟨sign,h⟩
  have same (d : Bool) : sign = d := by
    obtain ⟨z,eq,fits⟩ := h d
    exact eq.symm.trans ((two_sides D f k world v tape C spare room pos enough d).2.1.2 z fits)
  exact Bool.false_ne_true ((same false).symm.trans (same true))

end Example

end Mirror

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
