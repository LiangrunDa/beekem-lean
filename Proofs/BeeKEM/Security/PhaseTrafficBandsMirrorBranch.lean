module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorWhole
public import Proofs.BeeKEM.Security.CommonPackSyntaxBroadcast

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

def freshBudget (m : Nat) := 2*(m+1) + setupCost m
def budget (C : BatchCase m) := max C.capacity (freshBudget m)
def places (C : BatchCase m) := C.guests.length+2

def branch (C : BatchCase m) (d : Bool) (judge : Judge m P n) : Wide.Player P n m :=
  if d then Growing.play C.steps judge else Round.player judge

def strategy (C : BatchCase m) (choose : (User m → P.PK) → Bool)
    (judge : Bool → Judge m P n) : Wide.Player P n m :=
  fun y ↦
    let take := match y with
      | .inl (.ready p) => choose p
      | _ => false
    branch C take (judge take) y

theorem bound (C : BatchCase m) (choose : (User m → P.PK) → Bool) (judge : Bool → Judge m P n) :
    Game.QueryBound (strategy C choose judge) (budget C + 1) := by
  have each (d : Bool) : Game.QueryBound (branch C d (judge d)) (budget C + 1) := by
    cases d
    · exact (Round.bound _).mono ((le_max_right _ _).trans (Nat.le_succ _))
    · exact (Broadcast.bound C.first C.second C.guests C.early C.turns C.watch _).mono
        (Nat.succ_le_succ (le_max_left _ _))
  intro y
  exact each _ y

variable {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (k : Nat) (world : Nat → Bool) (v : Ω) (tape : Nat → Bits n)

theorem executed (C : BatchCase m) (choose : (User m → P.PK) → Bool)
    (judge : Bool → Judge m P n) :
    let d := choose (D.initial v)
    (D.derived f).game.run (strategy C choose judge) k world (v,tape) =
      (D.derived f).game.run (branch C d (judge d)) k world (v,tape) := rfl

theorem exposed_run (C : BatchCase m) (judge : Judge m P n) (room : C.capacity ≤ q)
    (pos : 0 < k) :
    let t := Public.visible ((D.derived f).game.run (branch C true judge) k world (v,tape))
    Game.Accept k true t →
      Test (places C) q k t ∧
      count q k (Common.all m) t true = places C ∧ places C < count q k (Common.all m) t false := by
  intro u won
  have log : EntryLog u.dag u.log := (real_log_derived D k (v,tape) world (branch C true judge) f).toEntryLog
  have serial : Serial 1 u.log := (Replayed.derived D f (branch C true judge) k world v tape).serial
  have cap := (Broadcast.CommonRound.capacity _ _ C.turns).trans (Nat.succ_le_succ room)
  have reached : Broadcast.Reached P C.first C.second C.guests C.early C.turns C.watch u.dag u.log :=
    Broadcast.derived D f k C.early C.turns C.watch C.distinct world (v,tape) judge
  have valid := (range_of_reached (tr := u) reached).valid cap log.toActual won.1
  have first := front reached cap log won.1
  have limit : Game.QueryBound (branch C true judge) (q+1) :=
    (Broadcast.bound C.first C.second C.guests C.early C.turns C.watch _).mono (Nat.succ_le_succ room)
  have len : u.log.length ≤ q+1 := limit.length (D.derived f).game k world (v,tape)
  exact ⟨⟨Common.clear_iff.mpr ⟨_,valid⟩,min_le_of_left_le first.le⟩,
    first,back reached cap pos serial len⟩

theorem unexposed_run (judge : Judge m P n) (room : freshBudget m ≤ q) :
    let t := Public.visible ((D.derived f).game.run (Round.player judge) k world (v,tape))
    Test r q k t ∧ count q k (Common.all m) t false = 0 ∧ m+1 ≤ count q k (Common.all m) t true := by
  intro u
  have h := (whole_run D f k world v tape judge).1
  have all : Whole k u := ⟨⟨h.predicate,h.total,h.updated,h.challenged,h.parents,h.concurrent⟩,h.unexposed⟩
  exact ⟨all.test,(all.zero q).1,all.many (by unfold freshBudget at room; omega)⟩

theorem tested (C : BatchCase m) (choose : (User m → P.PK) → Bool) (judge : Bool → Judge m P n)
    (room : budget C ≤ q) (pos : 0 < k) :
    let t := Public.visible ((D.derived f).game.run (strategy C choose judge) k world (v,tape))
    Game.Accept k true t → Test (places C) q k t := by
  rw [executed]
  cases d : choose (D.initial v)
  · exact fun _ ↦ (unexposed_run D f k world v tape (r := places C) (judge false)
      ((le_max_right _ _).trans room)).1
  · exact fun won ↦ (exposed_run D f k world v tape C (judge true)
      ((le_max_left _ _).trans room) pos won).1

end Example

end Mirror

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
