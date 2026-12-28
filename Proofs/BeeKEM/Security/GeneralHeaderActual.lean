module

public import Proofs.BeeKEM.Security.GeneralHeaderRule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.HeaderLog

open IdealSecret SingleChallenge Select

variable {P : Suite} {L : Type} [DecidableEq L] {n m q h N : Nat}
  {M : Mask m q} {z : Tags L m q h} {read : L → P.PK}
  (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
  (k : Nat) (x : Draw P m q h) (y : Nat → Bits n) (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "Y" => Data.derivedFinal D f B k w (x,y)
local notation "A" => Data.adapt D f k x w B
local notation "run" => Game.run (Source.game (Data.derived D f)) B k w (x,y)
local notation "snaps" => Archive.snapshots (D) k (x,y) w (A)

omit [DecidableEq L] in
theorem actual (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (inj : Function.Injective read) (eq : ∀ a, read (z a) = table x a) :
    Matches hh x (Y) (run).dag (run).log z read :=
  ⟨allocated_derived hh K e f k x y w B limit room,
    Roster.aligned_derived (D) k (x,y) w B f, inj, eq⟩

theorem actual_values (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h) :
    Matches hh x (Y) (run).dag (run).log (table x) id :=
  actual hh K e f k x y w B limit room Function.injective_id (fun _ ↦ rfl)

theorem actual_addresses (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (inj : Function.Injective (table x)) :
    Matches hh x (Y) (run).dag (run).log id (table x) :=
  actual hh K e f k x y w B limit room inj (fun _ ↦ rfl)

theorem rule_iff_both (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (inj : Function.Injective read) (eq : ∀ a, read (z a) = table x a) (i : Slot q) :
    rule hh z k i M (run).dag (run).log = true ↔
      Gate.Passed (check M (table x)) (Y) ∧ Screen.Listed (known (book M x)) (snaps) := by
  have sim := actual hh K e f k x y w B limit room inj eq
  rw [rule, Bool.and_eq_true, sim.passed, sim.wallet,
    Scan.walletFor_iff_listed hh K e f k x y w B limit]

theorem rule_of_wallet (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (inj : Function.Injective read) (eq : ∀ a, read (z a) = table x a) {i : Slot q}
    (prior : Scan.walletRule k i M (run).dag (run).log = true) :
    rule hh z k i M (run).dag (run).log = true := by
  obtain ⟨roster, free⟩ := Scan.walletRule_iff.mp prior
  apply (rule_iff_both hh K e f k x y w B limit room inj eq i).mpr
  exact ⟨passed_of_sources M hh K e f k x y w B limit room
    (sources_of_roster M hh K e f k x y w B limit room roster),
    listed_of_wallet M hh K e f k x y w B limit free⟩

theorem wallet_iff_rule (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (inj : Function.Injective read) (eq : ∀ a, read (z a) = table x a)
    (same : M.UniformValues (table x)) (i : Slot q) :
    Scan.walletRule k i M (run).dag (run).log = true ↔ rule hh z k i M (run).dag (run).log = true :=
  (walletRule_iff_both hh K e f k x y w B limit room i same).trans
    (rule_iff_both hh K e f k x y w B limit room inj eq i).symm

local notation "real" => Game.run (Source.game (Data.derived D f)) B k (fun _ ↦ false)

theorem ready_iff (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (inj : Function.Injective read) (eq : ∀ a, read (z a) = table x a)
    (F : Select.Plan m q N) :
    Ready F hh K e f B k x ↔
      ∀ i r y, Select.accept F.part k i r (Public.visible (real (x,y))) →
        rule hh z k i (F.mask i r) (real (x,y)).dag (real (x,y)).log = true := by
  constructor
  · intro ok i r y score
    exact (rule_iff_both hh K e f k x y _ B limit room inj eq i).mpr (ok i r y score)
  · intro ok i r y M score
    exact (rule_iff_both hh K e f k x y _ B limit room inj eq i).mp (ok i r y score)

theorem ready_menu (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (inj : Function.Injective read) (eq : ∀ a, read (z a) = table x a)
    (C : Menu m q N) (cover : ∀ i y, Screen.Accept k i.val (Public.visible (real (x,y))) →
      ∃ r, rule hh z k i (C.mask i r) (real (x,y)).dag (real (x,y)).log = true) :
    Ready (C.plan (rule hh z k)) hh K e f B k x := by
  apply (ready_iff hh K e f k x B limit room inj eq _).mpr
  intro i r y score
  exact C.picked _ score (cover i y score.1)

end Proofs.BeeKEM.Security.Live.Wide.HeaderLog
