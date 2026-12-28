module

public import Proofs.BeeKEM.Security.GeneralSelectSources

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open IdealSecret SingleChallenge

variable {P : Suite} {m n q h L : Nat}
  (F : Plan m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (B : Player P n m) (k : Nat) (x : Draw P m q h)

local notation "D" => generate m q h hh K e
local notation "run" => Game.run (Source.game (Data.derived D f)) B k (fun _ ↦ false)
local notation "final" => Data.derivedFinal D f B k (fun _ ↦ false)

theorem ready_of_sources (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (cover : ∀ i r y, accept F.part k i r (Public.visible (run (x,y))) →
      (F.mask i r).Sources x (final (x,y)) ∧
        (F.mask i r).Safe (run (x,y)).dag (run (x,y)).log k (i.val+1)) :
    Ready F hh K e f B k x := by
  intro i r y M good
  obtain ⟨src, mark⟩ := cover i r y good
  obtain ⟨a, ctr, challenge⟩ := good.1.2.1
  exact ⟨passed_of_sources _ hh K e f k x y _ B limit room src,
    listed_of_safe _ hh K e f k x y _ B i limit good.1.1.1 challenge good.1.2.2 mark⟩

theorem ready_of_registered (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (cover : ∀ i r y, accept F.part k i r (Public.visible (run (x,y))) →
      (F.mask i r).Registered hh x (final (x,y)) ∧
        (F.mask i r).Safe (run (x,y)).dag (run (x,y)).log k (i.val+1)) :
    Ready F hh K e f B k x := by
  apply ready_of_sources F hh K e f B k x limit room
  intro i r y score
  obtain ⟨reg, ok⟩ := cover i r y score
  exact ⟨reg.sources (allocated_derived hh K e f k x y _ B limit room), ok⟩

theorem ready_single (choose : Slot q → Mask m q) (active : ∀ i, (choose i).row i = true)
    (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (cover : ∀ i y, Screen.Accept k i.val (Public.visible (run (x,y))) →
      (choose i).Registered hh x (final (x,y)) ∧
        (choose i).Safe (run (x,y)).dag (run (x,y)).log k (i.val+1)) :
    Ready (.single choose active) hh K e f B k x :=
  ready_of_registered _ hh K e f B k x limit room fun i _ y good ↦ cover i y good.1

end Proofs.BeeKEM.Security.Live.Wide.Select
