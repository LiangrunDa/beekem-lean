module

public import Proofs.BeeKEM.Security.GeneralWalletRule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open IdealSecret SingleChallenge

variable {P : Suite} {m n q h L : Nat}

section Actual

variable (M : Mask m q) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (k : Nat) (x : Draw P m q h) (y : Nat → Bits n)
  (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "Y" => Data.derivedFinal D f B k w (x,y)
local notation "A" => Data.adapt D f k x w B
local notation "run" => Game.run (Source.game (Data.derived D f)) B k w (x,y)

theorem outsideWallet_derived (limit : Game.QueryBound B (q+1)) :
    M.OutsideWallet (run).log k ↔ M.Unmarked (Y) (run).log k := by
  rw [Data.adapt_run, Data.adapt_final]
  exact outsideWallet_iff (Roster.aligned (D) k (x,y) w A)
    (Origin.bounded (D) k (x,y) w ((D).adapt_bound f k x w limit))
    (fun _ _ ↦ Archive.view_of_compromise (D) k (x,y) w A)

theorem listed_of_wallet (limit : Game.QueryBound B (q+1))
    (ok : M.OutsideWallet (run).log k) :
    Screen.Listed (known (book M x)) (Archive.snapshots D k (x,y) w A) := by
  have free := (outsideWallet_derived M hh K e f k x y w B limit).mp ok
  rw [Data.adapt_run, Data.adapt_final] at free
  intro b z answer p hp
  have leak := (Archive.snapshots_iff (D) k (x,y) w A b z.seen).mpr ⟨z, answer, rfl⟩
  obtain ⟨r, _, key, kept⟩ := Archive.held_source (D) k (x,y) w A answer hp
  have mark := free b z.seen leak r kept
  apply recognizes M x
  refine ⟨Origin.personal q hh b r, ?_, (key.trans (Origin.personal_value hh K e x b r)).symm⟩
  cases r <;> exact mark

end Actual

variable (F : Plan m q L) (hh : 0 < h) (K : Keys P)
  (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n) (B : Player P n m)
  (k : Nat) (x : Draw P m q h)

local notation "D" => generate m q h hh K e
local notation "run" => Game.run (Source.game (Data.derived D f)) B k (fun _ ↦ false)
local notation "final" => Data.derivedFinal D f B k (fun _ ↦ false)

theorem ready_of_wallet_sources (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (cover : ∀ i r y, accept F.part k i r (Public.visible (run (x,y))) →
      (F.mask i r).Sources x (final (x,y)) ∧ (F.mask i r).OutsideWallet (run (x,y)).log k) :
    Ready F hh K e f B k x := by
  intro i r y M score
  obtain ⟨src, ok⟩ := cover i r y score
  exact ⟨passed_of_sources M hh K e f k x y _ B limit room src,
    listed_of_wallet M hh K e f k x y _ B limit ok⟩

theorem ready_of_wallet_log (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (cover : ∀ i r y, accept F.part k i r (Public.visible (run (x,y))) →
      (F.mask i r).Rostered (run (x,y)).dag (run (x,y)).log ∧
        (F.mask i r).OutsideWallet (run (x,y)).log k) :
    Ready F hh K e f B k x := by
  apply ready_of_wallet_sources F hh K e f B k x limit room
  intro i r y score
  obtain ⟨chosen, ok⟩ := cover i r y score
  exact ⟨sources_of_roster _ hh K e f k x y _ B limit room chosen, ok⟩

end Proofs.BeeKEM.Security.Live.Wide.Select
