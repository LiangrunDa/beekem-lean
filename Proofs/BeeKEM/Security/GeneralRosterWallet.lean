module

public import Proofs.BeeKEM.Security.GeneralRosterReturned

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open IdealSecret SingleChallenge

variable {P : Suite} {m q h n k : Nat} {M : Mask m q} {x : Draw P m q h}
  {tab : Table P m q h} {qs : List (Query (User m))} {hh : 0 < h}

def Mask.UniformValues (M : Mask m q) (tab : Table P m q h) : Prop :=
  ∀ a b, tab a = tab b → M.mark a = M.mark b

theorem Mask.UniformValues.of_injective (inj : Function.Injective tab) : M.UniformValues tab :=
  fun _ _ eq ↦ congrArg M.mark (inj eq)

theorem Mask.UniformValues.compatible (same : M.UniformValues tab) : M.Compatible tab := by
  rintro _ _ a _ ⟨b, _, mark, eq⟩
  exact (same a b eq.symm).trans mark

theorem Mask.UniformValues.known_iff (same : M.UniformValues (table x))
    (a : Address m q h) : known (book M x) (table x a) = true ↔ M.mark a = false := by
  rw [Select.known_iff]
  constructor
  · rintro ⟨b, mark, eq⟩
    exact (same a b eq.symm).trans mark
  · exact fun mark ↦ ⟨a, mark, rfl⟩

theorem walletFor_of_outside (free : M.OutsideWallet qs k) (hh : 0 < h)
    (x : Draw P m q h) : Scan.walletFor hh (table x) (known (book M x)) qs k = true := by
  rw [Scan.walletFor_iff]
  intro b s leak a mem
  obtain ⟨cold, warm⟩ := free b s leak
  apply recognizes M x
  refine ⟨a, Bool.eq_false_iff.mpr ?_, rfl⟩
  intro marked
  rcases Scan.mem_walletAddresses.mp mem with ⟨small, rfl⟩ | ⟨j, ⟨present, up, small⟩, rfl⟩
  · exact small.not_ge (cold marked)
  · exact small.not_ge (warm j marked present up)

theorem Mask.UniformValues.walletFor_iff (same : M.UniformValues (table x)) :
    Scan.walletFor hh (table x) (known (book M x)) qs k = true ↔ M.OutsideWallet qs k := by
  refine ⟨?_, fun free ↦ walletFor_of_outside free hh x⟩
  intro listed b s leak
  have free (a : Address m q h) (mem : a ∈ Scan.walletAddresses q hh qs k b s)
      (marked : M.mark a = true) : False :=
    Bool.false_ne_true (((same.known_iff a).mp
      (Scan.walletFor_iff.mp listed b s leak a mem)).symm.trans marked)
  constructor
  · intro mark
    exact le_of_not_gt fun small ↦ free _ (Scan.mem_walletAddresses.mpr (.inl ⟨small,rfl⟩)) mark
  · intro j marked present up
    exact le_of_not_gt fun small ↦ free _ (Scan.mem_walletAddresses.mpr
      (.inr ⟨j, ⟨present, up, small⟩, rfl⟩)) marked

section Actual

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
  (f : Transform (Draw P m q h) n) (k : Nat) (x : Draw P m q h) (y : Nat → Bits n)
  (w : Nat → Bool) (B : Player P n m)

local notation "D" => generate m q h hh K e
local notation "Y" => Data.derivedFinal D f B k w (x,y)
local notation "A" => Data.adapt D f k x w B
local notation "run" => Game.run (Source.game (Data.derived D f)) B k w (x,y)
local notation "snaps" => Archive.snapshots (D) k (x,y) w (A)

theorem walletRule_iff_both (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (i : Slot q) (same : M.UniformValues (table x)) :
    Scan.walletRule k i M (run).dag (run).log = true ↔
      Gate.Passed (check M (table x)) (Y) ∧ Screen.Listed (known (book M x)) (snaps) := by
  rw [Scan.walletRule_iff, ← Scan.rostered_iff,
    rostered_iff_passed M hh K e f k x y w B limit room same.compatible,
    ← Scan.walletFor_iff_listed hh K e f k x y w B limit, same.walletFor_iff]

theorem walletClear_iff_both (limit : Game.QueryBound B (q+1)) (room : Nat.clog 2 (q+2) < h)
    (i : Slot q) (inj : Function.Injective (table x)) :
    Scan.walletClear (run).dag (run).log k i = true ↔
      ∃ M : Mask m q, M.row i = true ∧ Gate.Passed (check M (table x)) (Y) ∧
        Screen.Listed (known (book M x)) (snaps) := by
  rw [Scan.walletClear_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦
    Scan.walletRule_iff.symm.trans
      (walletRule_iff_both hh K e f k x y w B limit room i (.of_injective inj))

end Actual
end Proofs.BeeKEM.Security.Live.Wide.Select
