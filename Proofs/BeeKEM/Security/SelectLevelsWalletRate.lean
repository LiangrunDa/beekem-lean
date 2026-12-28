module

public import Proofs.BeeKEM.Security.SelectLevelsWallet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Wallet

open Groups Phase.Private.Single
variable {L : Nat} (C : Menu m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q) (i : Slot q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

noncomputable def rate :=
  originalRate hh K e f k A S (fun _ ↦ rejected C k i)

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

variable (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) (room : Nat.clog 2 (q+2) < h)
    (locked : ∃ d : Target.Choice m q, i = d.2.2.1 ∧ ∀ tags, Target.Before d (A tags))

include limit room locked in
theorem missed_rate :
    (groups C k i h).missedRate hh K e f k A i S = rate C hh K e f k A i S := by
  rw [missed_original _ hh K e f k A i limit room S locked]
  funext b
  unfold rate originalRate
  congr 1
  ext w
  exact and_congr_right fun _ ↦ not_congr
    (cleared_iff C k i hh K e f w.1 w.2 (fun _ ↦ b) (A (Derived.tags w.1)) (limit _) room).symm

def prefixMenu (m q : Nat) : Menu m q 1 where
  mask i _ := ⟨fun _ ↦ true, fun j ↦ decide (j ≤ i)⟩
  active _ _ := decide_eq_true le_rfl
  fallback := 0

theorem prefix_rostered (t : Transcript (User m)) :
    ((prefixMenu m q).mask i 0).Rostered t.dag t.log :=
  fun _ on ↦ ⟨fun _ _ ↦ rfl, fun _ prev ↦
    decide_eq_true (prev.lt.le.trans (of_decide_eq_true on))⟩

theorem cleared_prefix (t : Transcript (User m)) :
    Cleared (prefixMenu m q) k i t ↔ ((prefixMenu m q).mask i 0).OutsideWallet t.log k := by
  constructor
  · rintro (⟨_,_,free⟩|all)
    · exact free
    exact all.down (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
  exact fun free ↦ .inl ⟨0,prefix_rostered i t,free⟩

theorem rejected_prefix (t : Transcript (User m)) :
    rejected (prefixMenu m q) k i t ↔ Screen.Accept k i.val t ∧
      ∃ x s, Query.compromise x s ∈ t.log ∧
        (Scan.later t.log s x (Scan.lastAdd t.log s x) < k ∨
          ∃ j : Slot q, j ≤ i ∧ j.val+1 ∈ s ∧ Query.update x (j.val+1) ∈ t.log ∧
            Scan.issuedAfter t.log s x (j.val+1) < k) := by
  rw [rejected,cleared_prefix]
  simp only [Mask.OutsideWallet,prefixMenu, true_implies,decide_eq_true_eq,
    not_forall, not_and_or, exists_prop, not_le]

end Wallet

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
