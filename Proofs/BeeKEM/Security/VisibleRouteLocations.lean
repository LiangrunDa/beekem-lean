module

public import Proofs.BeeKEM.Security.VisibleRouteAffordable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Narrow

open Agreement IdealSecret SingleChallenge

private theorem step {U S R : Type} (p : Veil.Plan U) (d : Nat) (slots : Finset Nat)
    (allowed : ∀ x, (p d x).value ≠ 0 → d ∈ slots)
    (r : Request U) (a : Answer S R) (t : Transcript U)
    (tail : (Scan.leaks t.log).length ≤ (slots.erase d).card) :
    (Scan.leaks (t.record (Veil.send p d r) a).log).length ≤ slots.card := by
  have bound := tail.trans (Finset.card_le_card (Finset.erase_subset d slots))
  cases r with
  | compromise x =>
    rw [Veil.send]
    split
    · exact bound
    · rename_i yes
      rw [← Finset.card_erase_add_one (allowed x yes)]
      exact Nat.succ_le_succ tail
  | _ => exact bound

private theorem execute {Ω S U : Type} [DecidableEq U] {P : Suite} {n : Nat}
    (G : Game U Ω S (Response U P n)) (v : Nat) (ω : Ω) (w : Nat → Bool) (p : Veil.Plan U)
    (j d : Nat) (st : S) (g : Veil.Cache U P) (a : Strategy U (Response U P n))
    (slots : Finset Nat) (allowed : ∀ e ≥ d, ∀ x, (p e x).value ≠ 0 → e ∈ slots) :
    (Scan.leaks (G.execute v ω w j st (Veil.route p d g a)).log).length ≤ slots.card := by
  induction a generalizing j d st g slots with
  | stop => exact Nat.zero_le _
  | ask r next ih =>
    rw [Veil.route,Game.execute]
    apply step p d slots (allowed d le_rfl)
    apply ih
    intro e le x yes
    exact Finset.mem_erase.mpr ⟨by omega,allowed e (by omega) x yes⟩

theorem locations {Ω : Type} {P : Suite} {m n v : Nat} (D : Data (User m) Ω P n)
    (f : Transform Ω n) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    (p : Veil.Plan (User m)) (A : Veil.Player (User m) P n) (slots : Finset Nat)
    (allowed : ∀ d x, (p d x).value ≠ 0 → d ∈ slots) :
    (Scan.leaks ((D.derived f).game.run (Veil.run p A) v w ω).log).length ≤ slots.card := by
  let start := (D.derived f).game.init v ω
  exact execute (D.derived f).game v ω w p 0 0 start.1 none (A start.2) slots
    (fun d _ ↦ allowed d)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Narrow
