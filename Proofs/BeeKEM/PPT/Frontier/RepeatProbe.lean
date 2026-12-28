module

public import Proofs.BeeKEM.PPT.Frontier.RepeatHit
public import Proofs.BeeKEM.PPT.Frontier.RepeatDensity

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records.Digits

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open IdealSecret (Bits)

theorem affordable {P : Suite} {n M Q h : Nat} (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P M Q h) n) (k : Nat) (i : Wide.Slot Q) (A : Derived.Tagged P n M Q)
    (limit : ∀ tags, Game.QueryBound (A tags) (Q+1)) (room : Nat.clog 2 (Q+2) < h) (d : Nat)
    (cheap : ∀ (x : Draw P M Q h) y, Function.Injective (table x) →
      let t := Groups.transcript hh K e f k A x y
      Screen.Accept k i.val t → possible h k i t → price h i t ≤ d) :
    ∀ (x : Draw P M Q h) y, Function.Injective (table x) →
      let t := Groups.transcript hh K e f k A x y
      Screen.Accept k i.val t → (∃ j, probe h k i t j = true) → Lottery.Retry.Dense d (probe h k i t) := by
  intro x y inj t accepted hit
  let E := Evidence.byLog Q h k t
  have top := (hit_iff h k i t).mp hit
  have paid := cheap x y inj accepted top
  unfold Lottery.Retry.Dense
  refine le_trans ?_ (Nat.mul_le_mul_right _ paid)
  refine dense hh k i t E.optimal E.optimal_le ?_
  intro a agree
  have lim := limit (Derived.tags x)
  have admitted := Replay.Mixed.copy_ok hh K e f k i x y (fun _ ↦ false) (A (Derived.tags x))
    lim room inj (M := E.optimal) (r := a) top agree E.optimal_valid
  rw [Evidence.byLog_eq inj]
  apply (Profile.admitted_iff_valid hh _ k K e f x y (fun _ ↦ false) (A (Derived.tags x))
    lim room (.of_injective inj)).mp
  rw [← Replay.Mixed.same_eq inj]
  exact admitted

theorem price_le {M Q h : Nat} (hh : 0 < h) (k : Nat) (i : Wide.Slot Q)
    (t : Transcript (User M)) (le : t.log.length ≤ Q+1) (ok : Screen.Accept k i.val t) :
    price h i t ≤ 2^((Q-1)*length h) := by
  obtain ⟨u,c,ask⟩ := ok.2.1
  obtain ⟨v,sent⟩ := ok.2.2
  have count := Cover.count_marked i t.log u v c ask sent
  have few : (Cover.touched i t.log).card ≤ Q-1 := by omega
  have pos : 0 < length h := Nat.clog_pos (by decide) (Nat.succ_lt_succ hh)
  apply Nat.pow_le_pow_right (by decide)
  refine le_trans ?_ (Nat.mul_le_mul_right (length h) few)
  rw [← Finset.card_toLeft_add_card_toRight, Nat.add_mul]
  exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ pos) _

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records.Digits
