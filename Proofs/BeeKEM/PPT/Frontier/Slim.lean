module

public import Proofs.BeeKEM.PPT.Frontier.RangesClose
public import Proofs.BeeKEM.Security.SelectLevelsFoldShortBlind

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Slim

open Live Live.Wide Live.Wide.Select
open Levels Levels.Online

variable {M Q h k : Nat} {hh : 0 < h} {i : Wide.Slot Q} {t : Transcript (User M)}

theorem short (lo : 1 ≤ k) (low : Q ≤ 6) (run : Replay.RealLog Q hh k t)
    (hit : Screen.Accept k i.val t) :
    (Cuts.Full hh k i t ∧ RunBook.price hh k i t ≤ 7) ↔ ¬ ∃ x, Accounting.blind x i t := by
  have cost (full : Cuts.Full hh k i t) : RunBook.price hh k i t ≤ 7 := by
    have len : t.log.length ≤ Q + 1 := by
      cases run with
      | mk K e f x y w B limit _ _ => exact limit.length _ _ _ _
    calc
      _ ≤ (Scan.leaks t.log).toFinset.card := RunBook.price_snapshots full run
      _ ≤ (Scan.leaks t.log).length := List.toFinset_card_le _
      _ ≤ t.log.length := List.length_filterMap_le _ _
      _ ≤ 7 := by omega
  have budget {x : User M} {s : View} (leak : Query.compromise x s ∈ t.log) :
      Q < 5 + t.log.countP Accounting.readOnly := by
    obtain ⟨_, _, ask⟩ := hit.2.1
    have paid := Accounting.two ask leak
    omega
  rw [and_iff_left_of_imp cost, Cuts.Full, TracePlan.full_iff hh, and_iff_right (run.ready hit),
    SharedRows.free_iff, Finset.disjoint_left]
  constructor
  · rintro free ⟨x, bad⟩
    obtain ⟨s, leak, _⟩ := bad.2
    obtain ⟨chosen, shown⟩ := (Accounting.blind_iff run hit lo (budget leak) (.inl x)).mpr
      ⟨x, rfl, bad⟩
    exact free chosen shown
  intro none a chosen shown
  obtain ⟨_, _, leak, _⟩ := Exposure.mem_revealed.mp shown
  obtain ⟨x, _, bad⟩ := (Accounting.blind_iff run hit lo (budget leak) a).mp ⟨chosen, shown⟩
  exact none ⟨x, bad⟩

theorem four (lo : 1 ≤ k) (low : Q ≤ 3) (run : Replay.RealLog Q hh k t)
    (hit : Screen.Accept k i.val t) : Cuts.Full hh k i t ∧ RunBook.price hh k i t ≤ 7 := by
  apply (short lo (by omega) run hit).mpr
  rintro ⟨x, bad⟩
  have floor := (Accounting.blind_size run hit bad).2.2.2
  omega

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Slim
