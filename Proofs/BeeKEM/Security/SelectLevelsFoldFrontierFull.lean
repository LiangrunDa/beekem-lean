module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFrontierWallet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier

open Finset TracePlan Online
open Participation (blind mem_blind)

variable {m q h k : Nat} {p : 0 < h} {i : Slot q}
    {s : View} {t : Transcript (User m)} {M : Mask m q}

theorem covers (pos : 0 < k) :
    Covers M p k i t ↔ Covers M p k i (scoreLog t) ∧
      ∀ x ∈ blind t, M.initial x = false := by
  rw [Covers,Covers,(same t).required,outside pos]
  exact and_right_comm

theorem valid {F : Profile m q} (pos : 0 < k) :
    (Evidence.byLog q h k t).Valid F ↔
      (Evidence.byLog q h k (scoreLog t)).Valid F ∧
      ∀ x ∈ blind t, F.initial x = false := by
  rw [valid_iff,valid_iff (t := scoreLog t),(same t).byLog,outside pos]
  exact and_assoc.symm

theorem clear :
    (∀ x ∈ blind t, (required p i t).initial x = false) ↔ ¬ Unrotated p i t := by
  constructor
  · rintro ok ⟨b,s,leak,on,dark⟩
    exact Bool.noConfusion ((ok b (mem_blind.mpr ⟨s,leak,dark⟩)).symm.trans on)
  intro good x mem
  obtain ⟨s,leak,dark⟩ := mem_blind.mp mem
  exact Bool.eq_false_iff.mpr fun on ↦ good ⟨x,s,leak,on,dark⟩

theorem full (pos : 0 < k) :
    Cuts.Full p k i t ↔ Cuts.Full p k i (scoreLog t) ∧ ¬ Unrotated p i t := by
  rw [Cuts.Full,Cuts.Full,TracePlan.full_iff p,TracePlan.full_iff p,
    (same t).feasible,(same t).required,outside pos,← clear]
  exact and_assoc.symm

theorem no_profile (u : Unrotated p i t) (pos : 0 < k)
    {F : Profile m q} (ok : (Evidence.byLog q h k t).Valid F) : F.keep i < h :=
  lt_of_not_ge fun ge ↦ ((full pos).mp (full_of_valid ok ge)).2 u

theorem no_mask (u : Unrotated p i t) (pos : 0 < k) : ¬ Covers M p k i t := by
  intro yes
  exact u.blocks pos (yes.1.down yes.2.1 yes.2.2)

def erase (M : Mask m q) (t : Transcript (User m)) : Mask m q :=
  ⟨fun x ↦ if x ∈ blind t then false else M.initial x,M.row⟩

theorem repair (pos : 0 < k) (ok : Covers M p k i (scoreLog t)) :
    Covers (erase M t) p k i t ↔ ¬ Unrotated p i t := by
  refine ⟨fun yes u ↦ no_mask u pos yes,fun safe ↦ ?_⟩
  rw [Covers,(same t).required] at ok
  rw [Covers,outside pos]
  refine ⟨⟨ok.1.down ?_ (fun _ ↦ id),?_⟩,?_,ok.2.2⟩
  · intro x a
    by_cases mem : x ∈ blind t
    · simp [erase,mem] at a
    simpa [erase,mem] using a
  · intro x mem
    simp [erase,mem]
  intro x on
  have off : x ∉ blind t := fun mem ↦
    Bool.noConfusion (((clear.mpr safe) x mem).symm.trans on)
  simpa [erase,off] using ok.2.1 x on

theorem no_roster_cover (run : Replay.RealLog q p k t) (hit : Screen.Accept k i.val t)
    (bad : Unseen i t) {w : Nat} (pos : 0 < w) : ¬ ∃ F, Covers F p w i t := by
  rintro ⟨_,yes⟩
  exact no_mask (unrotated_of_unseen (run.roster_required hit.2.2) bad) pos yes

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier
