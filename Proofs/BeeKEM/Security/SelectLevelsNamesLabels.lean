module

public import Proofs.BeeKEM.Security.SelectLevelsNamesReplay

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {f g : Equiv.Perm (User m)} {t r s : Transcript (User m)}
    {c j k k' : Nat} {i a : Slot q} {hh : 0 < h}

open TracePlan

def move (f : Equiv.Perm (User m)) (M : Profile m q) : Profile m q :=
  ⟨fun u ↦ M.initial (f.symm u),M.keep⟩

theorem old_addr (f : Equiv.Perm (User m)) (i : Slot q) (b : Address m q h) :
    old i (addr q h f b) ↔ old i b := by
  rcases b with _ | _ | _ <;> rfl

theorem mark (f : Equiv.Perm (User m)) (M : Profile m q) (b : Address m q h) :
    (move f M).mark (addr q h f b) = M.mark b := by
  rcases b with u | _ | _
  · exact congrArg M.initial (f.symm_apply_apply u)
  · rfl
  rfl

theorem move_contains {M N : Profile m q} (cover : Contains (move f.symm M) N) :
    Contains M (move f N) := by
  refine ⟨fun x yes ↦ ?_,cover.2⟩
  simpa only [move,Equiv.symm_symm,Equiv.apply_symm_apply] using cover.1 (f.symm x) yes

theorem labels_iff (run : Replay.RealLog q hh k t) (z : Equiv.Perm (Address m q h))
    (l : Nat) (M : Profile m q) :
    (Evidence.byLog q h l t).Valid M ↔ (Evidence.view l t z).Valid M := by
  cases run with
  | mk K e g x y w B limit room inj =>
    have sim := HeaderLog.actual (z := ⇑z) hh K e g k x y w B limit room
      (inj.comp z.symm.injective) (fun a ↦ by simp)
    rw [TracePlan.observed_iff hh K e g k x y w B limit room inj]
    exact (Evidence.valid_iff (t := Public.visible
      (Game.run (Source.game (Data.derived (generate m q h hh K e) g)) B k w (x,y))) sim).symm

theorem give {M : Profile m q} {p : Address m q h}
    (yes : ∃ b ∈ Evidence.group (addr q h f) p, old i b ∧ M.mark b = true) :
    ∃ b ∈ Evidence.group (q := q) (m := m) (h := h) id p,
      old i b ∧ (move f M).mark b = true := by
  obtain ⟨b,inGroup,earlier,selected⟩ := yes
  have eq : addr q h f b = p := (Evidence.mem_group (z := ⇑(addr q h f)) (c := b)).mp inGroup
  exact ⟨addr q h f b,Evidence.mem_group.mpr eq,
    (old_addr f i b).mpr earlier,(mark f M b).trans selected⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names
