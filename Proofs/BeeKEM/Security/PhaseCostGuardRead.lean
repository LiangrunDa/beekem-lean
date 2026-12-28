module

public import Proofs.BeeKEM.Security.PhaseCostGuardStage
public import Proofs.BeeKEM.Security.PhaseBitsWindow
public import Proofs.BeeKEM.Security.LiveSelectiveReads

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Guard

open Cost (Tick)
open Wide.Select.Meter (Actor)

open IdealSecret

variable {U : Type} {P : Suite} {n d j lo hi : Nat}
    {a : Play U P n} {A : Player U P n} {use : U → Nat → Prop} {fee : Nat → Nat}

theorem prune_reads (ok : Public.ReadsOnly use a) :
    Public.ReadsOnly use ((shape U P n).prune a) := by
  induction a with
  | stop b => trivial
  | ask r next ih =>
    rw [Rule.prune]
    constructor
    · intro u c eq outside z w
      subst r
      exact congrArg (shape U P n).prune (ok.1 u c rfl outside z w)
    · intro y
      dsimp only
      split
      · exact ih y (ok.2 y)
      · trivial

theorem reads (ok : Public.Reads use A) : Public.Reads use ((shape U P n).filter A) := by
  intro y
  unfold Rule.filter
  split
  · exact prune_reads (ok y)
  · trivial

theorem prune_window (ok : WindowCost lo hi a j d) :
    WindowCost lo hi ((shape U P n).prune a) j d := by
  induction a generalizing j d with
  | stop b => trivial
  | ask r next ih =>
    rw [Rule.prune]
    intro y
    obtain ⟨b,le,see,more⟩ := ok y
    refine ⟨b,le,?_,?_⟩
    · intro u c z eq answer low high
      subst r
      obtain ⟨s,weight,same⟩ := see u c z rfl answer low high
      exact ⟨s,weight,fun w h ↦ congrArg (shape U P n).prune (same w h)⟩
    · dsimp only
      split
      · exact ih y more
      · trivial

theorem window (ok : ReadsWindow A lo hi d) :
    ReadsWindow ((shape U P n).filter A) lo hi d := by
  intro y
  unfold Rule.filter
  split
  · exact prune_window (ok y)
  · trivial

theorem prune_indexed (ok : Indexed fee lo hi a j) :
    Indexed fee lo hi ((shape U P n).prune a) j := by
  induction a generalizing j with
  | stop b => trivial
  | ask r next ih =>
    rw [Rule.prune]
    constructor
    · intro u c z eq low high
      subst r
      obtain ⟨s,weight,same⟩ := ok.1 u c z rfl low high
      exact ⟨s,weight,fun w h ↦ congrArg (shape U P n).prune (same w h)⟩
    · intro y
      dsimp only
      split
      · exact ih y (ok.2 y)
      · trivial

theorem indexed (ok : ReadsIndexed A lo hi fee) :
    ReadsIndexed ((shape U P n).filter A) lo hi fee := by
  intro y
  unfold Rule.filter
  split
  · exact prune_indexed (ok y)
  · trivial

theorem prune_each (ok : Each d a) : Each d ((shape U P n).prune a) := by
  induction a with
  | stop b => trivial
  | ask r next ih =>
    rw [Rule.prune]
    constructor
    · intro u c z eq
      subst r
      obtain ⟨s,weight,same⟩ := ok.1 u c z rfl
      exact ⟨s,weight,fun w h ↦ congrArg (shape U P n).prune (same w h)⟩
    · intro y
      dsimp only
      split
      · exact ih y (ok.2 y)
      · trivial

theorem each (ok : ReadsEach A d) : ReadsEach ((shape U P n).filter A) d := by
  intro y
  unfold Rule.filter
  split
  · exact prune_each (ok y)
  · trivial

theorem stage_reads [DecidableEq U] {Q N k : Nat} {J : Partition Q N} {z : Seed n N Q}
    (ok : Public.Reads use (Phase.stage J k z A)) :
    Public.Reads use (Phase.stage J k z ((shape U P n).filter A)) := by
  rw [stage]
  exact reads ok

end Proofs.BeeKEM.Security.Live.Phase.Guard
