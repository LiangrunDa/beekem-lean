module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant.Delay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
open Target (Choice ViewState Required advance)

variable {P : Suite} {n m q : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {i : Choice m q} {w : ViewState (User m)}
    {a b : Strategy (User m) R} {r s : Request (User m)}

def Same (s t : Transcript (User m)) := Veil.Aligned s t ∧ Veil.Aligned t s

variable {l t : Transcript (User m)}

theorem Same.refl (t : Transcript (User m)) : Same t t :=
  let idLog : Veil.Sub t.log t.log :=
    ⟨fun _ _ ↦ Iff.rfl,fun _ _ _ h ↦ h,fun _ _ h ↦ h⟩
  ⟨⟨rfl,idLog,rfl,rfl⟩,⟨rfl,idLog,rfl,rfl⟩⟩

theorem Same.record {S Y : Type} (r : Request (User m)) (e : Answer S Y) (h : Same l t) :
    Same (l.record r e) (t.record r e) :=
  ⟨h.1.record rfl (.inl rfl),h.2.record rfl (.inl rfl)⟩

theorem Same.skip {S Y : Type} {e : Answer S Y} (h : Same l t)
    (invalid : (Delay.skip m).record e = .create 0 0) (auto : e.autoWin = false) :
    Same (l.record (Delay.skip m) e) t := by
  have left := h.1.log
  have right := h.2.log
  refine ⟨⟨h.1.dag,?_,h.1.guess,?_⟩,⟨h.2.dag,?_,h.2.guess,?_⟩⟩
  · change Veil.Sub (_ :: l.log) t.log
    rw [invalid]
    exact ⟨fun x i ↦ by simp [left.update],fun x c i h ↦ left.challenge x c i (by simpa using h),
      fun x s h ↦ left.compromise x s (by simpa using h)⟩
  · simp [Transcript.record,auto,h.1.auto]
  · change Veil.Sub t.log (_ :: l.log)
    rw [invalid]
    exact ⟨fun x i ↦ by simp [right.update],fun x c i h ↦
      List.mem_cons_of_mem _ (right.challenge x c i h),fun x s h ↦
      List.mem_cons_of_mem _ (right.compromise x s h)⟩
  simp [Transcript.record,auto,h.2.auto]

theorem Same.accept (ok : Same l t) (k : Nat) (b : Bool) :
    Game.Accept k b l ↔ Game.Accept k b t :=
  ⟨ok.2.accept,ok.1.accept⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant.Delay
