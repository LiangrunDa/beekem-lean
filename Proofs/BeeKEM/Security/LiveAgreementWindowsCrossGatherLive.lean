module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossGatherSafe
public import Proofs.BeeKEM.Security.PhaseTrafficScanFilteredRelay

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Gather

open SingleChallenge IdealSecret Live.Wave Live.Growing
open Live.Growing.RepeatedRecovery

variable {U Ω : Type} {P : Suite} {n m q k r : Nat} {a x : U} {xs : List U}
    {i j : Nat} {v : View} {g d : Public.Group U P}

open Wide Wide.Select Wide.Select.Timing
open Phase.Learning (Ground Replayed)
open Phase.Learning.HeldOut (Trace)
open Phase.Traffic.ScanRows.Intervals.Breaks (Truth)
open Phase.Private.Window

variable {a x : User m} {xs : List (User m)} {s : View} {t u : Trace m}

structure History (a : User m) (xs : List (User m)) (r : Nat) (t : Trace m) : Prop where
  good : (a :: xs).Nodup
  replayed : Replayed t
  truth : Truth t
  start : startLog a xs <+: t.log
  count : challengeCount t.log = xs.length+1
  window : ∀ k, BeePred t.dag k t.log ↔ 0 < k ∧ k ≤ r
  asked : ∀ y c e, Query.challenge y c e ∈ t.log → Source a xs y e
  updates : ∀ y e, Query.update y e ∈ t.log → Source a xs y e ∨ lastIndex xs < e
  joined : ∀ y b e, Query.add y b e ∈ t.log → e < startIndex xs
  received : ∀ y s, Query.compromise y s ∈ t.log → lastIndex xs ∈ s
  exposed : ∀ y ∈ a :: xs, ∃ s, Query.compromise y s ∈ t.log
  earlier : ∃ v, ∀ y i, (y,i) ∈ xs.zipIdx (startIndex xs) →
    i ∈ t.dag.past (lastIndex xs) ∧ i ∉ v ∧ t.dag.past i = v
  visible : ∀ y ∈ a :: xs, Roster.active t.dag t.log (lastIndex xs) y = true

theorem history (D : Data (User m) Ω P n) (f : Transform Ω n) (k r : Nat)
    (w : Nat → Bool) (ω : Coins Ω (Bits n)) (guess : Round.Judge (User m) P n)
    (good : (a :: xs).Nodup) :
    History a xs r (Public.visible ((D.derived f).game.run
      (Growing.play (requests a xs r) guess) k w ω)) := by
  let I := D.publicInputs ω.1
  let A := Growing.play (requests a xs r) guess
  obtain ⟨v,d,run,done⟩ := full_run I k r good
  let z := final I r d a xs
  let tr := Public.visible ((D.derived f).game.run A k w ω)
  have vis := run.derived ω.2 w D f ω.1 guess
  have seq : tr.log = log a xs r z := congrArg Transcript.log vis
  have graph : tr.dag = z.net.dag := congrArg Transcript.dag vis
  change History a xs r tr
  refine ⟨good,Replayed.derived D f A k w ω.1 ω.2,Truth.derived D f A k w ω,
    ?_,?_,?_,?_,?_,?_,?_,?_,⟨v,?_⟩,?_⟩
  · rw [seq]
    exact start_prefix
  · rw [seq]
    exact challenge_count
  · intro j
    rw [seq,graph]
    exact done.exact_window I j r good
  · rw [seq]
    exact fun _ _ _ mem ↦ (entry_mem mem).1
  · rw [seq]
    exact fun _ _ mem ↦ entry_mem mem
  · rw [seq]
    exact fun _ _ _ mem ↦ entry_mem mem
  · rw [seq]
    intro y s leak
    obtain ⟨inside,rfl⟩ : y ∈ a :: xs ∧ s = z.inbox y := entry_mem leak
    exact done.all_seen I r good inside done.last
  · rw [seq]
    intro y hy
    exact ⟨z.inbox y,List.mem_append_right _ (List.mem_map.mpr ⟨y,hy,rfl⟩)⟩
  · rw [graph]
    exact fun _ _ guest ↦ done.earlier I r guest
  intro y hy
  have act := Roster.aligned_derived D k ω w A f
  obtain ⟨net,ids⟩ := Recovery.final k D f ω w _ guess run
  have seen : lastIndex xs ∈ (D.derivedFinal f A k w ω).seen := by
    rw [ids]
    exact (Broadcast.rolled.trail I r d _).seen done.last
  apply (act.active_iff seen).mpr
  rw [net]
  exact done.active_final I r hy

namespace History

variable (h : History a xs r t)
include h

theorem concurrent {y : User m} (left : (x,i) ∈ xs.zipIdx (startIndex xs))
    (right : (y,j) ∈ xs.zipIdx (startIndex xs)) (ne : i ≠ j) :
    Concurrent t.dag i j := by
  obtain ⟨v,rows⟩ := h.earlier
  rw [Concurrent,(rows _ _ left).2.2,(rows _ _ right).2.2]
  exact ⟨ne,(rows _ _ left).2.1,(rows _ _ right).2.1⟩

theorem source (guest : (x,i) ∈ xs.zipIdx (startIndex xs)) :
    Roster.source t.dag t.log (lastIndex xs) x = some (some i) := by
  have mem : x ∈ xs := List.fst_mem_of_mem_zipIdx guest
  have ne : x ≠ a := fun eq ↦ (List.nodup_cons.mp h.good).1 (eq ▸ mem)
  obtain ⟨_,rows⟩ := h.earlier
  have row : Source a xs x i := .inl guest
  have late : Source a xs a (lastIndex xs) := .inr ⟨rfl,rfl⟩
  have pos : 0 < lastIndex xs := (Nat.succ_pos _).trans_le late.bounds.1
  have warm : Renewed t.log (t.dag.past (lastIndex xs)) x :=
    ⟨i,(rows _ _ guest).1,(Nat.succ_pos _).trans_le row.bounds.1,
      h.start.subset row.received.1,fun _ _ _ add ↦ (h.joined _ _ _ add).trans_le row.bounds.1⟩
  obtain ⟨e,_,early,up,_,tag⟩ := h.truth.source pos (h.start.subset late.received.1) ne
    (h.visible x (List.mem_cons_of_mem _ mem)) warm
  have first := (h.updates x e up).resolve_right (not_lt_of_ge (t.dag.ranked early).le)
  rw [first.unique h.good row] at tag
  exact tag

end History

end Observe.Windows.Cross.Projection.Gather

end Proofs.BeeKEM.Security.Live.Agreement
