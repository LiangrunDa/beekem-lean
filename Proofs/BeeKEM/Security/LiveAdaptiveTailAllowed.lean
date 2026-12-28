module

public import Proofs.BeeKEM.Security.LiveAdaptiveTailLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Individual

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

open Wide Wide.Select

namespace Valid

variable {m q p : Nat} {a b x y : User m} {xs : List (User m)} {watch : Watch}
    {i : Wide.Slot q} {t : Transcript (User m)}
    (h : Valid a b xs p watch t)

local notation "us" => a :: b :: xs
local notation "e" => target p xs.length

include h

theorem position {k : Nat} (score : Screen.Accept k i.val (Public.visible t)) :
    ∃ u, (u,i.val+1) ∈ (us).zipIdx e := by
  obtain ⟨u, ctr, hc⟩ := score.2.1
  exact ⟨u, h.classify (.challenge u ctr (i.val+1)) hc⟩

theorem silent (u : User m) : Query.update u (p+2) ∉ t.log := by
  intro sent
  rcases h.classify _ sent with ⟨_, low⟩ | hit | zero | high
  · omega
  · have := (List.mem_zipIdx hit).1
    unfold target at this
    omega
  · omega
  · unfold target at high
    omega

variable (which : ∃ u : User m, (u,i.val+1) ∈ (a :: b :: xs).zipIdx (target p xs.length))
include which

theorem interval :
    ∃ lo : Wide.Slot q, lo.val = p+2 ∧ Interval.Recovery t.dag t.log lo i a := by
  obtain ⟨u, hit⟩ := which
  obtain ⟨low, high, _⟩ := List.mem_zipIdx hit
  have le : p+2 ≤ i.val := by unfold target at low; omega
  let lo : Wide.Slot q := ⟨p+2, le.trans_lt i.isLt⟩
  refine ⟨lo, rfl, le, h.recovery, ?_, ?_, ?_, ?_⟩
  · intro j lt x sent
    change j.val < p+2 at lt
    rcases h.classify _ sent with ⟨yes, _⟩ | wave | zero | later
    · exact yes
    · have := (List.mem_zipIdx wave).1
      unfold target at this
      omega
    · omega
    · unfold target at later
      omega
  · intro j _ bound x sent ne
    change j.val ≤ i.val at bound
    rcases h.classify _ sent with ⟨yes, _⟩ | wave | zero | later
    · exact (ne yes.symm).elim
    · exact h.past _ _ wave
    · omega
    · omega
  · intro j _ _ x _ _ d _ y added
    exact ((h.classify _ added).1 rfl).elim
  · intro x s leak
    have order : ∀ u j l, j ∈ s → l ∈ s → Query.add u x j ∈ t.log →
        Query.update x l ∈ t.log → i.val+1 < l → j < l := by
      intro u j l _ _ added _ gt
      exact ((h.classify _ added).2.trans_le low).trans gt
    rcases h.classify _ leak with ⟨rfl, j, _, bound, _, rfl⟩ | seen
    · right
      refine ⟨rfl, fun d mem _ ↦ ?_⟩
      have := (Finset.mem_Ico.mp mem).2
      change d < p+3
      omega
    · exact .inl ⟨seen _ _ hit, order⟩

theorem allows (role : a = x ∨ a = y) : (options x y xs.length).AllowsGap i t := by
  obtain ⟨lo, val, ready⟩ := h.interval which
  obtain ⟨u, hit⟩ := which
  obtain ⟨low, high, _⟩ := List.mem_zipIdx hit
  let j := i.val + 1 - e
  have lt : j < xs.length+2 := by
    rw [List.length_cons, List.length_cons] at high
    unfold j
    omega
  let box : Fin (half xs.length+1) := ⟨j/2, by unfold half; omega⟩
  refine Rejoin.Options.combined (T := fun j : Fin (half xs.length + 1) ↦
    Interval.Offsets.either x y (xs.length + 1 + 2*j.val)) (j := box) ?_
  apply Interval.Offsets.either_allows ready role
  · change lo.val + (xs.length+1+2*(j/2)) = i.val ∨
      lo.val + (xs.length+1+2*(j/2)+1) = i.val
    unfold j
    unfold target at low ⊢
    omega
  · rw [val]; exact h.silent

omit which in
theorem covers {k : Nat} (role : a = x ∨ a = y) (score : Screen.Accept k i.val (Public.visible t)) :
    (options x y xs.length).AllowsGap i t :=
  h.allows (h.position score) role

end Valid

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Individual
