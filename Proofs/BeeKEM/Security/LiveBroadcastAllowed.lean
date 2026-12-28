module

public import Proofs.BeeKEM.Security.LiveBroadcastSafe

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast

open Wide Wide.Select

variable {U : Type} {P : Suite}

variable {m q p r : Nat} {a b x y : User m} {xs : List (User m)} {watch : Watch}
    {i : Wide.Slot q} {t : Transcript (User m)}

def half (m : Nat) := (m+1)/2

def options (x y : User m) (more : Nat) :
    Interval.Offsets m ((half more+1)*2) :=
  Rejoin.Options.roles x y more (fun j : Fin (half more+1) ↦ j.val)

theorem width (m : Nat) : m+2 ≤ (half m+1)*2 ∧ (half m+1)*2 ≤ m+3 := by
  unfold half
  omega

namespace Reached

local notation "us" => a :: b :: xs
local notation "e" => target p xs.length

variable (h : Reached P a b xs p r watch t.dag t.log)

include h

theorem position {k : Nat} (score : Screen.Accept k i.val (Public.visible t)) :
    ∃ u, (u,i.val+1) ∈ (us).zipIdx e := by
  obtain ⟨u, ctr, hc⟩ := score.2.1
  change Query.challenge u ctr (i.val+1) ∈ t.log at hc
  obtain ⟨_, eq, _⟩ := h.shape
  rw [eq] at hc
  exact ⟨u, (entries h.unique hc).1⟩

theorem silent (u : User m) : Query.update u (p+2) ∉ t.log := by
  intro sent
  obtain ⟨_, eq, _⟩ := h.shape
  rw [eq] at sent
  rcases entries h.unique sent with ⟨_, low⟩ | hit | high
  · omega
  · have := (List.mem_zipIdx hit).1
    unfold target at this
    omega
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
  obtain ⟨final, eq, all⟩ := h.shape
  have classify {z} (mem : z ∈ t.log) : Entries a b xs p watch final z := entries h.unique (eq ▸ mem)
  refine ⟨lo, rfl, le, h.recovery.1, ?_, ?_, ?_, ?_⟩
  · intro j lt x sent
    change j.val < p+2 at lt
    rcases classify sent with ⟨yes,_⟩ | wave | later
    · exact yes
    · have := (List.mem_zipIdx wave).1
      unfold target at this
      omega
    · unfold target at later
      omega
  · intro j _ bound x sent ne
    change j.val ≤ i.val at bound
    rcases classify sent with ⟨yes,_⟩ | wave | later
    · exact (ne yes.symm).elim
    · obtain ⟨_, seen, same⟩ := h.common
      rw [(same x _ wave).2]
      exact seen
    · omega
  · intro j _ _ x _ _ d _ y added
    exact ((classify added).1 rfl).elim
  · intro x s leak
    have order : ∀ u j l, j ∈ s → l ∈ s → Query.add u x j ∈ t.log →
        Query.update x l ∈ t.log → i.val+1 < l → j < l := by
      intro u j l _ _ added _ gt
      exact ((classify added).2.trans_le low).trans gt
    rcases classify leak with ⟨rfl, j, _, bound, _, rfl⟩ | ⟨inside, rfl⟩
    · right
      refine ⟨rfl, fun d mem _ ↦ ?_⟩
      have := (Finset.mem_Ico.mp mem).2
      change d < p+3
      omega
    · exact .inl ⟨all u _ hit x inside, order⟩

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

theorem good : Interval.Good i t := (h.allows (y := b) which (.inl rfl)).good

end Reached

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast
