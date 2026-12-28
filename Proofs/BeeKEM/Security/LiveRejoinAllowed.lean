module

public import Proofs.BeeKEM.Security.LiveRejoinSafe

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Rejoin

open Live.Wave Wide Wide.Select IdealSecret SingleChallenge

variable {U : Type} {P : Suite}

namespace Reached

variable {a b : U} {xs : List U} {p l r c : Nat} {watch : Watch} {dag : DAG}
    {qs : List (Query U)} (h : Reached a b xs p l r watch dag qs)

include h

theorem position {u : U} {ctr : Nat} (hc : Query.challenge u ctr c ∈ qs) :
    c = index p xs.length l ∨ c = index p xs.length l + 1 := by
  obtain ⟨_, _, rfl, _⟩ := h.shape
  exact entries h.roles hc

theorem marked {k : Nat} {t : Transcript U} (ht : t.log = qs)
    (score : Screen.Accept k c (Public.visible t)) :
    c+1 = index p xs.length l ∨ c+1 = index p xs.length l + 1 := by
  obtain ⟨u, ctr, hc⟩ := score.2.1
  change Query.challenge u ctr (c+1) ∈ t.log at hc
  exact h.position (ht ▸ hc)

end Reached

namespace Reached

variable {m q p l r : Nat} {a b : User m} {xs : List (User m)} {watch : Watch}
    {i : Wide.Slot q} {t : Transcript (User m)}
    (h : Reached a b xs p l r watch t.dag t.log)
    (which : i.val+1 = index p xs.length l ∨ i.val+1 = index p xs.length l + 1)

include h which

theorem interval :
    ∃ lo : Wide.Slot q, lo.val = p+2 ∧ Interval.Recovery t.dag t.log lo i a := by
  have le : p+2 ≤ i.val := by unfold index target at which; omega
  let lo : Wide.Slot q := ⟨p+2, le.trans_lt i.isLt⟩
  obtain ⟨sa, sb, eq, al, ar, bl, br⟩ := h.shape
  have classify {z} (mem : z ∈ t.log) : Entries a b p (index p xs.length l) watch sa sb z :=
    entries h.roles (eq ▸ mem)
  have later {x : User m} {j : Nat} (sent : Query.update x j ∈ t.log) (ne : a ≠ x) :
      index p xs.length l ≤ j :=
    (show x = a ∨ index p xs.length l ≤ j from classify sent).resolve_left (Ne.symm ne)
  refine ⟨lo, rfl, le, h.restored.1, ?_, ?_, ?_, ?_⟩
  · intro j lt x sent
    by_contra ne
    have lower := later sent (Ne.symm ne)
    change j.val < p+2 at lt
    unfold index target at lower
    omega
  · intro j _ bound x sent ne
    have lower := later sent ne
    apply h.repaired
    change j.val ≤ i.val at bound
    omega
  · intro j _ _ x _ _ d _ y added
    exact ((classify added).1 rfl).elim
  · intro x s leak
    have order : ∀ u j l, j ∈ s → l ∈ s → Query.add u x j ∈ t.log →
        Query.update x l ∈ t.log → i.val+1 < l → j < l := by
      intro u j _ _ _ added _ gt
      have lt : j < index p xs.length l := (classify added).2
      omega
    rcases classify leak with ⟨rfl, j, _, bound, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · right
      refine ⟨rfl, fun d mem _ ↦ ?_⟩
      have := (Finset.mem_Ico.mp mem).2
      change d < p+3
      omega
    · exact .inl ⟨which.elim (fun h ↦ h.symm ▸ al) (fun h ↦ h.symm ▸ ar), order⟩
    · exact .inl ⟨which.elim (fun h ↦ h.symm ▸ bl) (fun h ↦ h.symm ▸ br), order⟩

theorem allows {x y : User m} (role : a = x ∨ a = y) :
    (Interval.Offsets.pair x y (xs.length+1+2*l)).Allows i t := by
  obtain ⟨lo, val, ready⟩ := h.interval which
  apply Interval.Offsets.pair_allows ready role
  unfold index target at which
  omega

theorem two {x y : User m} (role : a = x ∨ a = y) :
    (Interval.Offsets.either x y (xs.length+1+2*l)).AllowsGap i t := by
  obtain ⟨lo, val, ready⟩ := h.interval which
  apply Interval.Offsets.either_allows ready role
  · unfold index target at which
    omega
  · obtain ⟨_, _, eq, _⟩ := h.shape
    rw [val, eq]
    exact gap_row

theorem good : Interval.Good i t :=
  (h.allows (y := b) which (.inl rfl)).good

end Reached

variable {Ω : Type} {n : Nat} [DecidableEq U] {a b : U} {xs : List U}
    (D : Data U Ω P n) (f : Transform Ω n) (k p l r : Nat) (watch : Watch)
    (good : (a :: b :: xs).Nodup) (w : Nat → Bool) (ω : Coins Ω (Bits n))

include good

theorem scored (pos : 0 < k) (le : k ≤ r) :
    let tr := (D.derived f).game.run (player a b xs p l r watch (fun _ ↦ true)) k w ω
    let e := index p xs.length l
    Screen.Accept k (e-1) tr ∧ Screen.Accept k e tr := by
  obtain ⟨_, _, _, trace⟩ := run (D.publicInputs ω.1) k p l r watch good
  intro tr e
  have eq : tr.guess = true :=
    congrArg Transcript.guess (trace.derived ω.2 w D f ω.1 (fun _ ↦ true))
  have ok := derived D f k p l r watch good w ω (fun _ ↦ true)
  have yes : Game.Accept k true tr := ⟨(ok.predicate k).mpr ⟨pos, le⟩, eq⟩
  have sub : e-1+1 = e := by unfold e index target; omega
  refine ⟨⟨yes, ⟨a, e+1, ?_⟩, a, ?_⟩, ⟨yes, ⟨b, _, ok.second.1⟩, b, ok.second.2⟩⟩
  · rw [sub]; exact ok.first.1
  · rw [sub]; exact ok.first.2

theorem scored_original (pos : 0 < k) (le : k ≤ r) :
    let tr := D.controller.source.game.run (player a b xs p l r watch (fun _ ↦ true)) k w ω
    let e := index p xs.length l
    Screen.Accept k (e-1) tr ∧ Screen.Accept k e tr := by
  rw [← D.original]
  exact scored D Data.unchanged k p l r watch good w ω pos le

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Rejoin
