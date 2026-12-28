module

public import Proofs.BeeKEM.Security.LiveIntervalLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery

open Live.Wave

variable {U : Type} {P : Suite}

variable {Ω : Type} {n k p r c : Nat} {a b : U} {xs : List U} {watch : Watch}

def player (a b : U) (xs : List U) (p r : Nat) (watch : Watch) (guess : Round.Judge U P n) :=
  Growing.play (requests a b xs p r watch) guess

structure Reached (a b : U) (xs : List U) (p r : Nat) (watch : Watch) (dag : DAG)
    (qs : List (Query U)) : Prop where
  roles : (a :: b :: xs).Nodup
  shape : ∃ sa sb, qs = log a b xs p r watch sa sb ∧
    target p xs.length ∈ sa ∧ target p xs.length+1 ∈ sa ∧
    target p xs.length ∈ sb ∧ target p xs.length+1 ∈ sb
  early : ∀ j, 0 < j → j ≤ p+1 → observe p watch j = true →
    Query.update a j ∈ qs ∧ Query.compromise a (earlyView j) ∈ qs ∧
    j ∈ ctou dag qs (earlyView j)
  restored : Query.update a (p+3) ∈ qs ∧ dag.past (p+3) = Finset.Ico 1 (p+3)
  first : Query.challenge a (target p xs.length+1) (target p xs.length) ∈ qs ∧
    Query.update a (target p xs.length) ∈ qs
  second : Query.challenge b 1 (target p xs.length+1) ∈ qs ∧
    Query.update b (target p xs.length+1) ∈ qs
  parallel : Concurrent dag (target p xs.length) (target p xs.length+1)
  repaired : ∀ c, c = target p xs.length ∨ c = target p xs.length + 1 → p+3 ∈ dag.past c
  predicate : ∀ k, BeePred dag k qs ↔ 0 < k ∧ k ≤ r

theorem Reached.healed {dag : DAG} {qs : List (Query U)}
    (h : Reached a b xs p r watch dag qs) {j : Nat} (pos : 0 < j) (le : j ≤ p+1)
    (which : c = target p xs.length ∨ c = target p xs.length + 1) :
    PCS dag qs c a j := by
  exact ⟨_, h.restored.1, h.restored.2.symm ▸ Finset.mem_Ico.mpr (by omega),
    Finset.mem_insert_of_mem (h.repaired _ which)⟩

variable [DecidableEq U] {I : Public.Inputs U P} {g d : Public.Group U P}

namespace Timeline

local notation "z" => finish I a b d r
local notation "history" => log a b xs p r watch (Public.Group.inbox z a) (Public.Group.inbox z b)
local notation "e" => target p xs.length

variable (h : Timeline I a b xs p r g d)

include h

theorem safe (pos : 0 < k) (le : k ≤ r) : BeePred (z).net.dag k history := by
  intro u ctr c ask y s leak o ho
  have which : c = e ∨ c = e+1 := entries h.prepared.distinct ask
  have mem : c ∈ d.seen := which.elim
    (fun eq ↦ eq.symm ▸ h.synced.firstMem) (fun eq ↦ eq.symm ▸ h.synced.secondMem)
  rcases entries h.prepared.distinct leak with ⟨rfl, j, _, bound, _, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · right; left
    refine ⟨p+3, recovered, ?_, Finset.mem_insert_of_mem (h.healing which)⟩
    rw [h.repair_past]
    have seen := Finset.mem_Ico.mp (ctou_seen ho).1
    exact Finset.mem_Ico.mpr (by omega)
  · exact .inl ((h.synced.aWindow I r).forward (fun _ ↦ aTurns _ _ _) pos le mem ho)
  · exact .inl ((h.synced.bWindow I r).forward (fun _ ↦ bTurns _ _ _) pos le mem ho)

theorem exact_window : BeePred (z).net.dag k history ↔ 0 < k ∧ k ≤ r := by
  refine ⟨fun pred ↦ ?_, fun ok ↦ h.safe ok.1 ok.2⟩
  have window := (h.synced.aWindow I r).view
  have got : e+1 ∈ (z).inbox a := by
    rw [window]
    exact Finset.mem_union_left _ h.synced.secondMem
  have sent : IsUpdate history (e+1) := ⟨b, challenged.2⟩
  obtain ⟨o, ho, above⟩ := ctou_covers (g := (z).net.dag) got sent
  have classified := pred.classify (challengeB ..) (compromised ..).1 ho
  obtain ⟨pos, _, chain, first, last⟩ := classified.1.mp
    ((Finset.mem_insert.mp above).resolve_left classified.2.2.2)
  have enough := chain.many_after ((z).localClosed a) (ctou_seen ho).1 pos last first
  have sub : ((rotations history ((z).inbox a) a).filter (e+1 < ·)) ⊆
      Finset.Ico (e+2) (e+2+r) := by
    intro i hi
    obtain ⟨rot, gt⟩ := Finset.mem_filter.mp hi
    have inbox := (mem_rotations.mp rot).1
    rw [window] at inbox
    refine (Finset.mem_union.mp inbox).resolve_left fun hd ↦ ?_
    have lt : i < d.rank := lt_nextId hd
    rw [h.synced.next] at lt
    omega
  exact ⟨pos, by simpa using enough.trans (Finset.card_le_card sub)⟩

theorem reached (watch : Watch) :
    Reached a b xs p r watch (z).net.dag (log a b xs p r watch ((z).inbox a) ((z).inbox b)) := by
  have aw := (h.synced.aWindow I r).view
  have bw := (h.synced.bWindow I r).view
  refine ⟨h.prepared.distinct, ⟨_, _, rfl, ?_, ?_, ?_, ?_⟩, ?_, ⟨recovered, h.repair_past⟩,
    ⟨challengeA .., challenged.1⟩, ⟨challengeB .., challenged.2⟩, h.synced.concurrent I r,
    fun _ ↦ h.healing, fun _ ↦ h.exact_window⟩
  · rw [aw]; exact Finset.mem_union_left _ h.synced.firstMem
  · rw [aw]; exact Finset.mem_union_left _ h.synced.secondMem
  · rw [bw]; exact Finset.mem_union_left _ h.synced.firstMem
  · rw [bw]; exact Finset.mem_union_left _ h.synced.secondMem
  · intro j pos le exposed
    refine ⟨(early_mem pos le).1, (early_mem pos le).2 exposed, ?_⟩
    apply head_update_mem _ ⟨a, (early_mem pos le).1⟩
    refine ⟨Finset.mem_Ico.mpr (by omega), fun i hi past ↦ ?_⟩
    have upper := (Finset.mem_Ico.mp hi).2
    have lower := (z).net.dag.ranked past
    omega

end Timeline

open IdealSecret SingleChallenge

variable (D : Data U Ω P n) (f : Transform Ω n) (k p r : Nat) (watch : Watch)
    (good : (a :: b :: xs).Nodup) (w : Nat → Bool) (ω : Coins Ω (Bits n))

include good

theorem derived (guess : Round.Judge U P n) :
    let tr := (D.derived f).game.run (player a b xs p r watch guess) k w ω
    Reached a b xs p r watch tr.dag tr.log := by
  obtain ⟨_, _, h, trace⟩ := run (D.publicInputs ω.1) k p r watch good
  have eq := trace.derived ω.2 w D f ω.1 guess
  intro tr
  change Reached _ _ _ _ _ _ (Public.visible tr).dag (Public.visible tr).log
  rw [show Public.visible tr = _ from eq]
  exact h.reached watch

theorem original (guess : Round.Judge U P n) :
    let tr := D.controller.source.game.run (player a b xs p r watch guess) k w ω
    Reached a b xs p r watch tr.dag tr.log := by
  rw [← D.original]
  exact derived D Data.unchanged k p r watch good w ω guess

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery
