module

public import Proofs.BeeKEM.Security.LiveGrowingRecoverLog

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.Recovery

open IdealSecret SingleChallenge Wide

variable {m q k r : Nat} {a b u : User m} {i : Wide.Slot q} {xs : List (User m)}
    {g : DAG} {sa sb : View} {P : Suite}

def choose (a : User m) (i : Wide.Slot q) : Select.Mask m q where
  initial x := decide (x ≠ a)
  row j := decide (j = i ∨ 2 ≤ j.val ∧ j ≤ i)

theorem active (a : User m) (i : Wide.Slot q) : (choose a i).row i = true := by
  simp [choose]

def plan (a : User m) (q : Nat) := Select.Plan.single (q := q) (choose a) (active a)

theorem selected (a : User m) (i j : Wide.Slot q) (late : 2 ≤ i.val) :
    (choose a i).row j = true ↔ 3 ≤ j.val+1 ∧ j.val+1 ≤ i.val+1 := by
  simp only [choose, decide_eq_true_eq, Fin.le_def, Fin.ext_iff]
  omega

theorem mask_safe (good : (a :: b :: xs).Nodup)
    (received : Archive.AllReceived (Growing.log a b xs r sa sb)) {ctr : Nat}
    (target : Query.challenge u ctr (i.val+1) ∈ log a b xs r sa sb) :
    (choose a i).Safe g (log a b xs r sa sb) k (i.val+1) := by
  have which := challenge good target
  have late : 2 ≤ i.val := by omega
  have orig := (logs.mp target).resolve_left (by simp)
  apply Select.Mask.Safe.of_seen
  · intro x used
    have ne : x ≠ a := of_decide_eq_true used
    apply Archive.InitialGone.received
    · intro y e added
      have earlier : e < xs.length+4 :=
        (entries good ((logs.mp added).resolve_left (by simp))).2
      omega
    · intro s leak
      exact received _ _ _ orig (Nat.succ_pos _) x s
        ((logs.mp leak).resolve_left (by simp [ne]))
  · intro x s leak j used seen _
    obtain ⟨pos, le⟩ := (selected a i j late).mp used
    refine ⟨le, received _ _ _ orig (Nat.succ_pos _) x s ?_⟩
    apply (logs.mp leak).resolve_left
    intro eq
    have same := (Query.compromise.inj eq).2
    rw [same, Finset.mem_singleton] at seen
    omega

section Actual

variable {U Ω : Type} [DecidableEq U] {n : Nat} (D : Data U Ω P n)
    (f : Transform Ω n) (A : Game.Player U (Archive.Response U P n)) (k : Nat)
    (w : Nat → Bool) (ω : Coins Ω (Bits n))

theorem sent {op : Nat} {sender : U} {τ : Tape P}
    (mem : op ∈ (D.derivedFinal f A k w ω).seen)
    (update : (D.derivedFinal f A k w ω).ops op = .update sender τ) :
    Query.update sender op ∈ ((D.derived f).game.run A k w ω).log := by
  rw [D.adapt_final] at mem update
  rw [D.adapt_run]
  apply D.publishes.rotated _ k ω w op mem sender
  rw [((D.controller.final _ k w ω).honest op mem).2, update]
  exact rfl

end Actual

end Proofs.BeeKEM.Security.Live.Growing.Recovery
