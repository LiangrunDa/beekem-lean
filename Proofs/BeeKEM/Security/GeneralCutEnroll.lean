module

public import Proofs.BeeKEM.Security.GeneralCutPolicy

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Archive

open SingleChallenge IdealSecret

variable {U Ω : Type} {P : Suite} [DecidableEq U] {n : Nat}
  {a : Strategy U (Response U P n)} {b : Book U} {r : Request U}
  {u x : U} {i : Nat}
  (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
  (j : Nat) (st : Machine U Ω P)

abbrev answerAt (r : Request U) :=
  D.controller.source.game.call k ω st r (if r.cost = 0 then none else some (w j))

theorem added_before (allowed : b.Allows r)
    (add : Query.add u x i = r.record (answerAt D k ω w j st r)) :
    x ∉ b.updated ∧ (i = 0 ∨ i < (answerAt D k ω w j st r).state.1.1.rank) := by
  cases r with
  | add owner target =>
    obtain ⟨rfl, rfl, rfl⟩ := Query.add.inj add
    refine ⟨allowed, ?_⟩
    rcases st with ⟨⟨⟨seed, _ | g⟩, seen⟩, idx⟩
    · exact .inl rfl
    · let ans := (D.transition k ⟨seed, some g⟩ (.add u x)).answer
      change ans.op = 0 ∨ ans.op < ans.state.rank
      unfold ans
      erw [Data.transition, Data.issue]
      split
      · exact .inr ((Nat.lt_succ_self _).trans_eq (g.publish_rank _ _).symm)
      · exact .inl rfl
  | _ => contradiction

theorem update_after
    (up : Query.update x i = r.record (answerAt D k ω w j st r)) (pos : 0 < i) :
    st.1.1.rank ≤ i ∧ x ∈ (b.next r (answerAt D k ω w j st r).reply).updated := by
  cases r with
  | update owner =>
    obtain ⟨rfl, rfl⟩ := Query.update.inj up
    refine ⟨?_, List.mem_cons_self⟩
    rcases st with ⟨⟨⟨seed, _ | g⟩, seen⟩, idx⟩
    · exact (Nat.not_lt_zero 0 pos).elim
    · let ans := (D.transition k ⟨seed, some g⟩ (.update x)).answer
      change 0 < ans.op at pos
      change g.rank ≤ ans.op
      unfold ans at pos ⊢
      erw [Data.transition, Data.issue] at pos ⊢
      split at pos
      · rename_i yes
        rw [dite_eq_left yes]
      · exact (Nat.not_lt_zero 0 pos).elim
  | _ => contradiction

theorem enroll_from (ok : Follows b a) :
    let qs := (D.controller.source.game.execute k ω w j st a).log
    (∀ u x i, Query.add u x i ∈ qs → x ∉ b.updated) ∧
    (∀ x i, Query.update x i ∈ qs → 0 < i → st.1.1.rank ≤ i) ∧ EnrollOrder qs := by
  induction a generalizing b j st with
  | stop =>
    exact ⟨fun _ _ _ h ↦ by contradiction, fun _ _ h ↦ by contradiction,
      fun _ _ _ _ h ↦ by contradiction⟩
  | ask r next ih =>
    let ans := answerAt D k ω w j st r
    obtain ⟨adds, ups, order⟩ := ih ans.reply (j+r.cost) ans.state (ok.2 ans.reply)
    have progress := D.call_progress k ω st r (if r.cost = 0 then none else some (w j))
    refine ⟨?_, ?_, ?_⟩
    · intro u x i add
      rcases List.mem_cons.mp add with head | tail
      · exact (added_before D k ω w j st ok.1 head).1
      · exact fun old ↦ adds u x i tail (Book.keep_update old)
    · intro x i update pos
      rcases List.mem_cons.mp update with head | tail
      · exact (update_after (b := b) D k ω w j st head pos).1
      · exact progress.grows.trans (ups x i tail pos)
    · intro u x i e add update pos
      rcases List.mem_cons.mp add with newAdd | oldAdd <;>
        rcases List.mem_cons.mp update with newUpdate | oldUpdate
      · cases newAdd.trans newUpdate.symm
      · rcases (added_before D k ω w j st ok.1 newAdd).2 with rfl | lt
        · exact pos
        · exact lt.trans_le (ups x e oldUpdate pos)
      · exact (adds u x i oldAdd (update_after (b := b) D k ω w j st newUpdate pos).2).elim
      · exact order u x i e oldAdd oldUpdate pos

theorem Scheduled.enroll {A : Game.Player U (Response U P n)} (ok : Scheduled A) :
    EnrollOrder (D.controller.source.game.run A k w ω).log :=
  (enroll_from D k ω w 0 (D.controller.source.game.init k ω).1 (ok (D.initial ω.1))).2.2

end Proofs.BeeKEM.Security.Live.Archive
