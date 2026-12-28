module

public import Proofs.BeeKEM.Security.GeneralCutEnroll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Archive

open SingleChallenge IdealSecret

variable {U Ω : Type} {P : Suite} [DecidableEq U] {n : Nat}
  {a : Strategy U (Response U P n)} {b : Book U} {r : Request U} {z : Response U P n}
  {u x : U} {i ctr : Nat} {s : View} {state : State U Ω P}

namespace Book

def Valid (b : Book U) (state : State U Ω P) : Prop :=
  ∀ u ctr x, (u, ctr, x) ∈ b.delivered → ∃ i, state.index u ctr = some i ∧ i ∈ state.inbox x

omit [DecidableEq U] in
theorem delivery (mem : (u, ctr, x) ∈ (b.next r z).delivered) :
    (u, ctr, x) ∈ b.delivered ∨ r = .deliver u ctr x ∧ ∃ i, z = .inl (.delivered i) := by
  cases r with
  | deliver v j y =>
    rcases z with (_ | _ | _ | _ | i | _) | _ <;> try exact .inl mem
    rcases List.mem_cons.mp mem with he | old
    · obtain ⟨rfl, same⟩ := Prod.mk.inj he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact .inr ⟨rfl, i, rfl⟩
    · exact .inl old
  | _ => exact .inl mem

theorem Valid.known (valid : b.Valid state) (allowed : b.Allows (.compromise x))
    (asked : (u, ctr) ∈ b.requested) (idx : state.index u ctr = some i) :
    i ∈ state.inbox x := by
  rcases allowed u ctr asked with rfl | delivered
  · rcases state with ⟨_, _ | g⟩
    · contradiction
    · obtain ⟨hi, owner⟩ := Group.index_sound (g := g) idx
      exact owner ▸ g.mine i hi
  · obtain ⟨_, same, mem⟩ := valid _ _ _ delivered
    exact Option.some.inj (same.symm.trans idx) ▸ mem

end Book

variable (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
  (j : Nat) (st : Machine U Ω P)

theorem delivery_result (reply :
    (answerAt D k ω w j st (.deliver u ctr x)).reply = .inl (.delivered i)) :
    let t := (answerAt D k ω w j st (.deliver u ctr x)).state.1.1
    t.index u ctr = some i ∧ i ∈ t.inbox x := by
  rcases st with ⟨⟨⟨seed, _ | g⟩, used⟩, idx⟩
  · change Sum.inl (β := Option (Bits n)) (Reply.denied (U := U) (P := P)) = _ at reply
    cases Sum.inl.inj reply
  · let ans := (D.transition k ⟨seed, some g⟩ (.deliver u ctr x)).answer
    replace reply : ans.reply = .delivered i := Sum.inl.inj reply
    change ans.state.index u ctr = some i ∧ i ∈ ans.state.inbox x
    unfold ans at reply ⊢
    erw [Data.transition, Data.deliver] at reply ⊢
    split at reply
    · contradiction
    · rename_i e eq
      split at reply
      · rename_i ready
        obtain rfl := Reply.delivered.inj reply
        simp only [ready]
        exact ⟨eq, g.received_mem x e _⟩
      · contradiction

theorem Book.Valid.step (valid : b.Valid st.1.1) (r : Request U) :
    let ans := answerAt D k ω w j st r
    (b.next r ans.reply).Valid ans.state.1.1 := by
  intro ans u ctr x mem
  have progress := D.call_progress k ω st r (if r.cost = 0 then none else some (w j))
  rcases Book.delivery mem with old | ⟨rfl, i, he⟩
  · obtain ⟨i, idx, known⟩ := valid _ _ _ old
    exact ⟨i, progress.stable u ctr i idx, progress.inbox x known⟩
  · exact ⟨_, delivery_result D k ω w j st he⟩

theorem challenge_result
    (challenge : Query.challenge u ctr i = r.record (answerAt D k ω w j st r))
    (pos : 0 < i) : r = .challenge u ctr ∧ st.1.1.index u ctr = some i := by
  cases r with
  | challenge v t =>
    obtain ⟨rfl, rfl, rfl⟩ := Query.challenge.inj challenge
    refine ⟨rfl, ?_⟩
    have op : (answerAt D k ω w j st (.challenge u ctr)).op = (st.1.1.index u ctr).getD 0 := by
      unfold answerAt
      cases eq : w j <;> rfl
    rw [op] at pos ⊢
    change st.1.1.index u ctr = some ((st.1.1.index u ctr).getD 0)
    cases eq : st.1.1.index u ctr <;> simp [eq] at pos ⊢
  | _ => contradiction

theorem compromise_result
    (leak : Query.compromise x s = r.record (answerAt D k ω w j st r)) :
    r = .compromise x ∧ s = st.1.1.inbox x := by
  cases r with
  | compromise v =>
    obtain ⟨rfl, rfl⟩ := Query.compromise.inj leak
    exact ⟨rfl, rfl⟩
  | _ => contradiction

def Covers (b : Book U) (state : State U Ω P) (qs : List (Query U)) : Prop :=
  (b.compromised = true → ∀ u ctr i, Query.challenge u ctr i ∈ qs → 0 < i → False) ∧
  (∀ u ctr i, (u, ctr) ∈ b.requested → state.index u ctr = some i →
    ∀ x s, Query.compromise x s ∈ qs → i ∈ s) ∧ AllReceived qs

theorem covers_from (ok : Follows b a) (valid : b.Valid st.1.1) :
    Covers b st.1.1 (D.controller.source.game.execute k ω w j st a).log := by
  induction a generalizing b j st with
  | stop =>
    exact ⟨fun _ _ _ _ h ↦ by contradiction, fun _ _ _ _ _ _ _ h ↦ by contradiction,
      fun _ _ _ h ↦ by contradiction⟩
  | ask r next ih =>
    let ans := answerAt D k ω w j st r
    obtain ⟨noMore, past, later⟩ := ih ans.reply (j+r.cost) ans.state (ok.2 ans.reply)
      (valid.step D k ω w j st r)
    have progress := D.call_progress k ω st r (if r.cost = 0 then none else some (w j))
    refine ⟨?_, ?_, ?_⟩
    · intro leaked u ctr i challenge pos
      rcases List.mem_cons.mp challenge with head | tail
      · obtain ⟨rfl, _⟩ := challenge_result D k ω w j st head pos
        exact Bool.noConfusion (leaked.symm.trans ok.1)
      · exact noMore (Book.keep_compromise leaked) u ctr i tail pos
    · intro u ctr i asked idx x s leak
      rcases List.mem_cons.mp leak with head | tail
      · obtain ⟨rfl, rfl⟩ := compromise_result D k ω w j st head
        exact valid.known ok.1 asked idx
      · exact past u ctr i (Book.keep_request asked) (progress.stable _ _ _ idx) x s tail
    · intro u ctr i challenge pos x s leak
      rcases List.mem_cons.mp challenge with now | after <;>
        rcases List.mem_cons.mp leak with here | more
      · cases now.trans here.symm
      · obtain ⟨rfl, idx⟩ := challenge_result D k ω w j st now pos
        exact past u ctr i List.mem_cons_self (progress.stable _ _ _ idx) x s more
      · obtain ⟨rfl, _⟩ := compromise_result D k ω w j st here
        exact (noMore rfl u ctr i after pos).elim
      · exact later u ctr i after pos x s more

theorem Scheduled.received {A : Game.Player U (Response U P n)} (ok : Scheduled A) :
    AllReceived (D.controller.source.game.run A k w ω).log :=
  (covers_from D k ω w 0 (D.controller.source.game.init k ω).1 (ok (D.initial ω.1))
    (fun _ _ _ h ↦ by contradiction)).2.2

end Proofs.BeeKEM.Security.Live.Archive
