module

public import Proofs.BeeKEM.Network

@[expose] public section

namespace Proofs.BeeKEM

variable {U : Type} {P : Suite}

def Message.Rotates (x : U) : Message U P → Prop
  | .update y _ _ => x = y
  | _ => False

variable [DecidableEq U] {t : Tree U P} {x : U} {p : P.PK} {m : Message U P}

theorem Action.one_eq {a : Action U P} {K : Keys P} (he : a.Enabled t) (x : U) :
    (Batch.applyOne t (a.send K t)).key x = ((a.send K t).apply t).key x := by
  cases a with
  | add => simp [Batch.applyOne, Action.send, Message.apply, he.2]
  | remove => rfl
  | update => simp [Batch.applyOne, Action.send, Message.apply, Tree.key_splice, Tree.key_install]

theorem Batch.rotated (hr : m.Rotates x) (h : (applyOne t m).key x = some p) :
    m.fresh = some (x, p) := by
  cases m with
  | update u path ds =>
    have e : x = u := hr
    subst x
    rw [applyOne, Tree.key_splice] at h
    by_cases he : t.key u = none
    · simp [he] at h
    · simp_all [Message.fresh]
  | _ => contradiction

namespace Network

variable {N : Network U P} {s : View} {j n : Nat}

def Bound (N : Network U P) (s : View) (x : U) (n : Nat) : Prop :=
  n = 0 ∨ ∃ j ∈ s, n = j + 1 ∧ (N.msg j).Rotates x

def Origin (N : Network U P) (s : View) (x : U) (p : P.PK) (n : Nat) : Prop :=
  (n = 0 ∧ x = N.creator ∧ p = N.initial) ∨
    ∃ i ∈ s, n ≤ i + 1 ∧ (N.msg i).fresh = some (x, p)

omit [DecidableEq U] in
theorem Origin.mono {a b : View} (h : N.Origin a x p n) (hs : a ⊆ b) : N.Origin b x p n :=
  h.imp_right fun ⟨i, hi, he⟩ ↦ ⟨i, hs hi, he⟩

theorem pass_since {ids : List Nat} (ord : ids.Pairwise (· ≤ ·)) (hj : j ∈ ids)
    (rot : (N.msg j).Rotates x) (h : (Batch.pass t (ids.map N.msg)).key x = some p) :
    ∃ k ∈ ids, j ≤ k ∧ (N.msg k).fresh = some (x, p) := by
  induction ids generalizing t with
  | nil => contradiction
  | cons a ids ih =>
    obtain ⟨le, ord'⟩ := List.pairwise_cons.mp ord
    rcases List.mem_cons.mp hj with rfl | hj
    · rcases Batch.pass_key (t := Batch.applyOne t (N.msg j)) (ms := ids.map N.msg) h with
        he | ⟨msg, hm, hf⟩
      · exact ⟨j, by simp, le_rfl, Batch.rotated rot he⟩
      · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm
        exact ⟨k, by simp [hk], le k hk, hf⟩
    · obtain ⟨k, hk, he⟩ := ih (t := Batch.applyOne t (N.msg a)) ord' hj h
      exact ⟨k, by simp [hk], he⟩

theorem origin_fork (hf : N.dag.Fork s) (hb : N.Bound s x n)
    (hp : (N.materialize s).key x = some p)
    (ih : N.Bound (N.dag.prior s) x n → (N.materialize (N.dag.prior s)).key x = some p →
      N.Origin (N.dag.prior s) x p n) : N.Origin s x p n := by
  rw [at_fork hf] at hp
  by_cases b : N.Bound (N.dag.prior s) x n
  · rcases Batch.key_origin hp with h | ⟨m, hm, he⟩
    · exact (ih b h).mono (N.dag.prior_lt hf.1).1
    · obtain ⟨k, hk, rfl⟩ := N.mem_payload.mp hm
      refine .inr ⟨k, N.dag.batch_sub s hk, ?_, he⟩
      rcases b with rfl | ⟨j, hj, rfl, _⟩
      · exact Nat.zero_le _
      · exact Nat.succ_le_succ (N.dag.ranked (N.dag.before_batch hj hk)).le
  · rcases hb with h | ⟨j, hj, rfl, rot⟩
    · exact (b (.inl h)).elim
    have hjb : j ∈ N.dag.batch s := by
      rw [← N.dag.partition s] at hj
      exact (Finset.mem_union.mp hj).resolve_left fun h ↦ b (.inr ⟨j, h, rfl, rot⟩)
    rw [Batch.key_merge] at hp
    split at hp
    · contradiction
    · obtain ⟨k, hk, hle, he⟩ := pass_since (Finset.pairwise_sort _ (· ≤ ·))
        (Finset.mem_sort _ |>.mpr hjb) rot hp
      exact .inr ⟨k, N.dag.batch_sub s ((Finset.mem_sort _).mp hk), Nat.succ_le_succ hle, he⟩

theorem key_origin {K : Keys P} {ops : Nat → Action U P}
    (hc : N.dag.Closed s) (hh : N.Honest K ops s) (hb : N.Bound s x n)
    (hp : (N.materialize s).key x = some p) : N.Origin s x p n := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · by_cases f : ∀ i ∈ s, s ≠ N.dag.atEvent i
      · have lt := N.dag.prior_lt hs
        exact origin_fork ⟨hs, f⟩ hb hp
          (ih _ lt (N.dag.prior_closed hc) (fun i h ↦ hh i (lt.1 h)))
      · push Not at f
        obtain ⟨i, hi, he⟩ := f
        have ho : (Batch.applyOne (N.materialize (N.dag.past i)) (N.msg i)).key x = some p := by
          rw [he, at_event, (hh i hi).2] at hp
          rw [(hh i hi).2, Action.one_eq (hh i hi).1]
          exact hp
        have new (h : (N.msg i).fresh = some (x, p)) : N.Origin s x p n := by
          refine .inr ⟨i, hi, ?_, h⟩
          rcases hb with rfl | ⟨j, hj, rfl, _⟩
          · exact Nat.zero_le _
          · rw [he] at hj
            exact Nat.succ_le_succ ((Finset.mem_insert.mp hj).elim le_of_eq
              (fun h ↦ (N.dag.ranked h).le))
        rcases Batch.one_key ho with h | h
        · have lt := N.dag.past_lt hc hi
          have prev := ih _ lt (N.dag.past_closed i) (fun k hk ↦ hh k (lt.1 hk))
          by_cases b : N.Bound (N.dag.past i) x n
          · exact (prev b h).mono lt.1
          · rcases hb with h0 | ⟨j, hj, rfl, hr⟩
            · exact (b (.inl h0)).elim
            rw [he] at hj
            rcases Finset.mem_insert.mp hj with rfl | hj
            · exact new (Batch.rotated hr ho)
            · exact (b (.inr ⟨j, hj, rfl, hr⟩)).elim
        · exact new h
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs] at hp hb
      simp [Tree.createGroup, Tree.key] at hp
      exact .inl ⟨by simpa [Bound] using hb, hp.1, hp.2.symm⟩

end Network
end Proofs.BeeKEM
