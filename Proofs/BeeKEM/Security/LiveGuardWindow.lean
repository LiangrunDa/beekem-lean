module

public import Proofs.BeeKEM.Security.LiveGuardRoll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Rollover

def turns (u : Bool) (a : Nat) : Nat → List (Query Bool)
  | 0 => []
  | m + 1 => .update u a :: turns u (a + 1) m

variable {k j : Nat}

theorem turn_mem (u : Bool) (a : Nat) (lt : j < k) :
    Query.update u (a + j) ∈ turns u a k := by
  induction k generalizing j a with
  | zero => omega
  | succ k ih =>
    cases j with
    | zero => exact List.mem_cons_self
    | succ j =>
      rw [turns, show a + (j + 1) = a + 1 + j by omega]
      exact List.mem_cons_of_mem _ (ih _ (by omega))

theorem turns_kind (u : Bool) (a : Nat) (q : Query Bool) (h : q ∈ turns u a k) :
    ∃ e, q = .update u e := by
  induction k generalizing a with
  | zero => contradiction
  | succ m ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, rfl⟩
    · exact ih _ h

theorem count_turns (u : Bool) (a k : Nat) :
    (turns u a k).countP Query.isChallenge = 0 := by
  induction k generalizing a with
  | zero => rfl
  | succ m ih => simp [turns, Query.isChallenge, ih]

variable {P : Suite} (I : Public.Inputs Bool P)

def base (k : Nat) (u : Bool) :=
  if u then (middle I k).rank else (Fork.merged I).rank

def log (k : Nat) : List (Query Bool) :=
  Fork.log ++ (turns false (base I k false) k ++ (turns true (base I k true) k ++
    [.compromise false ((finish I k).inbox false), .compromise true ((finish I k).inbox true)]))

theorem two (k : Nat) : challengeCount (log I k) = 2 := by
  rw [challengeCount, log, List.countP_append, List.countP_append, List.countP_append,
    count_turns, count_turns]
  rfl

theorem challenges {u : Bool} {a c : Nat} (hc : Query.challenge u a c ∈ log I k) :
    c ∈ Fork.seen := by
  have no (v : Bool) (b : Nat) : Query.challenge u a c ∉ turns v b k := by
    intro h
    obtain ⟨_, eq⟩ := turns_kind _ _ _ h
    contradiction
  simp [log, no, Fork.log] at hc
  rcases hc with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide

theorem compromises (k : Nat) (u : Bool) (s : View) :
    Query.compromise u s ∈ log I k ↔ s = (finish I k).inbox u := by
  have no (v : Bool) (b : Nat) : Query.compromise u s ∉ turns v b k := by
    intro h
    obtain ⟨_, eq⟩ := turns_kind _ _ _ h
    contradiction
  cases u <;> simp [log, no, Fork.log]

theorem recorded (u : Bool) (lt : j < k) :
    Query.update u (base I k u + j) ∈ log I k := by
  apply List.mem_append_right
  cases u
  · exact List.mem_append_left _ (turn_mem _ _ lt)
  · exact List.mem_append_right _ (List.mem_append_left _ (turn_mem _ _ lt))

theorem view (k : Nat) (u : Bool) : (finish I k).inbox u =
    Fork.seen ∪ Finset.Ico (base I k u) (base I k u + k) := by
  cases u
  · rw [finish, peer _ _ _ _ (by decide), middle, inbox, (Fork.converge I false).1]
    rfl
  · rw [finish, inbox]
    have hv : (middle I k).inbox true = Fork.seen :=
      (peer I false (Fork.merged I) k (by decide)).trans (Fork.converge I true).1
    rw [hv]
    rfl

theorem past (u : Bool) (lt : j < k) :
    (finish I k).net.dag.past (base I k u + j) =
      Fork.seen ∪ Finset.Ico (base I k u) (base I k u + j) := by
  cases u
  · have step := (detail I false (Fork.merged I) lt).1
    rw [(Fork.converge I false).1] at step
    exact ((old I true (middle I k) k).past _
      (issued I false (Fork.merged I) lt)).trans step
  · have step := (detail I true (middle I k) lt).1
    have hv : (middle I k).inbox true = Fork.seen :=
      (peer I false (Fork.merged I) k (by decide)).trans (Fork.converge I true).1
    rw [hv] at step
    exact step

theorem latest (pos : 0 < k) (u : Bool) (o : Nat) :
    o ∈ ctou (finish I k).net.dag (log I k) ((finish I k).inbox u) ↔
      o = base I k u + (k - 1) := by
  let e := base I k u + (k - 1)
  have last : e ∈ (finish I k).inbox u := by
    rw [view]
    exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩)
  have updated : IsUpdate (log I k) e := ⟨u, recorded I u (by omega)⟩
  have before (h : Nat) (hh : h ∈ (finish I k).inbox u) (ne : h ≠ e) :
      h ∈ (finish I k).net.dag.past e := by
    rw [view, Finset.mem_union, Finset.mem_Ico] at hh
    rw [past I u (show k - 1 < k by omega), Finset.mem_union, Finset.mem_Ico]
    exact hh.imp_right fun _ ↦ by omega
  constructor
  · rintro ⟨h, head, fresh⟩
    have eq : h = e := by_contra fun ne ↦ head.2 e last (before h head.1 ne)
    subst h
    exact (latestAt_update last updated).mp fresh
  · rintro rfl
    apply head_update_mem _ updated
    refine ⟨last, ?_⟩
    intro h hh earlier
    apply (finish I k).net.dag.not_past e
    by_cases eq : h = e
    · exact eq ▸ earlier
    · exact (finish I k).net.dag.trans (before h hh eq) earlier

theorem forward (pos : 0 < k) (u : Bool) {c o : Nat} (hc : c ∈ Fork.seen)
    (ho : o ∈ ctou (finish I k).net.dag (log I k) ((finish I k).inbox u)) :
    FSU (finish I k).net.dag k (log I k) c u o := by
  refine ⟨pos, fun i ↦ base I k u + i.val, ⟨fun i ↦ recorded I u i.isLt, ?_⟩, ?_, ?_⟩
  · intro i j lt
    rw [past I u j.isLt]
    exact Finset.mem_union_right _ (Finset.mem_Ico.mpr
      ⟨Nat.le_add_right _ _, Nat.add_lt_add_left lt _⟩)
  · rw [past I u pos]
    exact Finset.mem_union_left _ hc
  · rw [(latest I pos u o).mp ho]
    exact Finset.mem_insert_self _ _

theorem safe (pos : 0 < k) : BeePred (finish I k).net.dag k (log I k) := by
  intro a ctr c hc u s hu o ho
  obtain rfl := (compromises I k u s).mp hu
  exact .inl (forward I pos u (challenges I hc) ho)

end Proofs.BeeKEM.Security.Live.Rollover
