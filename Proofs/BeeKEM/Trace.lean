module

public import Proofs.BeeKEM.Protocol

@[expose] public section

namespace Proofs.BeeKEM

variable {U : Type} [DecidableEq U] {P : Suite}

def replay (t : Tree U P) (ms : List (Message U P)) : Tree U P :=
  ms.foldl Message.apply t

def init (creator : U) (pk : P.PK) (ms : List (Message U P)) : Tree U P :=
  replay (Tree.createGroup creator pk) ms

def Access (K : Keys P) (t : Tree U P) (x : U) (s : P.SK) : Prop :=
  ∃ p, t.key x = some p ∧ t.decryptSecret x (K.sk p) = some s

namespace Trace

def run (K : Keys P) (t : Tree U P) (as : List (Action U P)) : Tree U P :=
  as.foldl (Action.next K) t

def legal (K : Keys P) (t : Tree U P) : List (Action U P) → Prop
  | [] => True
  | a :: as => a.Enabled t ∧ legal K (a.next K t) as

def messages (K : Keys P) (t : Tree U P) : List (Action U P) → List (Message U P)
  | [] => []
  | a :: as => a.send K t :: messages K (a.next K t) as

def trials (K : Keys P) (t : Tree U P) : List (Action U P) → List (Trial P)
  | [] => []
  | a :: as => a.checks K t ++ trials K (a.next K t) as

def ok (K : Keys P) (t : Tree U P) (as : List (Action U P)) : Prop :=
  ∀ e ∈ trials K t as, e.ok

variable {K : Keys P} {t : Tree U P} {as bs : List (Action U P)} {x : U}

theorem run_append (K : Keys P) (t : Tree U P) (as bs : List (Action U P)) :
    run K t (as ++ bs) = run K (run K t as) bs := List.foldl_append

theorem legal_append :
    legal K t (as ++ bs) ↔ legal K t as ∧ legal K (run K t as) bs := by
  induction as generalizing t <;> simp_all [legal, run, and_assoc]

theorem trials_append :
    trials K t (as ++ bs) = trials K t as ++ trials K (run K t as) bs := by
  induction as generalizing t <;> simp_all [trials, run]

theorem ok_append : ok K t (as ++ bs) ↔ ok K t as ∧ ok K (run K t as) bs := by
  simp [ok, trials_append, or_imp, forall_and]

theorem replay_messages (K : Keys P) (t : Tree U P) (as : List (Action U P)) :
    replay t (messages K t as) = run K t as := by
  induction as generalizing t <;> simp_all [messages, replay, run, Action.apply_send]

theorem wellFormed (ht : t.WellFormed K) (hl : legal K t as) (ho : ok K t as) :
    (run K t as).WellFormed K := by
  induction as generalizing t with
  | nil => exact ht
  | cons a as ih =>
    exact ih (Action.next_wellFormed ht hl.1 (fun e he ↦ ho e (List.mem_append_left _ he)))
      hl.2 (fun e he ↦ ho e (List.mem_append_right _ he))

theorem stays (hx : t.Member x) (hl : legal K t as) (keep : ∀ a ∈ as, ¬ a.Removes x) :
    (run K t as).Member x := by
  induction as generalizing t with
  | nil => exact hx
  | cons a as ih =>
    exact ih ((Action.membership hl.1 x).mpr ⟨.inl hx, keep a (by simp)⟩) hl.2
      (fun b hb ↦ keep b (List.mem_cons_of_mem _ hb))

theorem out (hx : ¬ t.Member x) (hl : legal K t as) (skip : ∀ a ∈ as, ¬ a.Adds x) :
    ¬ (run K t as).Member x := by
  induction as generalizing t with
  | nil => exact hx
  | cons a as ih =>
    exact ih (fun h ↦ ((Action.membership hl.1 x).mp h).1.elim hx (skip a (by simp))) hl.2
      (fun b hb ↦ skip b (List.mem_cons_of_mem _ hb))

theorem until_removed (ht : t.WellFormed K) (hx : t.Member x) (hl : legal K t as)
    (ho : ok K t as) (keep : ∀ a ∈ as, ¬ a.Removes x) {s : P.SK}
    (hs : (run K t as).secret K = some s) : Access K (run K t as) x s := by
  obtain ⟨p, hp⟩ := stays hx hl keep
  exact ⟨p, hp, (Tree.decrypt_correct (wellFormed ht hl ho).valid hp).trans hs⟩

theorem create_correct {creator : U} {pk : P.PK} (hl : legal K (.createGroup creator pk) as)
    (ho : ok K (.createGroup creator pk) as) (keep : ∀ a ∈ as, ¬ a.Removes creator)
    {s : P.SK} (hs : (run K (.createGroup creator pk) as).secret K = some s) :
    Access K (run K (.createGroup creator pk) as) creator s :=
  until_removed (Tree.wellFormed_create _ _) ⟨pk, by simp [Tree.createGroup, Tree.key]⟩
    hl ho keep hs

theorem add_init_correct {creator u : U} {pk p : P.PK}
    (hl : legal K (.createGroup creator pk) (as ++ .add u x p :: bs))
    (ho : ok K (.createGroup creator pk) (as ++ .add u x p :: bs))
    (keep : ∀ a ∈ bs, ¬ a.Removes x) {s : P.SK}
    (hs : (run K (.createGroup creator pk) (as ++ .add u x p :: bs)).secret K = some s) :
    Access K (init creator pk (messages K (.createGroup creator pk) (as ++ .add u x p :: bs)))
      x s := by
  rw [init, replay_messages, run_append]
  rw [run_append] at hs
  obtain ⟨h₁, h₂⟩ := legal_append.mp hl
  obtain ⟨o₁, o₂⟩ := ok_append.mp ho
  have ht := wellFormed (Tree.wellFormed_create _ _) h₁ o₁
  exact until_removed (ht.add h₂.1.2 p) ⟨p, by rw [Tree.key_add _ _ _ _ h₂.1.2]; simp⟩
    h₂.2 (as := bs) o₂ keep hs

theorem remove_correct {u : U} (hl : legal K t (.remove u x :: bs))
    (skip : ∀ a ∈ bs, ¬ a.Adds x) :
    let t' := run K t (.remove u x :: bs)
    ¬ t'.Member x ∧ ∀ old : P.SK, t'.decryptSecret x old = none := by
  have hx : ¬ (t.removeMember x).Member x := by simp [Tree.Member, Tree.key_remove]
  have gone : ¬ (run K t (.remove u x :: bs)).Member x :=
    out (t := t.removeMember x) (as := bs) hx hl.2 skip
  refine ⟨gone, fun old ↦ Tree.decrypt_absent ?_ old⟩
  exact Option.eq_none_iff_forall_not_mem.mpr fun p hp ↦ gone ⟨p, hp⟩

theorem update_replay_correct {u : U} {τ : Tape P} (ht : t.WellFormed K)
    (hl : legal K t (as ++ [.update u τ])) (ho : ok K t (as ++ [.update u τ])) :
    let before := run K t as
    let after := replay t (messages K t (as ++ [.update u τ]))
    after.root = some (τ.key before.depth) ∧
    ∀ y, before.Member y → Access K after y (K.sk (τ.key before.depth)) := by
  rw [replay_messages, run_append]
  obtain ⟨hl₁, hl₂⟩ := legal_append.mp hl
  obtain ⟨ho₁, ho₂⟩ := ok_append.mp ho
  have hu : (run K t as).Member u := hl₂.1
  have hw := wellFormed (wellFormed ht hl₁ ho₁) hl₂ ho₂
  refine ⟨Tree.root_update hu, fun y hy ↦ ?_⟩
  obtain ⟨p, hp⟩ := (Action.membership (K := K) hl₂.1 y).mpr ⟨.inl hy, by simp [Action.Removes]⟩
  exact ⟨p, hp, (Tree.decrypt_correct hw.valid hp).trans (Action.secret_next hl₂.1)⟩

end Trace
end Proofs.BeeKEM
