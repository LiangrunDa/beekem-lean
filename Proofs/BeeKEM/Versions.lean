module

public import Proofs.BeeKEM.Protocol

@[expose] public section

namespace Proofs.BeeKEM

variable {U : Type} {P : Suite} {K : Keys P}

namespace Version

def recipients (v : Version P) : List P.PK := v.focus :: v.boxes.map Prod.fst

def Sound (K : Keys P) (v : Version P) : Prop :=
  ∀ p ∈ v.recipients, v.unlock p (K.sk p) = some (K.sk v.pk)

@[simp] theorem targets_twice (d : P.PK) (qs : List P.PK) :
    targets d (targets d qs) = targets d qs := by
  cases qs <;> simp [targets]

theorem sound_wrap (K : Keys P) (a b d : P.PK) (qs : List P.PK) (r : P.PK → P.Coins)
    (ok : ∀ e ∈ trials (P := P) (K.sk a) (K.sk b) (targets d qs) r, e.ok) :
    (wrap a (K.sk a) b (K.sk b) (targets d qs) r).Sound K := by
  intro p hp
  have h : p = a ∨ p ∈ targets d qs := by
    simpa [recipients, wrap, Function.comp_def] using hp
  change _ = some (K.sk b)
  simpa using unlock_wrap K a b d (targets d qs) r (by simpa using ok) p h

end Version

def Patch.Sound (K : Keys P) (m : Patch P) : Prop := ∀ v ∈ m.layers, v.Sound K

theorem Plan.sound_extend {m : Plan P} {τ : Tape P} {n : Nat} {ps : List P.PK}
    (hm : m.path.Sound K) (ok : (m.extend K τ n ps).Ok) :
    (m.extend K τ n ps).path.Sound K := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl | h
  · exact Version.sound_wrap K _ _ _ _ _ fun e he ↦ ok e (List.mem_append_left _ he)
  · exact hm v h

variable [DecidableEq U]

theorem Tree.plan_sound {t : Tree U P} {u : U} {τ : Tape P} (ok : (t.plan K u τ).Ok) :
    (t.plan K u τ).path.Sound K := by
  induction t with
  | node l r w il ir =>
    rw [plan] at ok ⊢
    split at ok
    · rename_i h
      rw [ite_eq_left h]
      exact Plan.sound_extend (ir (Plan.ok_below ok)) ok
    · rename_i h
      rw [ite_eq_right h]
      exact Plan.sound_extend (il (Plan.ok_below ok)) ok
  | _ => simp [plan, Patch.Sound]

def Message.Sound (K : Keys P) : Message U P → Prop
  | .update _ m _ => m.Sound K
  | _ => True

theorem Action.send_sound {a : Action U P} {t : Tree U P} (ho : a.Ok K t) :
    (a.send K t).Sound K := by
  cases a with
  | update => exact Tree.plan_sound ho
  | _ => trivial

namespace Tree

variable {l r t : Tree U P}

def mergeNode (l r : Tree U P) (old : List (Version P)) (retired : List P.PK)
    (fresh : Option (Version P)) : Tree U P :=
  match fresh with
  | none => .node l r []
  | some v =>
    match old.filter (fun w ↦ w.pk ∉ retired) with
    | [] =>
      if (l.resolve ++ r.resolve).all (fun p ↦ p ∈ v.recipients) then .node l r [v]
      else .node l r []
    | w :: ws => .node l r (v :: w :: ws)

omit [DecidableEq U] in
theorem mergeNode_shape (l r : Tree U P) (old : List (Version P)) (ds : List P.PK)
    (v : Option (Version P)) : ∃ vs, mergeNode l r old ds v = .node l r vs := by
  unfold mergeNode
  split
  · exact ⟨_, rfl⟩
  · split
    · split <;> exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

@[simp] theorem key_mergeNode (l r : Tree U P) (old : List (Version P)) (ds : List P.PK)
    (v : Option (Version P)) (x : U) :
    (mergeNode l r old ds v).key x = (l.key x).or (r.key x) := by
  obtain ⟨_, h⟩ := mergeNode_shape l r old ds v
  rw [h, key]

omit [DecidableEq U] in
@[simp] theorem depth_mergeNode (l r : Tree U P) (old : List (Version P)) (ds : List P.PK)
    (v : Option (Version P)) : (mergeNode l r old ds v).depth = l.depth + 1 := by
  obtain ⟨_, h⟩ := mergeNode_shape l r old ds v
  rw [h, depth]

omit [DecidableEq U] in
theorem valid_mergeNode (hl : l.Valid K) (hr : r.Valid K) (old : List (Version P))
    (ds : List P.PK) {v : Option (Version P)} (hs : ∀ a, v = some a → a.Sound K) :
    (mergeNode l r old ds v).Valid K := by
  unfold mergeNode
  split
  · exact valid_blank hl hr
  · rename_i a
    split
    · split
      · rename_i cover
        refine ⟨hl, hr, ?_⟩
        intro b hb p hp
        cases hb
        exact hs a rfl p (by simpa using List.all_eq_true.mp cover p hp)
      · exact valid_blank hl hr
    · exact valid_conflict hl hr _ _

def splice (u : U) (m : Patch P) (ds : List P.PK) : Tree U P → Tree U P
  | .leaf a p => if u = a then .leaf a m.personal else .leaf a p
  | .node l r w =>
    let fresh := m.layers.reverse[l.depth]?
    if l.key u = none then
      if r.key u = none then .node l r w
      else mergeNode l (r.splice u m ds) w ds fresh
    else mergeNode (l.splice u m ds) r w ds fresh
  | x => x

theorem key_splice (t : Tree U P) (u x : U) (m : Patch P) (ds : List P.PK) :
    (t.splice u m ds).key x =
      if x = u ∧ t.key u ≠ none then some m.personal else t.key x := by
  induction t with
  | leaf a p => rw [splice]; split_ifs <;> simp_all [key]
  | node a b vs ia ib =>
    rw [splice]
    by_cases h : x = u
    · subst x
      cases hl : a.key u <;> cases hr : b.key u <;> simp [key, hl, hr, ia, ib]
    · split_ifs <;> simp_all [key]
  | _ => simp [splice, key]

@[simp] theorem key_splice_none (t : Tree U P) (u x : U) (m : Patch P) (ds : List P.PK) :
    (t.splice u m ds).key x = none ↔ t.key x = none := by
  rw [key_splice]
  split <;> simp_all

@[simp] theorem depth_splice (t : Tree U P) (u : U) (m : Patch P) (ds : List P.PK) :
    (t.splice u m ds).depth = t.depth := by
  induction t with
  | leaf => rw [splice]; split <;> rfl
  | node l r w il ir => simp only [splice]; split_ifs <;> simp [depth, il]
  | _ => rfl

theorem wellFormed_mergeNode (hl : l.WellFormed K) (hr : r.WellFormed K)
    (hd : l.depth = r.depth) (hu : l.Apart r) (old : List (Version P)) (ds : List P.PK)
    {v : Option (Version P)} (hs : ∀ a, v = some a → a.Sound K) :
    (mergeNode l r old ds v).WellFormed K := by
  refine ⟨valid_mergeNode hl.valid hr.valid old ds hs, ?_, ?_⟩
  · obtain ⟨_, h⟩ := mergeNode_shape l r old ds v
    rw [h]
    exact ⟨hl.perfect, hr.perfect, hd⟩
  · obtain ⟨_, h⟩ := mergeNode_shape l r old ds v
    rw [h]
    exact ⟨hl.unique, hr.unique, hu⟩

theorem wellFormed_splice (ht : t.WellFormed K) (u : U) {m : Patch P} (hm : m.Sound K)
    (ds : List P.PK) : (t.splice u m ds).WellFormed K := by
  induction t with
  | leaf => rw [splice]; split <;> exact ⟨by trivial, by trivial, by trivial⟩
  | node l r w il ir =>
    have hl : l.WellFormed K := ⟨ht.valid.1, ht.perfect.1, ht.unique.1⟩
    have hr : r.WellFormed K := ⟨ht.valid.2.1, ht.perfect.2.1, ht.unique.2.1⟩
    have hs : ∀ a, m.layers.reverse[l.depth]? = some a → a.Sound K :=
      fun a h ↦ hm a (List.mem_reverse.mp (List.mem_of_getElem? h))
    simp only [splice]
    split_ifs
    · exact ht
    · exact wellFormed_mergeNode hl (ir hr) (by simpa using ht.perfect.2.2)
        (by simpa [Apart] using ht.unique.2.2) _ _ hs
    · exact wellFormed_mergeNode (il hl) hr (by simpa using ht.perfect.2.2)
        (by simpa [Apart] using ht.unique.2.2) _ _ hs
  | _ => exact ht

end Tree
end Proofs.BeeKEM
