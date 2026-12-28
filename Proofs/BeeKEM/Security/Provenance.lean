module

public import Proofs.BeeKEM.Security.Catalogue

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} [DecidableEq U] {P : Suite} {N : Network U P} {s all : View}
  {x : U} {t l r : Tree U P} {p : P.PK} {w : List (Version P)} {m : Patch P}

def Provenance (N : Network U P) (s : View) : Tree U P → Prop
  | .empty | .tomb _ => True
  | .leaf _ p => Registered N s p
  | .node l r w => Provenance N s l ∧ Provenance N s r ∧ ∀ v ∈ w, v ∈ broadcasts N s

namespace Provenance

theorem blank (hl : Provenance N s l) (hr : Provenance N s r) :
    Provenance N s (.node l r []) := ⟨hl, hr, by simp⟩

theorem vacant (n : Nat) : Provenance N s (Tree.vacant n) := by
  induction n with
  | zero => trivial
  | succ _ ih => exact blank ih ih

theorem grow (ht : Provenance N s t) : Provenance N s t.grow := by
  unfold Tree.grow
  split
  · exact ht
  · exact blank ht (vacant _)

theorem fill (ht : Provenance N s t) (u : U) (hp : Registered N s p) :
    Provenance N s (t.fill u p) := by
  induction t with
  | empty => exact hp
  | node a b vs ia ib =>
    rw [Tree.fill]
    split_ifs
    · exact blank ht.1 (ib ht.2.1)
    · exact blank (ia ht.1) ht.2.1
    · exact ht
  | _ => exact ht

theorem add (ht : Provenance N s t) (u : U) (hp : Registered N s p) :
    Provenance N s (t.addMember u p) := (ht.grow.fill u hp).grow

theorem remove (ht : Provenance N s t) (u : U) : Provenance N s (t.removeMember u) := by
  induction t with
  | leaf =>
    rw [Tree.removeMember]
    split
    · trivial
    · exact ht
  | node a b vs ia ib =>
    rw [Tree.removeMember]
    split
    · exact ht
    · exact blank (ia ht.1) (ib ht.2.1)
  | _ => exact ht

theorem key (ht : Provenance N s t) (hp : t.key x = some p) : Registered N s p := by
  induction t with
  | leaf u q =>
    have h : q = p := (by simpa [Tree.key] using hp : x = u ∧ q = p).2
    exact h ▸ (show Registered N s q from ht)
  | node a b vs ia ib =>
    cases h : a.key x with
    | none => exact ib ht.2.1 (by simpa [Tree.key, h] using hp)
    | some q => exact ia ht.1 (by simpa [Tree.key, h] using hp)
  | _ => contradiction

theorem install (ht : Provenance N s t) (u : U) (hp : Registered N s m.personal)
    (layers : ∀ v ∈ m.layers, v ∈ broadcasts N s) : Provenance N s (t.install u m) := by
  induction t generalizing m with
  | leaf =>
    rw [Tree.install]
    split
    · exact hp
    · exact ht
  | node a b w ia ib =>
    have sub : ∀ v ∈ m.down.layers, v ∈ broadcasts N s :=
      fun v hv ↦ layers v (List.mem_of_mem_tail hv)
    have top : ∀ v ∈ m.layers.take 1, v ∈ broadcasts N s :=
      fun v hv ↦ layers v (List.mem_of_mem_take hv)
    rw [Tree.install]
    split_ifs
    · exact ht
    · exact ⟨ht.1, ib ht.2.1 hp sub, top⟩
    · exact ⟨ia ht.1 hp sub, ht.2.1, top⟩
  | _ => exact ht

theorem mergeNode (hl : Provenance N s l) (hr : Provenance N s r)
    (old : ∀ v ∈ w, v ∈ broadcasts N s) (ds : List P.PK)
    {v : Option (Version P)} (new : ∀ a, v = some a → a ∈ broadcasts N s) :
    Provenance N s (Tree.mergeNode l r w ds v) := by
  have remain : ∀ a ∈ w.filter (fun z ↦ z.pk ∉ ds), a ∈ broadcasts N s :=
    fun a ha ↦ old a (List.mem_filter.mp ha).1
  cases v with
  | none => exact blank hl hr
  | some b =>
    have hb := new b rfl
    rw [Tree.mergeNode]
    split
    · split
      · exact ⟨hl, hr, by simpa using hb⟩
      · exact blank hl hr
    · rename_i q qs eq
      rw [eq] at remain
      refine ⟨hl, hr, fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hb
      · exact remain z hz

theorem splice (ht : Provenance N s t) (u : U) (ds : List P.PK) (hp : Registered N s m.personal)
    (layers : ∀ v ∈ m.layers, v ∈ broadcasts N s) : Provenance N s (t.splice u m ds) := by
  induction t with
  | leaf =>
    rw [Tree.splice]
    split
    · exact hp
    · exact ht
  | node a b w ia ib =>
    have new : ∀ v, m.layers.reverse[a.depth]? = some v → v ∈ broadcasts N s :=
      fun v hv ↦ layers v (List.mem_reverse.mp (List.mem_of_getElem? hv))
    simp only [Tree.splice]
    split_ifs
    · exact ht
    · exact mergeNode ht.1 (ib ht.2.1) ht.2.2 ds new
    · exact mergeNode (ia ht.1) ht.2.1 ht.2.2 ds new
  | _ => exact ht

theorem message (ht : Provenance N s t) {i : Nat} (hi : i ∈ s) :
    Provenance N s ((N.msg i).apply t) ∧ Provenance N s (Batch.applyOne t (N.msg i)) := by
  have fresh : ∀ u p, (N.msg i).fresh = some (u, p) → Registered N s p :=
    fun _ _ h ↦ registered_fresh hi h
  have layers : ∀ v ∈ (N.msg i).versions, v ∈ broadcasts N s :=
    fun _ hv ↦ mem_broadcasts.mpr ⟨i, hi, hv⟩
  cases e : N.msg i with
  | add u p =>
    have h := ht.add u (fresh u p (by rw [e]; rfl))
    refine ⟨h, ?_⟩
    rw [Batch.applyOne]
    split
    · exact h
    · exact ht
  | remove u _ => exact ⟨ht.remove u, ht.remove u⟩
  | update u path ds =>
    have hp := fresh u path.personal (by rw [e]; rfl)
    rw [e] at layers
    exact ⟨ht.install u hp layers, ht.splice u ds hp layers⟩

theorem pass (ht : Provenance N s t) {ms : List (Message U P)}
    (src : ∀ a ∈ ms, ∃ i ∈ s, N.msg i = a) : Provenance N s (Batch.pass t ms) := by
  induction ms generalizing t with
  | nil => exact ht
  | cons a ms ih =>
    obtain ⟨i, hi, rfl⟩ := src a (List.mem_cons_self ..)
    exact ih (ht.message hi).2 fun b hb ↦ src b (List.mem_cons_of_mem _ hb)

theorem reorder (ht : Provenance N s t) (xs : List U) : Provenance N s (Batch.reorder t xs) := by
  induction xs generalizing t with
  | nil => exact ht
  | cons u xs ih =>
    apply ih (t := Batch.reinsert t u)
    unfold Batch.reinsert
    split
    · exact ht
    · rename_i p hp
      exact ht.splice u [] (ht.key hp) (by simp)

theorem reblank (ht : Provenance N s t) (xs : List U) : Provenance N s (Batch.reblank t xs) := by
  induction xs generalizing t with
  | nil => exact ht
  | cons u _ ih => exact ih (ht.remove u)

theorem finish (ht : Provenance N s t) : Provenance N s (Batch.finish t) := by
  match t with
  | .node _ _ [_] => exact blank ht.1 ht.2.1
  | .leaf .. => exact blank ht (by trivial)
  | .node _ _ [] | .node _ _ (_ :: _ :: _) | .empty | .tomb _ => exact ht

theorem merge (ht : Provenance N s t) {ms : List (Message U P)}
    (src : ∀ a ∈ ms, ∃ i ∈ s, N.msg i = a) : Provenance N s (Batch.merge t ms) :=
  (((ht.pass src).reorder _).reblank _).finish

theorem direct (ht : Provenance N s t) (hp : p ∈ t.direct x) :
    Registered N s p ∨ Internal (broadcasts N s) p := by
  induction t with
  | leaf u q =>
    rw [Tree.direct] at hp
    split at hp
    · obtain rfl := List.mem_singleton.mp hp
      exact .inl ht
    · contradiction
  | node a b w ia ib =>
    rw [Tree.direct, List.mem_append] at hp
    rcases hp with hp | hp
    · obtain ⟨v, hv, he⟩ := List.mem_map.mp hp
      exact .inr ⟨v, ht.2.2 _ hv, he⟩
    · split at hp
      · exact ib ht.2.1 hp
      · exact ia ht.1 hp
  | _ => contradiction

end Provenance

theorem materialize_provenance (sub : s ⊆ all) : Provenance N all (N.materialize s) := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · have lt := N.dag.prior_lt hs
      have ht := ih _ lt (lt.1.trans sub)
      rw [Network.materialize, dite_eq_left hs]
      dsimp only
      split
      · exact (ht.message (sub (s.max'_mem hs))).1
      · apply ht.merge
        intro a ha
        obtain ⟨i, hi, eq⟩ := N.mem_payload.mp ha
        exact ⟨i, sub (N.dag.batch_sub s hi), eq⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs, Network.start]
      exact Provenance.blank (registered_creator N all) (by trivial)

theorem direct_origin (hp : p ∈ (N.materialize s).direct x) :
    Registered N s p ∨ Internal (broadcasts N s) p :=
  (materialize_provenance (N := N) (Finset.Subset.refl s)).direct hp

theorem fresh_not_retired {ops : Nat → Action U P} {i : Nat} {v : Version P}
    (fresh : Fresh N ops all) (sub : s ⊆ all) (hi : i ∈ all) (out : i ∉ s)
    (hv : v ∈ (N.msg i).versions) (x : U) : v.pk ∉ (N.materialize s).direct x := by
  intro hp
  obtain ⟨d, hd⟩ := List.mem_iff_getElem?.mp hv
  have layer : IssuedAt N ops all v.pk (.layer i d) := ⟨hi, v, hd, rfl⟩
  rcases direct_origin hp with ⟨u, n, hn, he⟩ | h
  · have person : IssuedAt N ops all v.pk (.person u n) := ⟨issued_subset N u sub hn, he⟩
    cases fresh _ _ _ layer person
  · obtain ⟨j, hj, b, hb⟩ := internal_iff.mp h
    have eq := Slot.layer.inj (fresh _ _ (.layer j b) layer ⟨sub hj, hb⟩)
    exact out (eq.1.symm ▸ hj)

end Proofs.BeeKEM.Security
