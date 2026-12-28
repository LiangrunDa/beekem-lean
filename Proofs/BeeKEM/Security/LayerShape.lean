module

public import Proofs.BeeKEM.Security.Challenge
public import Proofs.BeeKEM.CallBound
public import Proofs.BeeKEM.Refinement

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U : Type} {P : Suite} [DecidableEq U] {t : Tree U P} {j : Nat}

def siblingAt (t : Tree U P) (u : U) (j : Nat) : Tree U P :=
  match t with
  | .node l r _ =>
    if l.key u = none then
      if j = l.depth then l else siblingAt r u j
    else
      if j = l.depth then r else siblingAt l u j
  | _ => .empty

def layerPeers (t : Tree U P) (u : U) (τ : Tape P) (j : Nat) : List P.PK :=
  Version.targets (τ.dummy (j+1)) (siblingAt t u j).resolve

theorem siblingAt_shape (ht : t.Perfect) (u : U) (hj : j < t.depth) :
    (siblingAt t u j).Perfect ∧ (siblingAt t u j).depth = j := by
  induction t with
  | node l r w il ir =>
    rw [Tree.depth] at hj
    have eq := ht.2.2
    rw [siblingAt]
    split_ifs with _ h h
    · exact ⟨ht.1, h.symm⟩
    · exact ir ht.2.1 (by omega)
    · exact ⟨ht.2.1, by omega⟩
    · exact il ht.1 (by omega)
  | _ => exact (Nat.not_lt_zero j hj).elim

theorem layerPeers_length (ht : t.Perfect) (u : U) (τ : Tape P) (hj : j < t.depth) :
    1 ≤ (layerPeers t u τ j).length ∧ (layerPeers t u τ j).length ≤ 2 ^ j := by
  obtain ⟨hs, he⟩ := siblingAt_shape ht u hj
  unfold layerPeers
  constructor
  · cases (siblingAt t u j).resolve <;> simp [Version.targets]
  · exact (Tree.target_count hs _).trans_eq (congrArg (2 ^ ·) he)

private theorem layer_step {a : Tree U P} (b : Tree U P) (ha : a.Perfect)
    (K : Keys P) (u : U) (τ : Tape P) (hj : j < a.depth + 1)
    (ih : j < a.depth →
      (a.plan K u τ).path.layers.reverse[j]? = some
        (Version.wrap (τ.key j) (K.sk (τ.key j)) (τ.key (j+1)) (K.sk (τ.key (j+1)))
          (layerPeers a u τ j) (τ.coins (j+1)))) :
    ((a.plan K u τ).extend K τ (a.depth+1) b.resolve).path.layers.reverse[j]? =
      some (Version.wrap (τ.key j) (K.sk (τ.key j)) (τ.key (j+1)) (K.sk (τ.key (j+1)))
        (Version.targets (τ.dummy (j+1)) (if j = a.depth then b else siblingAt a u j).resolve)
        (τ.coins (j+1))) := by
  by_cases eq : j = a.depth
  · subst j
    rw [Plan.outer_at _ (Tree.plan_length ha u)]
    simp [Plan.outer]
  · have lt : j < a.depth := by omega
    simp only [Plan.extend, List.reverse_cons, ite_eq_right eq]
    rw [List.getElem?_append_left (by simpa [Tree.plan_length ha] using lt)]
    exact ih lt

theorem plan_layer (ht : t.Perfect) (K : Keys P) (u : U) (τ : Tape P) (hj : j < t.depth) :
    (t.plan K u τ).path.layers.reverse[j]? = some
      (Version.wrap (τ.key j) (K.sk (τ.key j)) (τ.key (j+1)) (K.sk (τ.key (j+1)))
        (layerPeers t u τ j) (τ.coins (j+1))) := by
  induction t with
  | node l r w il ir =>
    rw [Tree.depth] at hj
    rw [Tree.plan, layerPeers, siblingAt]
    split
    · rw [ht.2.2] at hj ⊢
      exact layer_step l ht.2.1 K u τ hj (ir ht.2.1)
    · exact layer_step r ht.1 K u τ hj (il ht.1)
  | _ => exact (Nat.not_lt_zero j hj).elim

theorem plan_layer_split (ht : t.Perfect) (K : Keys P) (u : U) (τ : Tape P) (hj : j < t.depth) :
    ∃ above below, (t.plan K u τ).path.layers = above ++
      [Version.wrap (τ.key j) (K.sk (τ.key j)) (τ.key (j+1)) (K.sk (τ.key (j+1)))
        (layerPeers t u τ j) (τ.coins (j+1))] ++ below ∧
      below.length = j ∧ above.length + j + 1 = t.depth := by
  let vs := (t.plan K u τ).path.layers
  have len : vs.length = t.depth := Tree.plan_length ht u
  have he := plan_layer ht K u τ hj
  rw [List.getElem?_reverse (by rw [Tree.plan_length ht]; exact hj)] at he
  obtain ⟨hi, hv⟩ := List.getElem?_eq_some_iff.mp he
  refine ⟨vs.take (vs.length - 1 - j), vs.drop (vs.length - 1 - j + 1), ?_, ?_, ?_⟩
  · rw [← hv, List.take_append_getElem hi, List.take_append_drop]
  · rw [List.length_drop]; omega
  · rw [List.length_take]; omega

namespace Challenged

variable {tr : Transcript U} {k i n : Nat} {N : Network U P} {K : Keys P}
  {ops : Nat → Action U P} {s : View} {patch : Patch P}

theorem plan (h : Challenged tr k N K ops s i patch) :
    ∃ u τ, ops i = .update u τ ∧ patch = ((N.materialize (N.dag.past i)).plan K u τ).path := by
  obtain ⟨_, _, he⟩ := h.update
  rw [(h.honest i h.present).2] at he
  cases e : ops i with
  | update u τ =>
    rw [e, Action.send] at he
    cases he
    exact ⟨_, τ, rfl, rfl⟩
  | _ => simp [e, Action.send] at he

theorem layer_capacity (h : Challenged tr k N K ops s i patch) (budget : addCount tr.log ≤ n)
    (hj : j < patch.layers.length) : 2 ^ j ≤ n + 1 := by
  have hj' := hj.trans_le (h.length_le budget)
  have small := Nat.pow_pred_clog_lt_self 2 (show 1 < n + 2 by omega)
  exact Nat.le_of_lt_succ ((Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.le_pred_of_lt hj')).trans_lt small)

theorem layer_shape (h : Challenged tr k N K ops s i patch) (budget : addCount tr.log ≤ n)
    (hj : j < patch.layers.length) :
    let t := N.materialize (N.dag.past i)
    ∃ u τ, ops i = .update u τ ∧ patch = (t.plan K u τ).path ∧
      patch.layers.reverse[j]? = some
        (Version.wrap (τ.key j) (K.sk (τ.key j)) (τ.key (j+1)) (K.sk (τ.key (j+1)))
          (layerPeers t u τ j) (τ.coins (j+1))) ∧
      1 ≤ (layerPeers t u τ j).length ∧ (layerPeers t u τ j).length ≤ 2*n+1 := by
  have cap := h.layer_capacity budget hj
  obtain ⟨u, τ, hu, rfl⟩ := h.plan
  have ht := (materialize_fits N (N.dag.past i)).perfect
  rw [Tree.plan_length ht] at hj
  obtain ⟨pos, le⟩ := layerPeers_length ht u τ hj
  exact ⟨u, τ, hu, rfl, plan_layer ht K u τ hj, pos, le.trans (by omega)⟩

end Challenged
end Proofs.BeeKEM.Security
