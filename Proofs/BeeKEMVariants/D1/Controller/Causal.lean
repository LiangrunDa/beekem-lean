module

public import Proofs.BeeKEMVariants.D1.Controller.Probe

@[expose] public section

namespace BeeKEMVariants.Dynamic.Controller
open Replay

variable {B : ℕ} {P S W A : Type} (π : Primitive P S W) (L : Program B P S W A)
    {d e : Lane B P S W} {b : Fin B} {m n : ℕ}

theorem emit_eq (f : A) (hb : d b = e b)
    (prior : ∀ a < b, (d a).1.pair.1 = (e a).1.pair.1) :
    emit π (L.role b) (L.edge b f) b d = emit π (L.role b) (L.edge b f) b e := by
  unfold emit
  rw [hb]
  apply packet_eq π rfl
  intro r a valid
  have lt : a < b := valid.elim (fun h ↦ (pointer_leaf h).2.1)
    (fun h ↦ (pointer_fork h).2.1)
  rw [prior a lt]

def PacketEqual (d e : Lane B P S W) (b : Fin B) : Prop :=
  let f := (prefixAt π L d b.val).value
  emit π (L.role b) (L.edge b f) b d = emit π (L.role b) (L.edge b f) b e

theorem prefix_probe (pack : ∀ j : Fin B, j.val < n → PacketEqual π L d e j)
    (sess : ∀ j : Fin B, j.val < n → L.role j = .session → (d j).1.word = (e j).1.word)
    (visible : ∀ q ∈ (prefixAt π L d n).exposed, ∀ j : Fin B, j.val < n →
      available L d j q = available L e j q) :
    prefixAt π L d n = prefixAt π L e n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixAt,prefixAt]
    rw [prefixAt] at visible
    split
    · rename_i h
      simp only [h,↓reduceDIte] at visible
      let i : Fin B := ⟨n,h⟩
      let prev := prefixAt π L d n
      have old := ih (fun j hj ↦ pack j (by omega)) (fun j hj ↦ sess j (by omega))
        (fun q hq j hj ↦ visible q (Finset.mem_union_left _ hq) j (by omega))
      have now : consumeAt π L d i prev.value = consumeAt π L e i prev.value := by
        have ep := pack i (Nat.lt_succ_self n)
        have w : (if L.role i = .session then some (d i).1.word else none) =
            if L.role i = .session then some (e i).1.word else none := by
          split
          · exact congrArg some (sess i (Nat.lt_succ_self n) (by assumption))
          rfl
        unfold consumeAt
        dsimp only
        change emit π (L.role i) (L.edge i prev.value) i d =
          emit π (L.role i) (L.edge i prev.value) i e at ep
        rw [← ep,← w]
        apply Probe.replay
        intro q hq
        exact visible q (Finset.mem_union_right _ hq) i (Nat.lt_succ_self n)
      rw [← old]
      exact congrArg (fun y : Result B A ↦ (⟨y.value,prev.exposed ∪ y.exposed⟩ : Result B A)) now
    rename_i h
    simp only [h,↓reduceDIte] at visible
    exact ih (fun j hj ↦ pack j (by omega)) (fun j hj ↦ sess j (by omega))
      (fun q hq j hj ↦ visible q hq j (by omega))

theorem prior (h : ∀ b : Fin B, b.val < n → d b = e b) :
    prefixAt π L d n = prefixAt π L e n := by
  apply prefix_probe
  · intro j hj
    apply emit_eq π L _ (h j hj)
    intro a ha
    rw [h a (lt_trans (show a.val < j.val from ha) hj)]
  · intro j hj _
    rw [h j hj]
  intro q _ j hj
  unfold available
  split
  · rename_i hq
    rw [h q ((Fin.le_def.mp hq.1).trans_lt hj)]
  rfl

theorem kept (b : Fin B) (s : Rule) (x : Coins B (Material P S W)) :
    prefixAt π L (start d b s x) b.val = prefixAt π L d b.val :=
  prior π L fun _ hi ↦ keep b d s x hi

def tree : Tree B (Material P S W) where
  edge r b d := L.edge b (prefixAt π L d b.val).value r
  fixed := fun _ b d s x ↦ by rw [kept π L b s x]

theorem ordered : Ordered (tree π L) :=
  ⟨fun _ _ _ _ eq ↦ (pointer_leaf eq).2.1,fun _ _ _ _ eq ↦ (pointer_fork eq).2.1⟩

theorem tree_agree (h : ∀ i ≤ n, prefixAt π L d i = prefixAt π L e i)
    (hb : b.val ≤ n) : Agree (tree π L) d e b := by
  intro a ha r
  exact congrArg (fun s : Result B A ↦ L.edge a s.value r)
    (h a.val ((Fin.le_def.mp ha).trans hb))

theorem exposed_subset (h : m ≤ n) :
    (prefixAt π L d m).exposed ⊆ (prefixAt π L d n).exposed := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih =>
    rw [prefixAt]
    split
    · exact fun _ e ↦ Finset.mem_union_left _ (ih e)
    exact ih

end BeeKEMVariants.Dynamic.Controller
