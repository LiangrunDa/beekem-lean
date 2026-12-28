module

public import Proofs.BeeKEM.Security.WideCorrectDraw
public import Proofs.BeeKEM.Security.LayerShape

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Correct

variable {U : Type} {P : Suite} {K : Keys P} {τ : Tape P}
  {m q h : Nat} {x : Draw P m q h}

def trial (K : Keys P) (τ : Tape P) (j : Nat) (p : P.PK) : Trial P :=
  ⟨P.share p (K.sk (τ.key j)), K.sk (τ.key (j+1)), τ.coins (j+1) p⟩

private theorem extend_ok [DecidableEq U] {b : Tree U P} {u : U} {j : Nat}
    {ps : List P.PK} (eq : j = b.depth) (sub : (b.plan K u τ).Ok)
    (top : ∀ p ∈ Version.targets (τ.dummy (j+1)) ps, (trial K τ j p).ok) :
    ((b.plan K u τ).extend K τ (j+1) ps).Ok := by
  intro c hc
  rcases List.mem_append.mp hc with fresh | old
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp fresh
    simp only [Tree.plan_top, ← eq]
    exact top p hp
  · exact sub c old

theorem plan_ok [DecidableEq U] {t : Tree U P} {u : U} (perfect : t.Perfect)
    (ok : ∀ j < t.depth, ∀ p ∈ layerPeers t u τ j, (trial K τ j p).ok) :
    (t.plan K u τ).Ok := by
  induction t with
  | node l r w il ir =>
    rw [Tree.depth] at ok
    have top := ok l.depth (Nat.lt_succ_self _)
    have eq := perfect.2.2
    rw [Tree.plan]
    split
    · rename_i missing
      apply extend_ok eq _ (by simpa [layerPeers, siblingAt, missing] using top)
      apply ir perfect.2.1
      intro j lt
      have le := lt.trans_eq eq.symm
      simpa [layerPeers, siblingAt, missing, le.ne] using ok j (Nat.lt_succ_of_lt le)
    · rename_i present
      apply extend_ok rfl _ (by simpa [layerPeers, siblingAt, present] using top)
      apply il perfect.1
      intro j lt
      simpa [layerPeers, siblingAt, present, lt.ne] using ok j (Nat.lt_succ_of_lt lt)
  | _ => intro c hc; contradiction

theorem focus_key (hh : 0 < h) (i : Slot q) (l : Fin h) (v : Valid K x) :
    K.sk ((tape hh x i).key l.val) = (x.1 (focus i l)).2 := by
  simp only [tape, dite_eq_left l.isLt, table]
  exact v.1 _

theorem message_key (hh : 0 < h) (i : Slot q) (l : Fin h) (v : Valid K x) :
    K.sk ((tape hh x i).key (l.val + 1)) = (message x i l).2.2 := by
  simp only [tape, message]
  split
  · exact v.1 _
  · exact v.2 _

theorem trial_ok (hh : 0 < h) (valid : Valid K x) (good : Good x)
    (i : Slot q) (l : Fin h) {p : P.PK} (mem : p ∈ List.ofFn (prior i (table x))) :
    (trial K (tape hh x i) l.val p).ok := by
  let r := recipient i (table x) p
  have ok := good i l _ (recipient_old i (table x) p)
  have key : table x ((code m q h).symm r) = p := recipient_eq i (table x) mem
  change (check x i l ((code m q h).symm r)).ok at ok
  rw [check, key, Equiv.apply_symm_apply] at ok
  rw [trial, focus_key hh i l valid, message_key hh i l valid]
  simp only [tape, Nat.add_sub_cancel, dite_eq_left l.isLt]
  exact ok

theorem good_plan (hh : 0 < h) (valid : Valid K x) (good : Good x)
    (i : Slot q) {t : Tree (User m) P} {u : User m}
    (perfect : t.Perfect) (height : t.depth ≤ h)
    (source : ∀ j < t.depth, ∀ p ∈ layerPeers t u (tape hh x i) j,
      p ∈ List.ofFn (prior i (table x))) :
    (t.plan K u (tape hh x i)).Ok := by
  apply plan_ok perfect
  intro j lt p hp
  exact trial_ok hh valid good i ⟨j, lt.trans_le height⟩ (source j lt p hp)

end Proofs.BeeKEM.Security.Live.Wide.Correct
