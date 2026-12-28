module

public import Proofs.BeeKEMVariants.D1.Index.TreeCopy
public import Proofs.BeeKEMVariants.D1.Index.TreeRoster

@[expose] public section

namespace BeeKEMVariants.Dynamic.RosterTree

open HotRoster

variable {M : Nat} {t : Tree (Key M)} {e : Edit M}

def wordCompare (x y : Key M) : Ordering :=
  if stamp x < stamp y then .lt else
  if stamp y < stamp x then .gt else compare (user x).val (user y).val

theorem key_lt (x y : Key M) :
    x < y ↔ stamp x < stamp y ∨ (stamp x = stamp y ∧ (user x).val < (user y).val) :=
  Prod.Lex.lt_iff

theorem key_compare (x y : Key M) :
    @compare (Key M) (LinearOrder.toOrd) x y = wordCompare x y := by
  unfold wordCompare
  split
  · rename_i lt
    exact compare_lt_iff_lt.mpr ((key_lt _ _).mpr (.inl lt))
  split
  · rename_i gt
    exact compare_gt_iff_gt.mpr ((key_lt _ _).mpr (.inl gt))
  have eq : stamp x = stamp y := by omega
  rcases lt_trichotomy (user x).val (user y).val with lt | same | gt
  · rw [compare_lt_iff_lt.mpr lt]
    exact compare_lt_iff_lt.mpr ((key_lt _ _).mpr (.inr ⟨eq, lt⟩))
  · rw [compare_eq_iff_eq.mpr same]
    apply compare_eq_iff_eq.mpr
    have ident : user x = user y := Fin.ext same
    exact (key_user x).symm.trans (by rw [eq, ident, key_user])
  · rw [compare_gt_iff_gt.mpr gt]
    exact compare_gt_iff_gt.mpr ((key_lt _ _).mpr (.inr ⟨eq.symm, gt⟩))

theorem single_copy (h : Valid t) (e : Edit M) :
    Copy t (single e t).1 (3 * (single e t).2) := by
  cases e with
  | keep => exact .reuse .root
  | add k => exact add_copy h.bal .root k
  | drop k => exact drop_copy h.bal .root k

theorem single_persistent (h : Valid t) (ok : Edit.Valid (keys t) e) :
    Copy t (single e t).1 (3 * levels t.size) ∧
    (single e t).1.size ≤ t.size + 1 := by
  obtain ⟨valid, eq, cost⟩ := single_spec h ok
  refine ⟨(single_copy h e).increase (Nat.mul_le_mul_left _ cost), ?_⟩
  rw [← keys_size valid.bal, eq, ← keys_size h.bal]
  exact (e.length _).2

def allowed (xs : List (Key M)) : List (Edit M) → Prop
  | [] => True
  | a :: es => Edit.Valid xs a ∧ allowed (a.apply xs) es

def series (t : Tree (Key M)) : List (Edit M) → Tree (Key M) × Nat
  | [] => (t, 1)
  | a :: es =>
    let s := single a t
    let out := series s.1 es
    (out.1, s.2 + 1 + out.2)

theorem series_spec {es : List (Edit M)} (h : Valid t) (ok : allowed (keys t) es) :
    Valid (series t es).1 ∧
      keys (series t es).1 = es.foldl (fun xs a ↦ a.apply xs) (keys t) ∧
      (series t es).2 ≤ es.length * (levels (t.size + es.length) + 1) + 1 := by
  induction es generalizing t with
  | nil => exact ⟨h, rfl, by simp [series]⟩
  | cons a es ih =>
    obtain ⟨good, rest⟩ := ok
    obtain ⟨valid, eq, cost⟩ := single_spec h good
    have size := (single_persistent h good).2
    rw [← eq] at rest
    obtain ⟨finish, effect, total⟩ := ih valid rest
    simp only [series, List.length_cons, List.foldl_cons, ← eq]
    refine ⟨finish, effect, ?_⟩
    have firstBound := cost.trans (levels_mono (Nat.le_add_right t.size (es.length + 1)))
    have later := Nat.mul_le_mul_left es.length (Nat.succ_le_succ (levels_mono
      (show (single a t).1.size + es.length ≤ t.size + (es.length + 1) by omega)))
    simp only [Nat.succ_eq_add_one] at later
    rw [Nat.succ_mul]
    omega

theorem levels_step (n : Nat) : levels (n + 1) ≤ levels n + 3 := by
  have prev : n + 1 < 2^((n + 1).log2 + 1) := Nat.lt_log2_self
  have next : (n + 1 + 1).log2 < (n + 1).log2 + 1 + 1 := by
    rw [Nat.log2_lt (Nat.succ_ne_zero _), Nat.pow_succ 2 ((n + 1).log2 + 1)]
    omega
  unfold levels
  omega

theorem levels_plus (n k : Nat) : levels (n+k) ≤ levels n + 3*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := levels_step (n+k)
    rw [← Nat.add_assoc]
    omega

theorem fixed_count {es : List (Edit M)} (h : Valid t) (ok : allowed (keys t) es)
    {c : Nat} (limit : es.length ≤ c) :
    (series t es).2 ≤ c * (levels t.size + 3*c + 1) + 1 := by
  apply (series_spec h ok).2.2.trans
  apply Nat.succ_le_succ
  apply Nat.mul_le_mul limit
  exact Nat.succ_le_succ ((levels_mono (Nat.add_le_add_left limit _)).trans
    (levels_plus _ _))

end BeeKEMVariants.Dynamic.RosterTree
