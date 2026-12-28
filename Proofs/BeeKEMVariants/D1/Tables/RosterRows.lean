module

public import Proofs.BeeKEMVariants.D1.Stage.Book
public import Proofs.BeeKEMVariants.D1.Index.RangeThreshold

@[expose] public section

namespace BeeKEMVariants.Dynamic.HotRoster
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Threshold

variable {M i j : Nat} {g h : Variants.C1.History (Fin M)} {s : View}
    {x : Fin M} {idx : Range.Index}

abbrev Key (M : Nat) := Nat ×ₗ Fin M

def stamp (k : Key M) := (ofLex k).1
def user (k : Key M) := (ofLex k).2
def key (t : Nat) (x : Fin M) : Key M := toLex (t,x)

@[simp] theorem user_key (t : Nat) (x : Fin M) : user (key t x) = x := rfl
@[simp] theorem stamp_key (t : Nat) (x : Fin M) : stamp (key t x) = t := rfl
@[simp] theorem key_user (k : Key M) : key (stamp k) (user k) = k := rfl

def rows (g : Variants.C1.History (Fin M)) (s : View) : List (Key M) :=
  ((Roster.members g s).image (Stage.key g s)).sort

def last (g : Variants.C1.History (Fin M)) (s : View) (x : Fin M) :=
  (latest g.event s x).getD 0

def read (last : Fin M → Nat) (xs : List (Key M)) := xs.map (last ∘ user)

theorem read_rows (g : Variants.C1.History (Fin M)) (s : View) :
    read (last g s) (rows g s) = Stage.listAt g s := by
  rw [Stage.listAt, Stage.ordered, List.map_map]
  rfl

theorem sorted (g : Variants.C1.History (Fin M)) (s : View) :
    (rows g s).Pairwise (· < ·) := (Finset.sortedLT_sort _).pairwise

theorem rows_mem (k : Key M) : k ∈ rows g s ↔
    Active g.dag g.event s (user k) ∧ tau g.dag g.event s (user k) = stamp k := by
  simp only [rows, Finset.mem_sort, Finset.mem_image, Roster.mem_members]
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨h,rfl⟩
  rintro ⟨h,e⟩
  refine ⟨user k,h,?_⟩
  change key _ _ = k
  rw [e,key_user]

theorem length_rows (g : Variants.C1.History (Fin M)) (s : View) :
    (rows g s).length = (Roster.roster g s).card := by
  rw [rows, Finset.length_sort, ← Roster.card_members]
  apply Finset.card_image_iff.mpr
  intro x _ y _ eq
  exact congrArg user eq

theorem rows_stable (ext : g.Extends h) (sub : s ⊆ g.seen) : rows h s = rows g s := by
  apply List.Pairwise.eq_of_mem_iff (sorted _ _) (sorted _ _)
  intro k
  rw [rows_mem,rows_mem,ext.active sub,tau_stable ext sub]

theorem last_stable (ext : g.Extends h) (sub : s ⊆ g.seen) : last h s = last g s := by
  funext x
  simp only [last,latest,ext.rows_eq sub]

def cut (real : Bool) (n p : Nat) (xs : List (Key M)) : List (Key M) × Nat :=
  if real && decide (p < n) then scan stamp p xs else (xs,0)

theorem cut_mem (real : Bool) (p : Nat) (k : Key M) :
    k ∈ (cut real (size g.event s) p (rows g s)).1 ↔
      k ∈ rows g s ∧ (real → stamp k ≤ p) := by
  have ord : (rows g s).Pairwise (fun a b ↦ stamp a ≤ stamp b) := by
    refine (sorted _ _).imp ?_
    intro x y lt
    exact (Prod.Lex.lt_iff.mp lt).elim (fun h ↦ h.le) (fun h ↦ h.1.le)
  unfold cut
  cases real
  · simp
  by_cases lt : p < size g.event s
  · simp [lt,scan_exact ord]
  have pass (h : k ∈ rows g s) : stamp k ≤ p :=
    (rows_mem k |>.mp h).2.symm.trans_le ((tau_le _ _ _ _).trans (le_of_not_gt lt))
  simp [lt]
  exact pass

theorem cut_sorted (real : Bool) (n p : Nat) {xs : List (Key M)} (ord : xs.Pairwise (· < ·)) :
    (cut real n p xs).1.Pairwise (· < ·) := by
  have weak : xs.Pairwise (fun a b ↦ stamp a ≤ stamp b) := by
    refine ord.imp ?_
    intro x y lt
    exact (Prod.Lex.lt_iff.mp lt).elim (fun h ↦ h.le) (fun h ↦ h.1.le)
  unfold cut
  split
  · rw [scan_exact weak]
    exact ord.filter _
  exact ord

theorem cut_reads (real : Bool) (n p : Nat) (xs : List (Key M)) :
    (cut real n p xs).2 ≤ (cut real n p xs).1.length + 1 := by
  unfold cut
  split
  · exact scan_reads _ _ _
  exact Nat.zero_le _

theorem key_eq_iff (k : Key M) (t : Nat) (x : Fin M) :
    k = key t x ↔ stamp k = t ∧ user k = x := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  rintro ⟨rfl,rfl⟩
  rfl

def binding (g : Variants.C1.History (Fin M)) (s : View) (x : Fin M) : Option Nat :=
  if Policy.active g.dag g.event s x then some (tau g.dag g.event s x) else none

theorem binding_at (t : Nat) : binding g s x = some t ↔ key t x ∈ rows g s := by
  rw [rows_mem]
  simp [binding,Policy.active_iff]

theorem binding_none : binding g s x = none ↔ ¬ Active g.dag g.event s x := by
  simp [binding,Policy.active_iff]

theorem binding_stable (ext : g.Extends h) (sub : s ⊆ g.seen) :
    binding h s = binding g s := by
  funext y
  have active : Policy.active h.dag h.event s y = Policy.active g.dag g.event s y := by
    rw [Bool.eq_iff_iff,Policy.active_iff,Policy.active_iff,ext.active sub]
  rw [binding,binding,active,tau_stable ext sub]

end BeeKEMVariants.Dynamic.HotRoster
