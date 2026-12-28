module

public import Proofs.BeeKEMVariants.D1.Tables.FlatBook

@[expose] public section

namespace BeeKEMVariants.Dynamic.Flat
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Security.PPT (Word)
open Security.PPT.Frontier Security.PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {A : Type} {enc : A ↪ Word} {Q M n i j : Nat} {q : Fin Q}

variable {b : Nat} {g : Variants.C1.History (Fin M)} {db : Stage.Book Q M}
    {a : Variants.C1.Event (Fin M)} {r : Request (Fin M)} {creator : Fin M}
    {v : Stage.Version Q M} {t : Heap.Layout (Birth.Symbol Q M)}

def refBound (M Q b : Nat) := pairBudget 1 (b+2 + Q*(M+1))

def versionBound (M Q b : Nat) :=
  pairBudget M (pairBudget (listBudget (width M) (refBound M Q b)) (viewBudget M))

def bookBound (M Q b : Nat) := listBudget (b+2) (versionBound M Q b)

def Short (b : Nat) (t : Heap.Layout (Birth.Symbol Q M)) : Prop :=
  ∀ i, (ref (t i)).length ≤ refBound M Q b

theorem leaf_le (Q M : Nat) (hit : j < b+2) :
    (ref (.leaf (Birth.tag Q M j))).length ≤ refBound M Q b := by
  rw [ref_leaf]
  apply pairBudget_le (by decide)
  rw [unaryWord_length]
  exact hit.le.trans (Nat.le_add_right _ _)

theorem pos_le (q : Fin Q) (M b i : Nat) :
    (pos M q.val i).length ≤ refBound M Q b := by
  have lt := (Birth.parent M q i).isLt
  rw [Birth.parent, Birth.slot_val] at lt
  apply pairBudget_le <;> rw [unaryWord_length]
  exact lt.le.trans (Nat.le_add_left _ _)

theorem Short.update (small : Short b t) (i : Nat) {x : Heap.Node (Birth.Symbol Q M)}
    (bound : (ref x).length ≤ refBound M Q b) : Short b (Function.update t i x) := by
  intro j
  by_cases eq : j = i
  · rwa [eq, Function.update_self]
  rw [Function.update_of_ne eq]
  exact small _

theorem Short.build (small : Short b t) (q : Fin Q) {D : View} (h : D ⊆ Heap.parents n) :
    Short b (Heap.build n t D (Birth.names M q)) := by
  intro i
  rw [ref_build q t D h]
  split
  · exact pos_le q M b i
  exact small _

theorem Short.edit (small : Short b v.nodes) (q : Fin Q) {d : Stage.Change}
    (hit : j < b+2) (legal : Stage.Legal v.n d) : Short b (Stage.edit q j v d).nodes := by
  have sub := (Stage.edit_cost (j := j) q legal).1
  cases d with
  | keep => exact small
  | grow => exact ((small.update _ (small _)).update _ (leaf_le Q M hit)).build q sub
  | replace k => exact (small.update _ (leaf_le Q M hit)).build q sub
  | shrink k =>
    have swap := small.update k (small (2*v.n-1))
    exact (swap.update _ (swap _)).build q sub

theorem short_reset (q : Fin Q) (a : Variants.C1.Event (Fin M)) (lt : g.rank < b+2) :
    Short b (Stage.reset q g a).nodes := by
  let s := Roster.post g a
  let xs := Stage.listAt (g.publish a) s
  have sub : ∀ i ∈ xs, i < b+2 := by
    intro i hi
    have seen : i ∈ Roster.roster (g.publish a) s :=
      (Stage.listAt_spec _).2 ▸ List.mem_toFinset.mpr hi
    exact D1Logic.Small.slice (g.publish a).dag lt i (Finset.mem_filter.mp seen).1
  unfold Stage.reset Roster.rebuild
  apply Short.build _ q (Finset.Subset.refl _)
  intro i
  change (ref (.leaf (Birth.tag Q M ((xs[i - xs.length]?).getD 0)))).length ≤ _
  apply leaf_le
  by_cases p : i - xs.length < xs.length
  · rw [List.getElem?_eq_getElem p, Option.getD_some]
    exact sub _ (List.getElem_mem _)
  rw [List.getElem?_eq_none (by omega), Option.getD_none]
  omega

structure Fits (b : Nat) (v : Stage.Version Q M) : Prop where
  size : v.n ≤ M
  clean : v.dirty ⊆ Heap.parents v.n
  short : Short b v.nodes

def Sized (b : Nat) (db : Stage.Book Q M) := ∀ i, Fits b (db i)

theorem fits_blank (Q M b : Nat) : Fits b (Stage.blank Q M) :=
  ⟨Nat.zero_le _,Finset.empty_subset _,fun _ ↦ leaf_le Q M (by omega : 0 < b+2)⟩

theorem Fits.bound (fits : Fits b v) : (encode v).length ≤ versionBound M Q b := by
  refine pairBudget_le (by rw [unaryWord_length]; exact fits.size)
    (pairBudget_le (tabBudget_le fun i _ ↦ fits.short i) (viewBudget_le ?_))
  intro i hi
  have lt := (Finset.mem_Ico.mp (fits.clean hi)).2
  exact lt.trans_le (fits.size.trans (Nat.le_add_right _ _))

theorem Sized.bound (h : Sized b db) : (book b db).length ≤ bookBound M Q b :=
  tabBudget_le fun i _ ↦ (h i).bound

theorem Sized.publish (h : Sized b db) (q : Fin Q) (cat : Stage.Catalog g db)
    (p : Roster.Permit g creator r a) (lt : g.rank < b+2) :
    Fits b (Stage.publish db q g a) := by
  refine ⟨Stage.Version.size (Stage.publish_ok q cat p), (Stage.publish_cost cat p q).1, ?_⟩
  unfold Stage.publish
  cases src : Stage.sourceVersion db g a.author with
  | none => exact short_reset q a lt
  | some old =>
    obtain ⟨i,_,_,eq⟩ := Stage.sourced src
    have ok : Fits b old := eq ▸ h i
    exact ok.short.edit q lt (Stage.edit_ok q p (cat.get src)).2

variable {idx : Stage.Index Q M}

theorem Sized.work (h : Sized b idx.book) (q : Fin Q) (u : Stage.Command M)
    (cat : Stage.Catalog idx.state.hist idx.book) (lt : idx.state.hist.rank < b+2) :
    Fits b (idx.work q u) := by
  unfold Stage.Index.work
  cases he : idx.event u with
  | none => exact fits_blank Q M b
  | some a =>
    obtain ⟨_,_,_,p⟩ := Stage.Index.origin he
    exact h.publish q cat p lt

theorem Sized.next (h : Sized b idx.book) (q : Fin Q) (u : Stage.Command M)
    (cat : Stage.Catalog idx.state.hist idx.book) (lt : idx.state.hist.rank < b+2) :
    Sized b (idx.next q u).book := by
  cases he : idx.event u with
  | none =>
    rw [(Stage.Index.pass q he).2.1]
    exact h
  | some a =>
    rw [(Stage.Index.send q he).2]
    intro i
    by_cases eq : i = idx.state.hist.rank
    · rw [eq,Function.update_self]
      exact h.work q u cat lt
    rw [Function.update_of_ne eq]
    exact h i

theorem sized_initial (x : Fin M) (Q b : Nat) : Sized b (Stage.Index.start Q x).book :=
  fun _ ↦ fits_blank _ _ _

variable {m k l : A → Nat}

@[fun_prop] theorem refBound_time
    (hm : ComputableInPolyTime m enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hl : ComputableInPolyTime l enc encUnary) :
    ComputableInPolyTime (fun z ↦ refBound (m z) (k z) (l z)) enc encUnary := by
  unfold refBound pairBudget
  fun_prop

@[fun_prop] theorem versionBound_time
    (hm : ComputableInPolyTime m enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hl : ComputableInPolyTime l enc encUnary) :
    ComputableInPolyTime (fun z ↦ versionBound (m z) (k z) (l z)) enc encUnary := by
  unfold versionBound pairBudget viewBudget listBudget
  fun_prop

@[fun_prop] theorem bookBound_time
    (hm : ComputableInPolyTime m enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hl : ComputableInPolyTime l enc encUnary) :
    ComputableInPolyTime (fun z ↦ bookBound (m z) (k z) (l z)) enc encUnary := by
  unfold bookBound listBudget
  fun_prop

end BeeKEMVariants.Dynamic.Flat
