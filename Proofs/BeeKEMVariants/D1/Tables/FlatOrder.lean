module

public import Proofs.BeeKEMVariants.D1.Tables.FlatCut

@[expose] public section

namespace BeeKEMVariants.Dynamic.Flat
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Security.PPT (Word)
open Security.PPT.Frontier Security.PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {A : Type} {enc : A ↪ Word} {Q M n i j : Nat} {q : Fin Q}

variable {b : Nat} {s : View} {g : Variants.C1.History (Fin M)}

def bucket (m b : Nat) (w v : Word) (k : Nat) : List Nat :=
  (List.range m).filter fun x ↦ D1Logic.active b w v x && decide (tau b w v x = k)

def ordered (m b : Nat) (w v : Word) : List Nat :=
  (List.range (b+3)).flatMap (bucket m b w v)

def listAt (m b : Nat) (w v : Word) : List Nat :=
  (ordered m b w v).map fun x ↦ foundId (D1Logic.latestId w v x)

def group (g : Variants.C1.History (Fin M)) (s : View) (k : Nat) : List (Fin M) :=
  (List.finRange M).filter fun x ↦
    Policy.active g.dag g.event s x && decide (Threshold.tau g.dag g.event s x = k)

private theorem group_mem (g : Variants.C1.History (Fin M)) (s : View) (k : Nat) (x : Fin M) :
    x ∈ group g s k ↔ Active g.dag g.event s x ∧ Threshold.tau g.dag g.event s x = k := by
  rw [group, List.mem_filter, and_iff_right (List.mem_finRange x), Bool.and_eq_true,
    Policy.active_iff, decide_eq_true_eq]

private theorem typed (g : Variants.C1.History (Fin M)) (h : D1Logic.Small b s) :
    (List.range (b+3)).flatMap (group g s) = Stage.ordered g s := by
  let xs := (List.range (b+3)).flatMap (group g s)
  have valid (x : Fin M) : x ∈ xs ↔ Active g.dag g.event s x := by
    rw [show xs = _ from rfl, List.mem_flatMap]
    constructor
    · rintro ⟨k,_,hit⟩
      exact ((group_mem _ _ _ _).mp hit).1
    intro on
    have sub : structuralView g.event s ⊆ Finset.range (b+2) :=
      fun i hi ↦ Finset.mem_range.mpr (h i (Finset.mem_filter.mp hi).1)
    have bound := Finset.card_le_card sub
    rw [Finset.card_range] at bound
    have lt := (Threshold.tau_le g.dag g.event s x).trans bound
    exact ⟨_,List.mem_range.mpr (Nat.lt_succ_of_le lt),(group_mem _ _ _ _).mpr ⟨on,rfl⟩⟩
  have increasing : (xs.map (Stage.key g s)).Pairwise (· < ·) := by
    unfold xs
    rw [List.pairwise_map, List.pairwise_flatMap]
    constructor
    · intro k _
      refine List.Pairwise.imp_of_mem ?_ ((List.pairwise_lt_finRange M).filter _)
      intro x y hx hy lt
      have ex := ((group_mem g s k x).mp hx).2
      have ey := ((group_mem g s k y).mp hy).2
      exact Prod.Lex.lt_iff.mpr (.inr ⟨ex.trans ey.symm,lt⟩)
    refine List.Pairwise.imp ?_ List.pairwise_lt_range
    intro k l lt x hx y hy
    have ex := ((group_mem g s k x).mp hx).2
    have ey := ((group_mem g s l y).mp hy).2
    exact Prod.Lex.lt_iff.mpr (.inl (ex.trans_lt (lt.trans_eq ey.symm)))
  have sorted : xs.map (Stage.key g s) = ((Roster.members g s).image (Stage.key g s)).sort := by
    apply List.Pairwise.eq_of_mem_iff increasing (Finset.sortedLT_sort _).pairwise
    intro a
    simp only [List.mem_map, valid, Finset.mem_sort, Finset.mem_image, Roster.mem_members]
  unfold Stage.ordered
  rw [← sorted,List.map_map]
  exact (List.map_id _).symm

theorem bucket_value (o : Option (Fin M)) (g : Variants.C1.History (Fin M))
    (h : D1Logic.Small b s) (k : Nat) :
    bucket M b (D1Logic.code b o g) (viewCode s) k = (group g s k).map Fin.val := by
  have range : List.range M = (List.finRange M).map Fin.val := by
    apply List.ext_getElem (by simp)
    intro _ _ _
    simp
  rw [bucket,range,List.filter_map,group]
  apply congrArg (List.map Fin.val)
  apply List.filter_congr
  intro x _
  simp only [Function.comp_apply,D1Logic.active_value _ _ _ h,tau_value _ _ _ h]

theorem ordered_value (o : Option (Fin M)) (g : Variants.C1.History (Fin M))
    (h : D1Logic.Small b s) :
    ordered M b (D1Logic.code b o g) (viewCode s) = (Stage.ordered g s).map Fin.val := by
  rw [ordered,← typed g h,List.map_flatMap]
  exact congrArg (fun f ↦ (List.range (b+3)).flatMap f) (funext (bucket_value o g h))

theorem listAt_value (o : Option (Fin M)) (g : Variants.C1.History (Fin M))
    (h : D1Logic.Small b s) :
    listAt M b (D1Logic.code b o g) (viewCode s) = Stage.listAt g s := by
  rw [listAt,ordered_value o g h,List.map_map,Stage.listAt]
  apply List.map_congr_left
  intro x _
  rw [Function.comp_apply,D1Logic.latestId_value _ _ _ h,foundId_value]

variable {m k l : A → Nat} {w v : A → Word}

@[fun_prop] theorem bucket_time
    (hm : ComputableInPolyTime m enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hv : ComputableInPolyTime v enc encBits)
    (hl : ComputableInPolyTime l enc encUnary) :
    ComputableInPolyTime (fun z ↦ bucket (m z) (k z) (w z) (v z) (l z)) enc (encList encUnary) := by
  have p := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have active := D1Logic.active_time (hk.comp p) (hw.comp p) (hv.comp p) i
  have same := (tau_time (hk.comp p) (hw.comp p) (hv.comp p) i).decide_eq' (hl.comp p)
  exact filterWith (bool_and' active same) id' (unary_range' hm)

@[fun_prop] theorem ordered_time
    (hm : ComputableInPolyTime m enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun z ↦ ordered (m z) (k z) (w z) (v z)) enc (encList encUnary) := by
  have p := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  exact flatMapWith (bucket_time (hm.comp p) (hk.comp p) (hw.comp p) (hv.comp p) i)
    id' (unary_range' (unary_add' hk (.const 3)))

@[fun_prop] theorem listAt_time
    (hm : ComputableInPolyTime m enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun z ↦ listAt (m z) (k z) (w z) (v z)) enc (encList encUnary) := by
  have p := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  exact mapWith (foundId_time (D1Logic.latestId_time (hw.comp p) (hv.comp p) i))
    id' (ordered_time hm hk hw hv)

end BeeKEMVariants.Dynamic.Flat
