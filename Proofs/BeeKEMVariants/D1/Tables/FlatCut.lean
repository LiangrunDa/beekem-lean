module

public import Proofs.BeeKEMVariants.D1.Tables.FlatSource

@[expose] public section

namespace BeeKEMVariants.Dynamic.Flat
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Security.PPT (Word)
open Security.PPT.Frontier Security.PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {A : Type} {enc : A ↪ Word} {Q M n i j : Nat} {q : Fin Q}

variable {b : Nat} {s : View} {g : Variants.C1.History (Fin M)}

def coversDrops (w : Word) (ids : List Nat) (x k : Nat) : Bool :=
  ids.all fun j ↦ Inspect.implies (D1Logic.action (D1Logic.msg w j) 3 x) (decide (j < k))

def validCuts (dg w : Word) (ids : List Nat) (x : Nat) : List Nat :=
  ids.filter fun k ↦ cutPass dg ids k && coversDrops w ids x k

def beforeAll (cuts : List Nat) (i : Nat) : Bool :=
  cuts.all fun k ↦ decide (i < k)

def firstLength (dg w : Word) (ids : List Nat) (x : Nat) : Nat :=
  (ids.filter (beforeAll (validCuts dg w ids x))).length

def tau (b : Nat) (w sv : Word) (x : Nat) : Nat :=
  firstLength (D1Logic.structuralEdges b w) w (viewRead (D1Logic.structuralIds w sv)) x

theorem drop_iff (a : Variants.C1.Event (Fin M)) (x : Fin M) :
    D1Logic.action (D1Logic.ev a) 3 x.val = true ↔ Boundary.target a = some x := by
  cases a <;> simp [D1Logic.ev, D1Logic.action, Boundary.target, Fin.val_inj, eq_comm]

theorem coversDrops_iff (o : Option (Fin M)) (x : Fin M) (k : Nat) (h : D1Logic.Small b s) :
    coversDrops (D1Logic.code b o g) s.sort x.val k = true ↔
      Threshold.removals g.event s x ⊆ s.filter (· < k) := by
  simp only [coversDrops, List.all_eq_true, Finset.mem_sort, Inspect.implies_iff, decide_eq_true_eq]
  constructor
  · intro test i hi
    obtain ⟨mem, eq⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨mem, test i mem ?_⟩
    rw [D1Logic.msg_code o g (h i mem), drop_iff]
    exact eq
  intro sub i hi hit
  rw [D1Logic.msg_code o g (h i hi), drop_iff] at hit
  exact (Finset.mem_filter.mp (sub (Finset.mem_filter.mpr ⟨hi,hit⟩))).2

theorem validCuts_iff (d : DAG) (o : Option (Fin M)) (x : Fin M) (k : Nat)
    (h : D1Logic.Small b s) :
    k ∈ validCuts (dagCode b d) (D1Logic.code b o g) s.sort x.val ↔
      k ∈ d.cuts s ∧ Threshold.removals g.event s x ⊆ s.filter (· < k) := by
  rw [validCuts, List.mem_filter, Finset.mem_sort, Bool.and_eq_true,
    cutPass_value d s h, coversDrops_iff o x k h, DAG.cuts, Finset.mem_filter, and_assoc]

theorem firstLength_value (d : DAG) (o : Option (Fin M)) (g : Variants.C1.History (Fin M))
    (x : Fin M) (h : D1Logic.Small b s) :
    firstLength (dagCode b d) (D1Logic.code b o g) s.sort x.val =
      Threshold.earliest d g.event s x := by
  obtain ⟨a,pre,cover,size⟩ := Threshold.witness d g.event s x
  rw [firstLength, ← size, ← Finset.length_sort (s := a) (r := (· ≤ ·))]
  apply congrArg List.length
  apply filter_sorted_view
  intro i
  rw [beforeAll, List.all_eq_true]
  constructor
  · intro hi
    refine ⟨pre.sub hi, fun k hk ↦ ?_⟩
    obtain ⟨cut,ok⟩ := (validCuts_iff d o x k h).mp hk
    have c := Boundary.prefix_of_cut cut
    have sub := Threshold.nested pre c (size.trans_le (Threshold.minimal c ok))
    exact decide_eq_true (Finset.mem_filter.mp (sub hi)).2
  rintro ⟨hi,all⟩
  by_cases eq : a = s
  · exact eq.symm ▸ hi
  obtain ⟨k,cut,rfl⟩ := pre.left eq
  exact Finset.mem_filter.mpr ⟨hi, of_decide_eq_true
    (all k ((validCuts_iff d o x k h).mpr ⟨cut,cover⟩))⟩

theorem tau_value (o : Option (Fin M)) (g : Variants.C1.History (Fin M))
    (x : Fin M) (h : D1Logic.Small b s) :
    tau b (D1Logic.code b o g) (viewCode s) x.val = Threshold.tau g.dag g.event s x := by
  have sub : D1Logic.Small b (structuralView g.event s) := h.mono (Finset.filter_subset ..)
  rw [tau, D1Logic.structuralEdges_value, D1Logic.structuralIds_value o g h, viewRead_value,
    firstLength_value _ _ _ _ sub]
  rfl

variable {w v : A → Word} {x k : A → Nat} {ids : A → List Nat}

@[fun_prop] theorem coversDrops_time
    (hw : ComputableInPolyTime w enc encBits)
    (hids : ComputableInPolyTime ids enc (encList encUnary))
    (hx : ComputableInPolyTime x enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun z ↦ coversDrops (w z) (ids z) (x z) (k z)) enc encBool := by
  have p := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have gone := D1Logic.action_time (D1Logic.msg_time (hw.comp p) j) (.const 3) (hx.comp p)
  exact allWith (Inspect.implies_time gone (unary_lt' j (hk.comp p))) id' hids

@[fun_prop] theorem validCuts_time
    (hv : ComputableInPolyTime v enc encBits)
    (hw : ComputableInPolyTime w enc encBits)
    (hids : ComputableInPolyTime ids enc (encList encUnary))
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun z ↦ validCuts (v z) (w z) (ids z) (x z)) enc (encList encUnary) := by
  have p := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have test := coversDrops_time (hw.comp p) (hids.comp p) (hx.comp p) j
  exact filterWith (bool_and' (cutPass_time (hv.comp p) (hids.comp p) j) test) id' hids

@[fun_prop] theorem beforeAll_time
    (hids : ComputableInPolyTime ids enc (encList encUnary))
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun z ↦ beforeAll (ids z) (x z)) enc encBool := by
  exact allWith (unary_lt' (ComputableInPolyTime.fst encUnary encUnary)
    (ComputableInPolyTime.snd encUnary encUnary)) hx hids

@[fun_prop] theorem firstLength_time
    (hv : ComputableInPolyTime v enc encBits)
    (hw : ComputableInPolyTime w enc encBits)
    (hids : ComputableInPolyTime ids enc (encList encUnary))
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun z ↦ firstLength (v z) (w z) (ids z) (x z)) enc encUnary := by
  have a := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have cuts := validCuts_time hv hw hids hx
  exact length_list' (filterWith (beforeAll_time (cuts.comp a) i) id' hids)

@[fun_prop] theorem tau_time
    (hk : ComputableInPolyTime k enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hv : ComputableInPolyTime v enc encBits)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun z ↦ tau (k z) (w z) (v z) (x z)) enc encUnary := by
  unfold tau
  fun_prop

end BeeKEMVariants.Dynamic.Flat
