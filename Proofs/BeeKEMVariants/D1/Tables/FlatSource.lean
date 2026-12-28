module

public import Proofs.BeeKEMVariants.D1.Tables.FlatEdit

@[expose] public section

namespace BeeKEMVariants.Dynamic.Flat
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Security.PPT (Word)
open Security.PPT.Frontier Security.PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {A : Type} {enc : A ↪ Word} {Q M n i j : Nat} {q : Fin Q}

variable {b : Nat} {v : Stage.Version Q M} {s : View} {g : Variants.C1.History (Fin M)}

def findSlots (w : Word) (j : Nat) : List Nat :=
  (List.range (2*count w)).filter fun i ↦ decide (count w ≤ i) && decide (read w i = leaf j)

def find (w : Word) (j : Nat) := (findSlots w j).getD 0 0

theorem leaf_eq {i j : Nat} : leaf i = leaf j ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun e ↦ congrArg _ e⟩
  simpa only [leaf, right_pair, unaryWord_length] using congrArg (fun w ↦ (right w).length) h

theorem match_iff (ok : v.ok s) (bound : v.n ≤ M) (i j : Nat) :
    i ∈ findSlots (encode v) j ↔
      i ∈ Heap.leaves v.n ∧ v.nodes i = .leaf (Birth.tag Q M j) := by
  simp only [findSlots, count_encode, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨lt,lo,val⟩
    have hit := Heap.leaf_iff.mpr ⟨lo,lt⟩
    obtain ⟨e,eq⟩ := ok.atomic _ hit
    obtain ⟨k,_,rfl⟩ := (ok.exacts e).mp ⟨i,hit,(ok.leaf_dep hit).mpr eq⟩
    rw [read_encode v (show i < width M by unfold width; omega),eq,ref_leaf,leaf_eq] at val
    exact ⟨hit,val ▸ eq⟩
  · rintro ⟨hit,eq⟩
    obtain ⟨lo,lt⟩ := Heap.leaf_iff.mp hit
    rw [read_encode _ (show i < width M by unfold width; omega),eq,ref_leaf]
    exact ⟨lt,lo,rfl⟩

theorem find_value (ok : v.ok s) (bound : v.n ≤ M) (j : Nat) :
    find (encode v) j = Stage.find v j := by
  rw [find]
  cases hm : findSlots (encode v) j with
  | cons i xs =>
    obtain ⟨hi,eq⟩ := (match_iff ok bound i j).mp (hm.symm ▸ List.mem_cons_self)
    rw [Stage.find_at ok hi eq]
    rfl
  | nil =>
    rw [Stage.find]
    cases hs : D1Recovery.scan (Birth.tag Q M) v.n v.nodes j with
    | none => rfl
    | some i =>
      have h := (match_iff ok bound i j).mpr ((D1Recovery.scan_correct ok j i).mp hs)
      rw [hm] at h
      contradiction

def act (b : Nat) (g w e : Word) : Word :=
  let t := D1Logic.kind e
  let a := D1Logic.address b g (D1Logic.box g (D1Logic.uid e)) (D1Logic.arg e)
  let k := find w (foundId a)
  if t = 1 then pair (unaryWord 1) (unaryWord 0)
  else if t = 2 then pair (unaryWord 2) (unaryWord k)
  else if t = 3 then
    if hasEvent a then pair (unaryWord 3) (unaryWord k) else change .keep
  else change .keep

theorem act_value (o : Option (Fin M)) (a : Variants.C1.Event (Fin M)) (lt : g.rank ≤ b+2)
    (ok : v.ok (Roster.roster g (g.inbox a.author))) :
    act b (D1Logic.code b o g) (encode v) (D1Logic.ev a) = change (Stage.action g v a) := by
  have bound := Stage.Version.size ok
  cases a with
  | remove y x =>
    simp only [act, D1Logic.ev, D1Logic.kind_mark, D1Logic.uid_mark, D1Logic.arg_mark,
      D1Logic.box_code, D1Logic.address_value _ _ _ (D1Logic.Small.box y lt), foundId_value,
      hasEvent_value, find_value ok bound, Stage.action]
    cases Roster.address g (g.inbox y) x <;> rfl
  | update x =>
    simp only [act, D1Logic.ev, D1Logic.kind_mark, D1Logic.uid_mark, D1Logic.arg_mark,
      D1Logic.box_code, D1Logic.address_value _ _ _ (D1Logic.Small.box x lt), foundId_value,
      find_value ok bound, Stage.action]
    rfl
  | grant y x => simp [act,D1Logic.ev,Stage.action]
  | join x => simp [act,D1Logic.ev,Stage.action,change]

def book (b : Nat) (db : Stage.Book Q M) :=
  tab (b+2) fun i ↦ encode (db i)

def sourceVersion (b : Nat) (db g : Word) (x : Nat) : Word :=
  let s := D1Logic.box g x
  let k := maxCut (edges g) (viewRead s)
  if s = D1Logic.slice b g k then present (Fields.get db k) else absent

theorem view_eq {s t : View} : viewCode s = viewCode t ↔ s = t := by
  refine ⟨fun h ↦ ?_,fun e ↦ congrArg _ e⟩
  simpa only [viewRead_value,Finset.sort_toFinset] using
    congrArg (fun w ↦ (viewRead w).toFinset) h

theorem sourceVersion_value (o : Option (Fin M)) (db : Stage.Book Q M) (x : Fin M)
    (bound : g.rank ≤ b+2) :
    sourceVersion b (book b db) (D1Logic.code b o g) x.val =
      maybeCode encode (Stage.sourceVersion db g x) := by
  have h := D1Logic.Small.box x bound
  have lt : g.dag.cut (g.inbox x) < b+2 := by
    by_cases ne : (g.inbox x).Nonempty
    · exact h _ (Finset.mem_filter.mp (g.dag.cut_mem ne)).1
    rw [DAG.cut,dite_eq_right ne]
    omega
  simp only [sourceVersion, D1Logic.box_code, D1Logic.edges_code, viewRead_value,
    maxCut_value g.dag (g.inbox x) h, D1Logic.slice_code o g lt, view_eq, book,
    get_tab lt, Stage.sourceVersion]
  split <;> rfl

variable {w u e : A → Word} {k l : A → Nat}

@[fun_prop] theorem findSlots_time
    (hw : ComputableInPolyTime w enc encBits)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun z ↦ findSlots (w z) (k z)) enc (encList encUnary) := by
  have a := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have value := (read_time (hw.comp a) i).decide_eq' (leaf_time (hk.comp a))
  exact filterWith (bool_and' (unary_le' ((count_time hw).comp a) i) value) id'
    (unary_range' (unary_mul' (.const 2) (count_time hw)))

@[fun_prop] theorem find_time
    (hw : ComputableInPolyTime w enc encBits)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun z ↦ find (w z) (k z)) enc encUnary := by
  exact listGetDWithInput (findSlots_time hw hk) (.const 0) 0

@[fun_prop] theorem act_time
    (hk : ComputableInPolyTime k enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hu : ComputableInPolyTime u enc encBits)
    (he : ComputableInPolyTime e enc encBits) :
    ComputableInPolyTime (fun z ↦ act (k z) (w z) (u z) (e z)) enc encBits := by
  unfold act
  fun_prop

@[fun_prop] theorem sourceVersion_time
    (hk : ComputableInPolyTime k enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hu : ComputableInPolyTime u enc encBits)
    (hl : ComputableInPolyTime l enc encUnary) :
    ComputableInPolyTime (fun z ↦ sourceVersion (k z) (w z) (u z) (l z)) enc encBits := by
  unfold sourceVersion
  fun_prop

end BeeKEMVariants.Dynamic.Flat
