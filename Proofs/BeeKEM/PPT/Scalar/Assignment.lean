module

public import Proofs.BeeKEM.PPT.Scalar.Owners
public import Proofs.BeeKEM.PPT.Scalar.Calibration
public import Proofs.BeeKEM.PPT.Frontier.TreePaths
public import Proofs.BeeKEM.PPT.Frontier.Recipient
public import Proofs.BeeKEM.PPT.Scalar.Replay
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

@[expose] public section

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Assignment

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open GreedyPool

section
variable {A B : Type} [DecidableEq A] [DecidableEq B] (f : A → B)
    {pool out : List A} {ps : List B}

theorem rank (ok : GreedyPool.pick f pool ps = some out)
    {i : ℕ} {p : B} (hp : ps[i]? = some p) :
    (pool.filter (fun a ↦ decide (f a = p)))[(ps.take i).count p]? = out[i]? := by
  induction ps generalizing pool out i with
  | nil => simp at hp
  | cons x xs ih =>
    rw [GreedyPool.pick] at ok
    cases first : pool.find? (fun a ↦ decide (f a = x)) with
    | none => simp [first] at ok
    | some a =>
      rw [first] at ok
      obtain ⟨ys, tail, rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨same, l, r, rfl, miss⟩ := List.find?_eq_some_iff_append.mp first
      have absent : a ∉ l := fun mem ↦ by simpa [same] using miss a mem
      have none : l.filter (fun b ↦ decide (f b = x)) = [] :=
        List.filter_eq_nil_iff.mpr fun b h ↦ by simpa using miss b h
      rw [List.erase_append_right _ absent, List.erase_cons_head] at tail
      cases i with
      | zero =>
        have hx : x = p := Option.some.inj hp
        subst p
        simp [List.filter_append, none, same]
      | succ i =>
        have e := ih tail (i:=i) hp
        rw [List.take_succ_cons, List.count_cons, List.getElem?_cons_succ]
        by_cases eq : x = p
        · subst p
          simpa [List.filter_append, none, same] using e
        · have different : f a ≠ p := by simpa [of_decide_eq_true same] using eq
          simpa [List.filter_append, different, eq] using e

end

def nth (table : Word) (pool : List ℕ) (ps : List Word) (i : ℕ) : ℕ :=
  let p := ps.getD i []
  let n := ((ps.take i).filter (fun v ↦ decide (v = p))).length
  (pool.filter (fun a ↦ decide (Fields.get table a = p))).getD n 0

def assign (table : Word) (pool : List ℕ) (ps : List Word) : List ℕ :=
  (List.range ps.length).map (nth table pool ps)

section
variable {P : ℕ → Suite} (W : Wire P) (z : ℕ) {n : ℕ}
    {pool out : List (Fin n)} {ps : List (P z).PK}

theorem assign_value {f : Fin n → (P z).PK}
    (ok : GreedyPool.pick f pool ps = some out) (same : out.map f = ps) :
    assign (publicCode W z f) (pool.map Fin.val) (ps.map (W.pk z)) = out.map Fin.val := by
  have len : ps.length = out.length := by rw [← same, List.length_map]
  apply List.ext_getElem (by simp [assign, len])
  intro i hi hj
  have bound : i < ps.length := by simpa [assign] using hi
  have good : i < out.length := by simpa using hj
  set p := ps[i]
  have h : ps[i]? = some p := List.getElem?_eq_getElem bound
  have he := rank f ok h
  rw [List.getElem?_eq_getElem good] at he
  have num : (((ps.map (W.pk z)).take i).filter
      (fun w ↦ decide (w = W.pk z p))).length = (ps.take i).count p := by
    have b : (fun w ↦ decide (w = W.pk z p)) = (fun w ↦ w == W.pk z p) := by
      funext w
      rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
    rw [b, ← List.map_take, ← List.countP_eq_length_filter, ← List.count_eq_countP,
      List.count_map_of_injective _ _ (W.pk z).injective]
  have mask : (fun a ↦ decide (Fields.get (publicCode W z f) a = W.pk z p)) ∘ Fin.val =
      (fun a : Fin n ↦ decide (f a = p)) := by
    funext a
    simp only [Function.comp_apply, publicCode, get_arr, (W.pk z).injective.eq_iff]
  simp only [assign, List.getElem_map, List.getElem_range, nth]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, h, Option.map_some,
    Option.getD_some, num, List.filter_map, mask, he]

end

section
variable {A : Type} {enc : A ↪ Word} {t : A → Word} {pool : A → List ℕ}
    {ps : A → List Word} {i : A → ℕ}

theorem nth_time (ht : ComputableInPolyTime t enc encBits)
    (hp : ComputableInPolyTime pool enc (encList encUnary))
    (hs : ComputableInPolyTime ps enc (encList encBits)) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ nth (t a) (pool a) (ps a) (i a)) enc encUnary := by
  have p := listGetDWithInput hs hi []
  have matched := filterWith ((ComputableInPolyTime.snd enc encBits).decide_eq'
    (p.comp (ComputableInPolyTime.fst enc encBits))) id' (listTakeWithInput hs hi)
  have hits := filterWith ((get_time (ht.comp (ComputableInPolyTime.fst enc encUnary))
    (ComputableInPolyTime.snd enc encUnary)).decide_eq' (p.comp (ComputableInPolyTime.fst enc encUnary))) id' hp
  exact listGetDWithInput hits (length_list' matched) 0

theorem assign_time (ht : ComputableInPolyTime t enc encBits)
    (hp : ComputableInPolyTime pool enc (encList encUnary))
    (hs : ComputableInPolyTime ps enc (encList encBits)) :
    ComputableInPolyTime (fun a ↦ assign (t a) (pool a) (ps a)) enc (encList encUnary) := by
  have b := ComputableInPolyTime.fst enc encUnary
  exact mapWith (nth_time (ht.comp b) (hp.comp b) (hs.comp b) (ComputableInPolyTime.snd enc encUnary))
    id' (unary_range' (length_list' hs))

end

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Assignment

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

variable {A B : Type} {h d : ℕ}

def requests (p : ℕ → List B) (n : ℕ) := (List.range n).flatMap p
def portion (p : ℕ → List B) (ns : List A) (j : ℕ) :=
  (ns.drop (requests p j).length).take (p j).length

theorem requests_step (p : ℕ → List B) (n : ℕ) :
    requests p (n+1) = requests p n ++ p n := by
  simp [requests, List.range_succ]

theorem requests_append (p : ℕ → List B) {j n : ℕ} (le : j ≤ n) :
    ∃ t, requests p n = requests p j ++ t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  rw [requests, requests, List.range_add, List.flatMap_append]
  exact ⟨_,rfl⟩

theorem portion_map {f : A → B} {p : ℕ → List B} {ns : List A}
    (ok : ns.map f = requests p d) {j : ℕ} (small : j < d) :
    (portion p ns j).map f = p j := by
  obtain ⟨t,eq⟩ := requests_append p small
  rw [requests_step, List.append_assoc] at eq
  rw [portion, List.map_take, List.map_drop, ok, eq, List.drop_left, List.take_left]

theorem portion_mem {p : ℕ → List B} {ns : List A} {x : A} {j : ℕ}
    (mem : x ∈ portion p ns j) : x ∈ ns :=
  List.mem_of_mem_drop (List.mem_of_mem_take mem)

theorem portion_index {p : ℕ → List B} {ns : List A} {x : A} {j : ℕ}
    (mem : x ∈ portion p ns j) :
    ∃ a, (requests p j).length ≤ a ∧ a < (requests p (j+1)).length ∧
      ∃ ha : a < ns.length, ns[a] = x := by
  obtain ⟨k,le,hk⟩ := List.mem_iff_getElem.mp mem
  simp only [portion, List.getElem_take, List.getElem_drop] at hk
  simp only [portion, List.length_take, List.length_drop] at le
  exact ⟨_, Nat.le_add_right _ k, by rw [requests_step, List.length_append]; omega, _, hk⟩

theorem portion_away {p : ℕ → List B} {ns : List A} {x : A} (nd : ns.Nodup) {j k : ℕ}
    (lt : j < k) (a : x ∈ portion p ns j) (b : x ∈ portion p ns k) : False := by
  obtain ⟨r,_,hi,hr,er⟩ := portion_index a
  obtain ⟨s,lo,_,hs,es⟩ := portion_index b
  have eq := nd.getElem_inj.mp (er.trans es.symm)
  obtain ⟨tail, et⟩ := requests_append p lt
  rw [et, List.length_append] at lo
  change (requests p (j+1)).length + tail.length ≤ s at lo
  omega

def chooseLayer [DecidableEq A] (hh : 0 < h) (ok : d ≤ h) (L : Fin d → List A)
    (x : A) : Fin h :=
  match (List.finRange d).find? (fun j ↦ decide (x ∈ L j)) with
  | none => ⟨0,hh⟩
  | some j => ⟨j.val + (h-d), by omega⟩

theorem chooseLayer_at [DecidableEq A] (hh : 0 < h) (ok : d ≤ h) {L : Fin d → List A}
    (separate : ∀ j k x, x ∈ L j → x ∈ L k → j = k)
    {j : Fin d} {x : A} (atX : x ∈ L j) :
    chooseLayer hh ok L x = ⟨j.val+(h-d),by omega⟩ := by
  unfold chooseLayer
  cases hit : (List.finRange d).find? (fun j ↦ decide (x ∈ L j)) with
  | none => exact ((List.find?_eq_none.mp hit) j (List.mem_finRange _) (by simpa)).elim
  | some k =>
    have holds := List.find?_some hit
    have eq := separate k j x (by simpa using holds) atX
    subst k
    rfl

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {m q h d : ℕ}
section
variable {P : Suite} (i : Wide.Slot q) (r : Pairs P (Wide.count m q h))
    (owner : User m) (t : Tree (User m) P)

def eligible (i : Wide.Slot q) : Address m q h → Bool
  | .inl _ => true
  | .inr (.inl _) => false
  | .inr (.inr (j,_)) => decide (j < i)

def available (m h : ℕ) (i : Wide.Slot q) : List (Index m q h) :=
  (List.finRange (Wide.count m q h)).filter (eligible i ∘ (Wide.code m q h).symm)

def demand (j : ℕ) := (siblingAt t owner j).resolve

def matched : List (Index m q h) :=
  (GreedyPool.pick (pubs r) (available m h i) (requests (demand owner t) t.depth)).getD []

def batch (ok : t.depth ≤ h) (j : Fin t.depth) : List (Index m q h) :=
  if (demand owner t j.val).isEmpty then [Wide.code m q h (spare i ⟨j.val, j.isLt.trans_le ok⟩)]
  else portion (demand owner t) (matched i r owner t) j.val

def picks (hh : 0 < h) (ok : t.depth ≤ h) :=
  chooseLayer hh ok (batch i r owner t ok)

def Covered : Prop := ∃ ds : List (Index m q h),
  ds.Nodup ∧ ds ⊆ available m h i ∧ ds.map (pubs r) = requests (demand owner t) t.depth

theorem matched_spec (ok : Covered i r owner t) :
    let xs := matched i r owner t
    xs.Nodup ∧ xs ⊆ available m h i ∧ xs.map (pubs r) = requests (demand owner t) t.depth := by
  obtain ⟨ds, nd, sub, eq⟩ := ok
  have uniq : (available m h i).Nodup := (List.nodup_finRange _).filter _
  obtain ⟨out, e, good⟩ := GreedyPool.from_witness (pubs r) uniq nd sub eq
  simpa only [matched, e, Option.getD_some] using good

theorem eligible_old {x : Index m q h} (mem : x ∈ available m h i) :
    old i ((Wide.code m q h).symm x) := by
  have good := (List.mem_filter.mp mem).2
  simp only [Function.comp_apply] at good
  generalize (Wide.code m q h).symm x = y at good ⊢
  rcases y with a | ⟨a,j⟩ | ⟨a,j⟩ <;> simp_all [eligible, old]

theorem spare_out (j : Fin h) :
    Wide.code m q h (spare i j) ∉ available m h i := by
  simp [available, spare, eligible]

variable {i r owner t}
theorem batch_old (covers : Covered i r owner t) (ok : t.depth ≤ h)
    (j : Fin t.depth) (x : Index m q h) (mem : x ∈ batch i r owner t ok j) :
    old i ((Wide.code m q h).symm x) := by
  unfold batch at mem
  split at mem
  · rw [List.mem_singleton] at mem
    rw [mem, Equiv.symm_apply_apply]
    trivial
  · exact eligible_old i ((matched_spec _ _ _ _ covers).2.1 (portion_mem mem))

theorem batch_separate (covers : Covered i r owner t) (ok : t.depth ≤ h)
    (j k : Fin t.depth) (x : Index m q h) (left : x ∈ batch i r owner t ok j)
    (right : x ∈ batch i r owner t ok k) : j = k := by
  have spec := matched_spec _ _ _ _ covers
  unfold batch at left right
  split at left <;> split at right
  · rw [List.mem_singleton] at left right
    have eq := (Wide.code m q h).injective (left.symm.trans right)
    exact Fin.ext (congrArg (@Fin.val h) (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj eq))).2)
  · rw [List.mem_singleton] at left
    rw [left] at right
    exact (spare_out _ _ (spec.2.1 (portion_mem right))).elim
  · rw [List.mem_singleton] at right
    rw [right] at left
    exact (spare_out _ _ (spec.2.1 (portion_mem left))).elim
  · rcases lt_trichotomy j.val k.val with lt | eq | gt
    · exact (portion_away spec.1 lt left right).elim
    · exact Fin.ext eq
    · exact (portion_away spec.1 gt right left).elim

theorem batch_names (covers : Covered i r owner t) (ok : t.depth ≤ h) (j : Fin t.depth) :
    (batch i r owner t ok j).map (pubs r) =
      Wide.targets (oldTable r) i owner t ⟨j.val,j.isLt.trans_le ok⟩ := by
  have aligned := portion_map (matched_spec _ _ _ _ covers).2.2 j.isLt
  simp only [batch, Wide.targets, Version.targets, demand] at aligned ⊢
  by_cases e : (siblingAt t owner j.val).resolve.isEmpty = true <;> simp only [e, ↓reduceIte]
  · rfl
  · exact aligned

end

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ) (hh : 0 < h)
    (i : Wide.Slot q) (a : Front S z m q h) (owner : User m) (t : Tree (User m) (P z))

theorem admitted (covers : Covered i (pool S z a) owner t) (ok : t.depth ≤ h) :
    Admission S z i a t.depth owner t (picks i (pool S z a) owner t hh ok)
      (batch i (pool S z a) owner t ok) ok where
  names := batch_names covers ok
  prior := batch_old covers ok
  assigned _ _ atX := chooseLayer_at hh ok (batch_separate covers ok) atX

theorem covered_of_addresses (w : Trial S z m q h) (u : Back S z m q h)
    (history : ∃ ds : List (Address m q h),
      ds.map (Wide.table (sheet S z i w a d u)) = requests (demand owner t) t.depth ∧
      ds.Nodup ∧ ∀ x ∈ ds, (∃ y, x = Wide.init y) ∨ ∃ j < i, ∃ l, x = Wide.focus j l) :
    Covered i (pool S z a) owner t := by
  obtain ⟨ds, maps, nd, oldSrc⟩ := history
  have valid (x) (mem : x ∈ ds) : eligible i x = true ∧ old i x := by
    rcases oldSrc x mem with ⟨_,rfl⟩ | ⟨j, lt, _, rfl⟩
    · exact ⟨rfl,trivial⟩
    · exact ⟨decide_eq_true lt,lt⟩
  refine ⟨ds.map (Wide.code m q h), nd.map (Wide.code m q h).injective, ?_, ?_⟩
  · intro y mem
    obtain ⟨x, hmem, rfl⟩ := List.mem_map.mp mem
    exact List.mem_filter.mpr ⟨List.mem_finRange _, by simpa using (valid x hmem).1⟩
  · rw [List.map_map, ← maps]
    refine List.map_congr_left fun x mem ↦ ?_
    exact congrArg Prod.fst (sheet_old S z i w a d u x (valid x mem).2).symm

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Assignment

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original

def permits (m q h i a : ℕ) :=
  decide (a < m+1) || (!decide (a < focusId m q h 0 0) && decide (a < focusId m q h i 0))

def roster (m q h i n : ℕ) := (List.range n).filter (permits m q h i)

def names (u : ℕ) (tree : Word) (j : ℕ) := Fields.list (treeSibling u j tree)

def slots (m q h i u : ℕ) (table tree : Word) :=
  assign table (roster m q h i (len table)) (requests (names u tree) (treeDepth tree))

def row (m q h i u : ℕ) (table tree : Word) (j : ℕ) :=
  if (names u tree j).isEmpty then [spareId m h i j]
  else portion (names u tree) (slots m q h i u table tree) j

section
variable {m q h n : ℕ} (i : Wide.Slot q)

theorem permits_value (x : Wide.Address m q h) :
    permits m q h i.val (Wide.code m q h x).val = eligible i x := by
  have earlier := prior_iff i x
  have initial := prior_iff (0 : Wide.Slot q) x
  change (Wide.code m q h x).val < focusId m q h 0 0 ↔ _ at initial
  rw [Bool.eq_iff_iff]
  simp only [permits, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, earlier, initial]
  rcases x with a | ⟨j,l⟩ | ⟨j,l⟩
  · change (a.val < m+1 ∨ _) ↔ true = true
    exact iff_of_true (Or.inl a.isLt) rfl
  · change ((Wide.code m q h (Wide.spare j l)).val < m+1 ∨ (¬True) ∧ True) ↔ false = true
    simp [spare_id, spareId]
    omega
  · change ((Wide.code m q h (Wide.focus j l)).val < m+1 ∨ (¬j < 0) ∧ j < i) ↔
      decide (j < i) = true
    simp [focus_id, focusId]
    omega

theorem fin_range (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem (by simp)
  intro _ _ _
  simp

theorem roster_value : roster m q h i.val (Wide.count m q h) =
    (available m h i).map Fin.val := by
  rw [roster, fin_range, List.filter_map, available]
  apply congrArg (List.map Fin.val)
  apply List.filter_congr
  intro a _
  obtain ⟨x,rfl⟩ := (Wide.code m q h).surjective a
  simp only [Function.comp_apply, permits_value, Equiv.symm_apply_apply]

variable {P : ℕ → Suite} (W : Wire P) (z : ℕ) (u : User m) (t : Tree (User m) (P z))
    (r : Pairs (P z) (Wide.count m q h))

theorem names_value (j : ℕ) :
    names u.val (treeCode W z t) j = (demand u t j).map (W.pk z) := by
  rw [names, treeSibling_value, TreeStack.keys]
  exact (Decoder.list Decoder.bits).decode_enc _

theorem requests_value (j : ℕ) :
    requests (names u.val (treeCode W z t)) j = (requests (demand u t) j).map (W.pk z) := by
  simp only [requests, List.map_flatMap]
  exact List.flatMap_congr fun x _ ↦ names_value W z u t x

theorem slots_value (ok : Record.Original.Covered i r u t) :
    slots m q h i.val u.val (publicCode W z (pubs r)) (treeCode W z t) =
      (matched i r u t).map Fin.val := by
  obtain ⟨ds,nd,sub,eq⟩ := ok
  have uniq : (available m h i).Nodup := (List.nodup_finRange (Wide.count m q h)).filter (eligible i ∘ (Wide.code m q h).symm)
  obtain ⟨out,e,_,_,align⟩ := GreedyPool.from_witness (pubs r) uniq nd sub eq
  rw [slots, treeDepth_value, requests_value, publicCode, len_arr, roster_value, matched, e,
    Option.getD_some]
  exact assign_value W z e align

theorem row_value (ok : Record.Original.Covered i r u t) (depth : t.depth ≤ h) (j : Fin t.depth) :
    row m q h i.val u.val (publicCode W z (pubs r)) (treeCode W z t) j.val =
      (batch i r u t depth j).map Fin.val := by
  simp only [row, names_value, List.isEmpty_map, batch, apply_ite (List.map Fin.val)]
  by_cases bad : (demand u t j.val).isEmpty = true
  · simp only [ite_eq_left bad, List.map_cons, List.map_nil, spare_id]
  · simp only [ite_eq_right bad, portion, requests_value, names_value, List.length_map, slots_value i W z u t r ok,
      List.map_take, List.map_drop]

end

section
variable {A : Type} {enc : A ↪ Word} {m q h i u j n : A → ℕ} {t table : A → Word}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (hi : ComputableInPolyTime i enc encUnary)
    (hu : ComputableInPolyTime u enc encUnary) (ht : ComputableInPolyTime t enc encBits)
    (hb : ComputableInPolyTime table enc encBits)

include hm hq hh hi in
theorem roster_time (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun a ↦ roster (m a) (q a) (h a) (i a) (n a))
      enc (encList encUnary) := by
  have b := ComputableInPolyTime.fst enc encUnary
  have x := ComputableInPolyTime.snd enc encUnary
  have first := unary_lt' x ((unary_add' hm (.const 1)).comp b)
  have second := unary_lt' x ((focusId_time hm hq hh (.const 0) (.const 0)).comp b)
  have last := unary_lt' x ((focusId_time hm hq hh hi (.const 0)).comp b)
  exact filterWith (bool_or' first (bool_and' (bool_not.comp second) last)) id' (unary_range' hn)

include hu ht in
theorem names_time (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a ↦ names (u a) (t a) (j a)) enc (encList encBits) :=
  (Decoder.list Decoder.bits).computableInPolyTime.comp (treeSibling_time hu hj ht)

include hu ht in
theorem requests_time (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a ↦ requests (names (u a) (t a)) (j a)) enc (encList encBits) := by
  have b := ComputableInPolyTime.fst enc encUnary
  exact flatMapWith (names_time (hu.comp b) (ht.comp b) (ComputableInPolyTime.snd enc encUnary)) id' (unary_range' hj)

include hm hq hh hi hu ht hb

theorem slots_time :
    ComputableInPolyTime (fun a ↦ slots (m a) (q a) (h a) (i a) (u a) (table a) (t a))
      enc (encList encUnary) :=
  assign_time hb (roster_time hm hq hh hi (len_time hb)) (requests_time hu ht (treeDepth_time ht))

theorem row_time (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a ↦ row (m a) (q a) (h a) (i a) (u a) (table a) (t a) (j a))
      enc (encList encUnary) := by
  have ns := names_time hu ht hj
  have s := slots_time hm hq hh hi hu ht hb
  have tail := listDropWithInput s (length_list' (requests_time hu ht hj))
  have single := mapWith ((spareId_time hm hh hi hj).comp (ComputableInPolyTime.fst enc encUnary))
    id' (ComputableInPolyTime.const (encIn:=enc) (encOut:=encList encUnary) [0])
  exact ((listIsEmpty' encBits).comp ns).ite single (listTakeWithInput tail (length_list' ns))

end
end Proofs.BeeKEM.Security.ScalarTransfer.Product.Assignment

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Assignment

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

def poolPublic (pairs : Word) := tab (len pairs) fun a ↦ left (Fields.get pairs a)

def index (h d : ℕ) (L : ℕ → List ℕ) (x : ℕ) :=
  let hit := (List.range d).find? (fun j ↦ decide (x ∈ L j))
  if hit.isSome then hit.getD 0 + (h-d) else 0

def plan (m q h i u : ℕ) (pairs tree : Word) : List ℕ :=
  let table := poolPublic pairs
  (List.range (len pairs)).map (index h (treeDepth tree) (row m q h i u table tree))

section
variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (W : Wire P) (z : ℕ)
    {m q h n d : ℕ}

theorem poolPublic_value (r : Pairs (P z) n) :
    poolPublic (arr (fun i ↦ pairCode S W z (r i))) = publicCode W z (pubs r) := by
  rw [poolPublic, len_arr]
  apply tab_eq
  intro i
  rw [get_arr, pairCode, left_pair]
  rfl

theorem index_value {L : ℕ → List ℕ} {B : Fin d → List (Fin n)}
    (hh : 0 < h) (depth : d ≤ h) (ok : ∀ j : Fin d, L j.val = (B j).map Fin.val)
    (x : Fin n) :
    index h d L x.val = (chooseLayer hh depth B x).val := by
  have eq : (fun j ↦ decide (x.val ∈ L j)) ∘ Fin.val =
      (fun j : Fin d ↦ decide (x ∈ B j)) := by
    funext j
    rw [Function.comp_apply, ok j, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    simp only [List.mem_map, Fin.val_inj, exists_eq_right]
  rw [index, fin_range, List.find?_map, eq, chooseLayer]
  cases (List.finRange d).find? (fun j ↦ decide (x ∈ B j)) <;> rfl

variable (i : Wide.Slot q) (u : User m) (t : Tree (User m) (P z))
    (r : Pairs (P z) (Wide.count m q h))

theorem plan_value (hh : 0 < h) (depth : t.depth ≤ h) (ok : Record.Original.Covered i r u t) :
    plan m q h i.val u.val (arr (fun a ↦ pairCode S W z (r a))) (treeCode W z t) =
      List.ofFn (fun x ↦ (picks i r u t hh depth x).val) := by
  rw [plan, len_arr, poolPublic_value, treeDepth_value]
  apply List.ext_getElem (by simp)
  intro j _ hj
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact index_value hh depth (row_value i W z u t r ok depth) ⟨j,by simpa using hj⟩

end

section
variable {A : Type} {enc : A ↪ Word} {m q h i u x d : A → ℕ} {t pairs : A → Word}

theorem poolPublic_time (hp : ComputableInPolyTime pairs enc encBits) :
    ComputableInPolyTime (fun a ↦ poolPublic (pairs a)) enc encBits := by
  refine tab_time (len_time hp) ?_
  exact left_time (get_time (hp.comp (ComputableInPolyTime.fst enc encUnary)) (ComputableInPolyTime.snd enc encUnary))

theorem index_time {L : A → ℕ → List ℕ} (hh : ComputableInPolyTime h enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary)
    (hl : ComputableInPolyTime (fun a : A × ℕ ↦ L a.1 a.2) (encProd enc encUnary) (encList encUnary))
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a ↦ index (h a) (d a) (L a) (x a)) enc encUnary := by
  have mem := ComputableInPolyTime.decide_mem hl (hx.comp (ComputableInPolyTime.fst enc encUnary))
  have hit := findWith mem id' (unary_range' hd)
  have off := unary_sub' hh hd
  exact (optionIsSome hit).ite (unary_add' (optionGetDWithInput hit (.const 0)) off) (.const 0)

theorem plan_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hu : ComputableInPolyTime u enc encUnary)
    (ht : ComputableInPolyTime t enc encBits) (hp : ComputableInPolyTime pairs enc encBits) :
    ComputableInPolyTime (fun a ↦ plan (m a) (q a) (h a) (i a) (u a) (pairs a) (t a))
      enc (encList encUnary) := by
  have b := ComputableInPolyTime.fst enc encUnary
  have c := b.comp (ComputableInPolyTime.fst (encProd enc encUnary) encUnary)
  have layer := row_time (hm.comp c) (hq.comp c) (hh.comp c) (hi.comp c) (hu.comp c)
    (ht.comp c) ((poolPublic_time hp).comp c) (ComputableInPolyTime.snd (encProd enc encUnary) encUnary)
  exact mapWith (index_time (L:=fun a : A × ℕ ↦ row (m a.1) (q a.1) (h a.1) (i a.1)
    (u a.1) (poolPublic (pairs a.1)) (t a.1)) (hh.comp b) ((treeDepth_time ht).comp b)
    layer (ComputableInPolyTime.snd enc encUnary)) id' (unary_range' (len_time hp))

end

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Assignment

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Assignment

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

def aligned (h d j : ℕ) (f p : Word) :=
  if j+(h-d) < h then Fields.get f (j+(h-d)) else p

def version (h d j : ℕ) (table f p ct : Word) (L : List ℕ) :=
  let boxes := L.map (fun k ↦ Fields.pair (Fields.get table k) (Fields.get ct k))
  Fields.pair (aligned h d (j+1) f p) (Fields.pair (aligned h d j f p) (encList encBits boxes))

def patch (m q h i u : ℕ) (pairs t f p ct : Word) :=
  let d := treeDepth t
  let table := poolPublic pairs
  let L := row m q h i u table t
  let vs := (List.range d).map (fun j ↦ version h d j table f p ct (L j))
  Fields.pair (aligned h d 0 f p) (encList encBits vs.reverse)

section
variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (W : Wire P) (z : ℕ)
    {m q h n d : ℕ} (f : Fin h → (P z).PK) (p : (P z).PK)

theorem aligned_value (d j : ℕ) :
    aligned h d j (publicCode W z f) (W.pk z p) = W.pk z (field f p d j) := by
  by_cases good : j+(h-d) < h
  · rw [aligned, field, ite_eq_left good, dite_eq_left good, publicCode, get_arr_of_lt _ good]
  · rw [aligned, field, ite_eq_right good, dite_eq_right good]

theorem version_value (d j : ℕ) (r : Pairs (P z) n) (C : Fin n → (P z).CT) (L : List (Fin n)) :
    version h d j (publicCode W z (pubs r)) (publicCode W z f) (W.pk z p) (cipherCode W z C)
      (L.map Fin.val) = versionCode W z (publicLayer r f p C d j L) := by
  simp only [version, aligned_value, versionCode, publicLayer, List.map_map]
  simp only [publicCode, cipherCode, Function.comp_def, get_arr]

variable (i : Wide.Slot q) (u : User m) (t : Tree (User m) (P z))
    (r : Pairs (P z) (Wide.count m q h))

theorem patch_value (C : Index m q h → (P z).CT)
    (depth : t.depth ≤ h) (ok : Record.Original.Covered i r u t) :
    patch m q h i.val u.val (arr (fun a ↦ pairCode S W z (r a))) (treeCode W z t)
      (publicCode W z f) (W.pk z p) (cipherCode W z C) =
    patchCode W z (Record.Original.rebuild r f p C t.depth (batch i r u t depth)) := by
  simp only [patch, treeDepth_value, poolPublic_value, aligned_value, patchCode,
    Record.Original.rebuild, List.map_reverse, List.map_ofFn]
  apply congrArg (Fields.pair _)
  apply congrArg (encList encBits)
  apply congrArg List.reverse
  apply (encList encBits).injective
  apply tab_eq
  intro j
  rw [row_value i W z u t r ok depth j]
  exact version_value W z f p _ _ _ _ _

end

section
variable {A : Type} {enc : A ↪ Word} {m q h i u d j : A → ℕ}
    {t pairs table f p ct : A → Word} {L : A → List ℕ}

theorem aligned_time (hh : ComputableInPolyTime h enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hf : ComputableInPolyTime f enc encBits) (hp : ComputableInPolyTime p enc encBits) :
    ComputableInPolyTime (fun a ↦ aligned (h a) (d a) (j a) (f a) (p a)) enc encBits := by
  have atJ := unary_add' hj (unary_sub' hh hd)
  exact (unary_lt' atJ hh).ite_decide (get_time hf atJ) hp

theorem version_time (hh : ComputableInPolyTime h enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hb : ComputableInPolyTime table enc encBits)
    (hf : ComputableInPolyTime f enc encBits) (hp : ComputableInPolyTime p enc encBits)
    (hc : ComputableInPolyTime ct enc encBits) (hl : ComputableInPolyTime L enc (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ version (h a) (d a) (j a) (table a) (f a) (p a) (ct a) (L a))
      enc encBits := by
  have b := ComputableInPolyTime.fst enc encUnary
  have k := ComputableInPolyTime.snd enc encUnary
  have cells := mapWith (pair_time (get_time (hb.comp b) k) (get_time (hc.comp b) k)) id' hl
  exact pair_time (aligned_time hh hd (unary_add' hj (.const 1)) hf hp)
    (pair_time (aligned_time hh hd hj hf hp) (cells.of_enc_eq fun _ ↦ rfl))

theorem patch_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hu : ComputableInPolyTime u enc encUnary)
    (hr : ComputableInPolyTime pairs enc encBits) (ht : ComputableInPolyTime t enc encBits)
    (hf : ComputableInPolyTime f enc encBits) (hp : ComputableInPolyTime p enc encBits)
    (hc : ComputableInPolyTime ct enc encBits) :
    ComputableInPolyTime (fun a ↦ patch (m a) (q a) (h a) (i a) (u a) (pairs a) (t a)
      (f a) (p a) (ct a)) enc encBits := by
  have d := treeDepth_time ht
  have b := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have tab := (poolPublic_time hr).comp b
  have L := row_time (hm.comp b) (hq.comp b) (hh.comp b) (hi.comp b) (hu.comp b) (ht.comp b) tab j
  have v := version_time (hh.comp b) (d.comp b) j tab (hf.comp b) (hp.comp b) (hc.comp b) L
  have vs := (listReverse encBits).comp (mapWith v id' (unary_range' d))
  exact pair_time (aligned_time hh d (.const 0) hf hp) (vs.of_enc_eq fun _ ↦ rfl)

end

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Assignment

end
