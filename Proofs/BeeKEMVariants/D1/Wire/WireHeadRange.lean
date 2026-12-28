module

public import Proofs.BeeKEMVariants.D1.Wire.WireHeadWidth

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire.Meta

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open PPT Stage

variable {Q M u l : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {α β γ A : Type} (tr : Trace Q M α β γ A)

theorem main_sizes (pub : tr.Posted q a) :
    beforeCount tr q a ≤ M ∧ (tr.frame q).n ≤ M := by
  rw [beforeCount,active_count tr pub]
  exact ⟨(Finset.card_le_univ _).trans_eq (Fintype.card_fin M),
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin M)⟩

theorem link_values {st : Ledger.State (Fin M)} {y : Fin M} {n : ℕ}
    {rs : List Head.Link} (ok : Ledger.Valid st)
    (safe : ∀ r ∈ rs, Head.InScope (st.hist.inbox y) n r)
    (le : st.hist.seen.card + 1 ≤ u) (len : n ≤ u) :
    ∀ x ∈ Head.LocalName.links (Head.LocalName.address st) rs,
      x.elim Prod.snd id ≤ u := by
  intro x mem
  obtain ⟨r,t,rfl⟩ := List.mem_map.mp mem
  cases r with
  | real j => exact (address_seq ok (st.hist.sub y (safe _ t))).trans le
  | note i => exact Nat.le_trans (Nat.le_of_lt (safe _ t)) len

theorem causal_fits (pub : tr.Posted q a) (N : q.val + 2 ≤ u) (m : M+2 ≤ u) :
    Fits u ((heads tr.anchor).put (causal tr q a)) := by
  have seen : (tr.idx q).state.hist.seen.card ≤ q.val := by
    rw [tr.old]
    exact seen_limit tr q.isLt.le
  apply heads_fits _ (by omega)
  · rw [author_count tr pub]
    dsimp only [Ledger.State.count]
    cases (tr.idx q).state.owner with
    | none => simp; omega
    | some x =>
      simp only [Option.elim_some]
      have := (tr.idx q).state.hist.count_le x a.author
      omega
  · have := (causal_budget tr pub).2.1
    have := (main_sizes tr pub).1
    omega
  · rw [prior_links]
    have lens : 2*(station tr q a.author).files.length ≤ q.val := (papers_limit tr q.val a.author).1
    exact link_values (tr.certified q).valid
      (Head.Decode.wire_safe (tracked tr q a.author).valid) (by omega) (by omega)

theorem edit_fits (pub : tr.Posted q a) (N : q.val + 2 ≤ u) (m : 2*M ≤ u) :
    Fits u ((edits tr.anchor).put (actionData tr q a)) := by
  rw [actionData]
  cases src : source tr q a with
  | some v =>
    obtain ⟨_,_,_,permit⟩ := Stage.Index.origin pub
    have old := (tr.certified q).cat.get (x := a.author) (v := v) src
    have lega := (edit_ok q permit old).2
    have nv := Version.size old
    change Fits u (0 :: changes.put (action _ v a))
    exact (fits_cons ..).mpr ⟨Nat.zero_le _,change_fits lega (by omega) (by omega)⟩
  | none =>
    let names := (historyList tr q a).map (Head.LocalName.address (afterState tr q))
    change Fits u (1 :: names.length :: names.flatMap (address tr.anchor).put)
    rw [fits_cons,fits_cons]
    have nl : names.length ≤ M := by
      rw [show names.length = _ from List.length_map _,slots_length tr pub]
      exact (main_sizes tr pub).2
    refine ⟨by omega,by omega,fits_flat ?_⟩
    intro x mem
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    have ok := (tr.sound (q.val+1) q.isLt).valid
    have hit := (Head.LocalName.address_iff ok).mp (slot_address tr pub hj)
    apply address_fits _ (by omega)
    exact (address_seq ok hit.1).trans (Nat.le_trans
      (Nat.add_le_add_right (seen_limit tr q.isLt) 1) N)

theorem detail_fits (pub : tr.Posted q a) (N : q.val + 2 ≤ u) (m : 2*M ≤ u)
    {b : ℕ} (small : b ≤ u) :
    Fits u ((details tr.anchor).put (mainData tr q a b)) := by
  let g := (tr.idx q).state.hist
  let s := g.inbox a.author
  have prior : s.card ≤ u := by
    apply (Finset.card_le_card (g.sub a.author)).trans
    dsimp only [g]
    rw [tr.old]
    exact (seen_limit tr q.isLt.le).trans (by omega)
  have str : Threshold.size g.event s ≤ u :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans prior
  have n := (main_sizes tr pub).2
  change Fits u ((operations tr.anchor).put (operation g a) ++
    s.card :: Threshold.size g.event s :: (tr.frame q).n ::
      ((edits tr.anchor).put (actionData tr q a) ++ [b]))
  simp only [fits_append,fits_cons,fits_nil]
  exact ⟨operation_fits tr.anchor (by omega) g a prior,prior,str,by omega,
    edit_fits tr pub N m,small,trivial⟩

def maxMain (users elapsed data : ℕ) := max data (max (25+5*users) (elapsed+2))

theorem index_upper (pub : tr.Posted q a) (b : ℕ) :
    indexBits tr.anchor (record tr q a b) ≤ width (maxMain M q.val b) := by
  let v := maxMain M q.val b
  have limits : b ≤ v ∧ 25+5*M ≤ v ∧ q.val+2 ≤ v := by
    dsimp only [v,maxMain]
    omega
  apply Fits.bound
  dsimp only [values]
  rw [fits_cons]
  constructor
  · have len := real_fields_bound tr.anchor (causal tr q a) (mainData tr q a b)
    have count := factors_concurrent tr pub
    obtain ⟨old,new⟩ := main_sizes tr pub
    dsimp only [record,mainData] at len ⊢
    unfold factors at count
    omega
  change Fits v ((heads tr.anchor).put (causal tr q a) ++
    1 :: (details tr.anchor).put (mainData tr q a b))
  rw [fits_append,fits_cons]
  exact ⟨causal_fits tr pub limits.2.2 (by omega),by omega,
    detail_fits tr pub limits.2.2 (by omega) limits.1⟩

def maxAux (users elapsed : ℕ) := max users (5+6*elapsed)

theorem body_digits {ps : Head.Archive (Fin M) Unit} {p : Head.Note (Fin M) Unit}
    (mem : p ∈ ps) : p.body.length ≤ Head.digits ps := by
  induction ps with
  | nil => contradiction
  | cons a ps ih =>
    rw [Head.digits]
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.le_add_right _ _
    exact (ih mem).trans (Nat.le_add_left _ _)

theorem aux_upper (last : l ≤ Q) {y : Fin M} {p : Head.Note (Fin M) Unit}
    (mem : p ∈ papers tr l y) (group auth : Word) :
    indexBits tr.anchor (attach (tr.base l).state p group auth).info ≤ width (maxAux M l) := by
  let s := (tr.base l).state
  let v := maxAux M l
  let h := (attach s p group auth).info.header
  have lim : M ≤ v ∧ 5+6*l ≤ v := ⟨le_max_left ..,le_max_right ..⟩
  obtain ⟨lt,_,_,_,safe,_⟩ := (paper_scope tr last y).readback s.hist.dag p mem
  obtain ⟨count,digits⟩ := papers_limit tr l y
  have len : h.refs.length ≤ 2*l := by
    dsimp only [h,attach]
    rw [Head.LocalName.length_links]
    exact (body_digits mem).trans digits
  have num : p.seq ≤ v := by omega
  have hf : Fits v ((heads tr.anchor).put h) := by
    apply heads_fits tr.anchor lim.1 h num (by omega)
    exact link_values (tr.sound l last).valid safe
      ((Nat.add_le_add_right (seen_limit tr last) 1).trans (by omega)) num
  apply Fits.bound
  change Fits v (((fields tr.anchor).put ⟨h,.inl ()⟩).length ::
    ((heads tr.anchor).put h ++ [0]))
  rw [fits_cons,fits_append]
  exact ⟨(note_fields_bound _ _).trans (by omega),hf,by simp⟩

theorem largest_upper (last : l ≤ Q) (group : Word) (tags : Tags M) :
    largest (tr.base l).state tr.anchor group tags (allPapers tr l) ≤ width (maxAux M l) := by
  suffices bound : ∀ ps : Head.Archive (Fin M) Unit, ps ⊆ allPapers tr l →
      largest (tr.base l).state tr.anchor group tags ps ≤ width (maxAux M l) from
    bound _ (List.Subset.refl _)
  intro ps
  induction ps with
  | nil => exact fun _ ↦ Nat.zero_le _
  | cons p ps ih =>
    intro sub
    have hit := sub (List.mem_cons_self ..)
    obtain ⟨y,_,mem⟩ := List.mem_flatMap.mp hit
    rw [largest]
    exact max_le (aux_upper tr last mem group (tags p.signer p.seq))
      (ih (fun _ m ↦ sub (List.mem_cons_of_mem _ m)))

theorem billed_upper (last : l ≤ Q) (group : Word) (tags : Tags M) :
    let ps := allPapers tr l
    billed (tr.base l).state tr.anchor group tags ps ≤ extras group tags ps +
      7*overlaps tr l * width (maxAux M l) :=
  (total_billed tr l group tags).trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (largest_upper tr last group tags)) _)

open IdealSecret

def capacity (users elapsed pk word coeff parents : ℕ) (live : Bool) (group auth : Word) :=
  let b := payload pk word parents live
  contextBits group auth + coeff * width (maxMain users elapsed b) + b

section Limits

variable {z : ℕ} {P : ℕ → Suite} {bits : ℕ → ℕ}
    (t : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)

theorem capacity_bound (pub : t.Posted q a) (k : Code Word) (group auth : Word)
    {coeff parents : ℕ} (c : factors t q a ≤ coeff) (d : (t.frame q).dirty.card ≤ parents) :
    fullPrice t q a k group auth ≤ capacity M q.val k.width (bits z) coeff parents
      a.row.isSome group auth := by
  apply (full_bound t q a k group auth c d).trans
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply (index_upper t pub (keySize t q a k)).trans
  apply width_mono
  apply max_le_max _ (Nat.le_refl _)
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ d) _

theorem capacity_sequential (pub : t.Posted q a) (single : ¬forked t q a)
    (k : Code Word) (group auth : Word) :
    fullPrice t q a k group auth ≤ capacity M q.val k.width (bits z)
      22 (2*Nat.clog 2 ((t.frame q).n+1)) a.row.isSome group auth :=
  capacity_bound t pub k group auth (factors_sequential t pub single) (sequential_dirty t pub single).1

theorem capacity_live (pub : t.Posted q a) (single : ¬forked t q a) (live : a.row.isSome)
    (k : Code Word) (group auth : Word) :
    fullPrice t q a k group auth ≤ capacity M q.val k.width (bits z)
      22 (Nat.clog 2 (t.frame q).n) a.row.isSome group auth :=
  capacity_bound t pub k group auth (factors_sequential t pub single)
    ((sequential_dirty t pub single).2 live)

theorem capacity_concurrent (pub : t.Posted q a) (k : Code Word) (group auth : Word) :
    fullPrice t q a k group auth ≤ capacity M q.val k.width (bits z)
      (25+5*peak t q a) ((t.frame q).n-1) a.row.isSome group auth :=
  capacity_bound t pub k group auth (factors_peak t pub) (frame_cost t pub).2.1

end Limits
end BeeKEMVariants.Dynamic.D1Wire.Meta
