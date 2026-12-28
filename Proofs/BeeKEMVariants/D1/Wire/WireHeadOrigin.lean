module

public import Proofs.BeeKEMVariants.D1.Wire.WireHeadArchive

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire.Meta

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open PPT Stage

variable {Q M i n m : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)} {y : Fin M}
    {α β γ A : Type} (tr : Trace Q M α β γ A)

def original (q : Fin Q) (a : Variants.C1.Event (Fin M)) : Head.Decode.Header (Fin M) :=
  ⟨a.author,(tr.idx q).state.hist.rank,(station tr q a.author).top.wire⟩

theorem headers_snoc (s : Ledger.State (Fin M)) (u : Head.Decode.Stations (Fin M) Unit)
    (rs : List (Request (Fin M))) (r : Request (Fin M)) :
    Head.Decode.headers (token M) s u (rs ++ [r]) =
      Head.Decode.headers (token M) s u rs ++ Head.Decode.emit (Ledger.run s rs)
        (fun x ↦ Head.Trace.drive (token M) x s (u x) rs) r := by
  induction rs generalizing s u with
  | nil => simp [Head.Decode.headers,Head.Trace.drive]
  | cons x xs ih =>
    simp only [List.cons_append,Head.Decode.headers,ih,List.append_assoc]
    rfl

theorem headers_step (q : Fin Q) :
    archiveHeaders tr (q.val+1) = archiveHeaders tr q.val ++
      match (tr.idx q).event (tr.cmd q) with
      | some a => [original tr q a]
      | none => [] := by
  rw [archiveHeaders,Head.LocalName.publicHeaders,requests,dite_eq_left q.isLt]
  cases tr.cmd q with
  | inl _ => simp [Stage.Index.event,Stage.Index.plan,archiveHeaders,Head.LocalName.publicHeaders]
  | inr r =>
    dsimp only
    rw [headers_snoc,requests_run tr _ q.isLt.le,← tr.old]
    dsimp only [Stage.Index.event,Stage.Index.plan,Head.Decode.emit]
    cases Ledger.plan (tr.idx q).state r <;> rfl

theorem original_iff (last : n ≤ Q) (h : Head.Decode.Header (Fin M)) :
    h ∈ archiveHeaders tr n ↔
      ∃ q : Fin Q, q.val < n ∧ ∃ a, tr.Posted q a ∧ h = original tr q a := by
  induction n with
  | zero =>
    change h ∈ ([] : List (Head.Decode.Header (Fin M))) ↔ _
    simp
  | succ n ih =>
    let u : Fin Q := ⟨n,last⟩
    have step : archiveHeaders tr (n+1) = _ := headers_step tr u
    rw [step,List.mem_append,ih (Nat.le_of_succ_le last)]
    constructor
    · rintro (⟨q,lt,a,pub,eq⟩ | head)
      · exact ⟨q,Nat.lt_succ_of_lt lt,a,pub,eq⟩
      cases pub : (tr.idx u).event (tr.cmd u) with
      | none => rw [pub] at head; contradiction
      | some a =>
        rw [pub] at head
        exact ⟨u,Nat.lt_succ_self n,a,pub,List.mem_singleton.mp head⟩
    rintro ⟨q,lt,a,pub,rfl⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with before | now
    · exact .inl ⟨q,before,a,pub,rfl⟩
    have same : q = u := Fin.ext now
    subst q
    right
    rw [show (tr.idx u).event (tr.cmd u) = some a from pub]
    exact List.mem_singleton.mpr rfl

theorem causal_stable (pub : tr.Posted q a) (later : q.val < n) (last : n ≤ Q) :
    Head.LocalName.header (Head.LocalName.address (tr.base n).state) (original tr q a) =
      causal tr q a := by
  have le := tr.later (show q.val+1 ≤ n from later) last
  change Ledger.Progress (afterState tr q) _ at le
  have now : (original tr q a).number ∈ (afterState tr q).hist.seen := by
    rw [history_eq tr pub]
    exact Finset.mem_insert_self ..
  have stable {j : ℕ} (h : j ∈ (afterState tr q).hist.seen) := Head.LocalName.address_stable (tr.sound (q.val+1) q.isLt).valid le h
  have old : Head.LocalName.links (Head.LocalName.address (tr.base n).state) (original tr q a).refs =
      Head.LocalName.links (Head.LocalName.address (afterState tr q)) (original tr q a).refs := by
    apply Head.LocalName.Hot.links_congr
    intro j mem
    apply stable
    exact (tr.log_inc q).hist.seen ((tr.idx q).state.hist.sub a.author
      (Head.Decode.wire_safe (tracked tr q a.author).valid _ mem))
  rw [Head.LocalName.header,stable now,old]
  rfl

theorem archive_real (pub : tr.Posted q a) (later : q.val < n) (last : n ≤ Q) :
    pool tr n (.real (causal tr q a)) := by
  rw [← causal_stable tr pub later last]
  exact .main ((original_iff tr last _).mpr ⟨q,later,a,pub,rfl⟩)

theorem retain (le : n ≤ m) (last : m ≤ Q) (y : Fin M) :
    papers tr n y ⊆ papers tr m y := by
  induction le with
  | refl => exact List.Subset.refl _
  | @step u _ ih =>
    let q : Fin Q := ⟨u,last⟩
    apply List.Subset.trans (ih (by omega))
    change (station tr q y).files ⊆ (afterStation tr q y).files
    by_cases h : ∀ i, (tr.idx q).plan (tr.cmd q) ≠ .receive y i
    · rw [quiet tr q y h]
    obtain ⟨i,got⟩ := not_forall_not.mp h
    rcases received tr got with same | ⟨_,_,_,eq⟩
    · rw [same]
    rw [eq]
    exact List.subset_cons_of_subset _ (List.Subset.refl _)

theorem archive_later (got : (tr.idx q).plan (tr.cmd q) = .receive y i)
    (later : q.val < n) (last : n ≤ Q)
    {p : Head.Note (Fin M) Unit} (mem : p ∈ (afterStation tr q y).files) (group auth : Word) :
    pool tr n (cachePacket (attach (tr.idx q).state p group auth)) := by
  have le : q.val+1 ≤ n := later
  rw [← received_stable tr got mem,afterState,← stored_stable tr le last (y := y) mem]
  exact archive_aux tr (y := y) (retain tr le last y mem) group auth

theorem inserted (last : n ≤ Q) (p : Head.Note (Fin M) Unit) (mem : p ∈ papers tr n y) :
    ∃ q : Fin Q, q.val < n ∧ ∃ i rs, (tr.idx q).plan (tr.cmd q) = .receive y i ∧
      (afterStation tr q y).files = issued tr q y rs :: (station tr q y).files ∧
      p = issued tr q y rs := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    let q : Fin Q := ⟨n,last⟩
    by_cases old : p ∈ papers tr n y
    · obtain ⟨u,lt,rest⟩ := ih (Nat.le_of_succ_le last) old
      exact ⟨u,Nat.lt_succ_of_lt lt,rest⟩
    change p ∈ (afterStation tr q y).files at mem
    change p ∉ (station tr q y).files at old
    by_cases h : ∀ i, (tr.idx q).plan (tr.cmd q) ≠ .receive y i
    · rw [quiet tr q y h] at mem
      exact (old mem).elim
    obtain ⟨i,got⟩ := not_forall_not.mp h
    rcases received tr got with same | ⟨rs,_,_,eq⟩
    · rw [same] at mem
      exact (old mem).elim
    rw [eq,List.mem_cons] at mem
    exact ⟨q,Nat.lt_succ_self n,i,rs,got,eq,mem.resolve_right old⟩

theorem replay_past (last : n ≤ Q)
    {xs : List (Head.LocalName.Packet (Fin M) Unit)} {out : Head.LocalName.Cache (Fin M)}
    (path : Head.LocalName.Path (pool tr n) (fun _ ↦ none) xs out)
    (known : i ∈ (tr.base n).state.hist.seen)
    (here : Head.LocalName.Known out (.inl (Head.LocalName.address (tr.base n).state i))) :
    let st := (tr.base n).state
    let name := Head.LocalName.address st i
    (Head.LocalName.replay xs (.inl name)).erase name =
      (st.hist.dag.past i).image (Head.LocalName.address st) := by
  have eq : (tr.base n).state = Head.LocalName.final tr.anchor (requests tr n) :=
    (requests_run tr n last).symm
  unfold pool at path
  rw [eq] at path known here ⊢
  exact Head.LocalName.any_delivery (token M) tr.anchor (requests tr n) path known here

end BeeKEMVariants.Dynamic.D1Wire.Meta
