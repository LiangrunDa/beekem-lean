module

public import Proofs.BeeKEMVariants.D1.History.PaidPermit

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Paid

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Head.LocalName

variable {Q M i j n k : ℕ} {x : Fin M} {A α β γ Sig : Type}
    {g t : Variants.C1.History (Fin M)} {st ft : Ledger.State (Fin M)}
variable {hs : List (Head.Decode.Header (Fin M))}
    {sign : Head.Sign (Fin M) Sig} {cert : Fin M → Head.Archive (Fin M) Sig}
    {h : Head.Decode.Header (Fin M)} {db : Cache (Fin M)} {xs : List (Packet (Fin M) Sig)}

theorem record_stable (later : Ledger.Progress st ft) {a : Name (Fin M)}
    {p : Option ℕ} (known : record st x a = some p) : record ft x a = some p := by
  obtain ⟨i,idx,rfl⟩ := Option.map_eq_some_iff.mp known
  rw [record,later.index idx,Option.map_some,loc_stable later.hist (Ledger.index_sound idx).1]

theorem received_mono (ok : Ledger.Valid st) (later : Ledger.Progress st ft) (x : Fin M) :
    received st x ⊆ received ft x := by
  intro a ha
  obtain ⟨i,got,rfl⟩ := Finset.mem_image.mp ha
  exact Finset.mem_image.mpr ⟨i,later.hist.inbox _ got,
    address_stable ok later (st.hist.sub _ got)⟩

theorem done_mono (ok : Ledger.Valid st) (later : Ledger.Progress st ft) (x : Fin M)
    (a : Name (Fin M)) (yes : done (received st x) a) : done (received ft x) a :=
  decide_eq_true (received_mono ok later x (of_decide_eq_true yes))

theorem clear_mono (ok : Ledger.Valid st) (later : Ledger.Progress st ft) (x : Fin M)
    (a : Name (Fin M)) (yes : clear (received st x) (record st x) a) :
    clear (received ft x) (record ft x) a := by
  cases old : record st x a with
  | none => simp [clear,old] at yes
  | some seat =>
    rw [clear,record_stable later old]
    rw [clear,old] at yes
    simp only [Bool.or_eq_true] at yes ⊢
    exact yes.imp_right (done_mono ok later x a)

theorem fold_mono {mark other : Name (Fin M) → Bool}
    (up : ∀ a, mark a → other a) {left right : Bits (Fin M)}
    (inc : ∀ k, left k → right k) (xs : List (Packet (Fin M) Sig)) :
    ∀ k, xs.foldl (put mark) left k → xs.foldl (put other) right k := by
  induction xs generalizing left right with
  | nil => exact inc
  | cons p xs ih =>
    rw [List.foldl_cons,List.foldl_cons]
    apply ih
    intro k
    unfold put
    by_cases same : k = p.id
    · rw [same,Function.update_self,Function.update_self,Bool.and_eq_true,Bool.and_eq_true,
        List.all_eq_true,List.all_eq_true]
      rintro ⟨mine,prior⟩
      refine ⟨?_,fun a ha ↦ inc a (prior a ha)⟩
      cases h : p.id with
      | inl a =>
        rw [h] at mine
        exact up a mine
      | inr _ => rfl
    rw [Function.update_of_ne same,Function.update_of_ne same]
    exact inc k

theorem query_mono {mark other : Name (Fin M) → Bool}
    (up : ∀ a, mark a → other a) (xs : List (Packet (Fin M) Sig)) (p : Packet (Fin M) Sig) :
    query (bits mark xs) p → query (bits other xs) p := by
  rw [query,query,List.all_eq_true,List.all_eq_true]
  exact fun all k hk ↦ fold_mono up (left := fun _ ↦ false) (right := fun _ ↦ false)
    (fun _ h ↦ h) xs k (all k hk)

theorem flags_mono (ok : Ledger.Valid st) (later : Ledger.Progress st ft)
    (x : Fin M) (xs : List (Packet (Fin M) Sig)) (p : Packet (Fin M) Sig) :
    let a := flags (received st x) (localRecords st x xs) xs p
    let b := flags (received ft x) (localRecords ft x xs) xs p
    (a.predecessor → b.predecessor) ∧ (a.paid → b.paid) := by
  dsimp only
  rw [flags_local,flags_local]
  exact ⟨query_mono (done_mono ok later x) xs p,query_mono (clear_mono ok later x) xs p⟩

theorem ready_paid (ready : Policy.ready g.dag g.event g.seen g.inbox i x) :
    Policy.paid g.dag g.event (g.inbox x) x i := by
  simp only [Policy.ready,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ready
  rcases ready.2 with ⟨_,full⟩ | ⟨paid,_⟩
  · rw [Policy.paid,decide_eq_true_eq]
    exact fun j hj _ ↦ full hj
  exact paid

theorem paid_iff :
    Policy.paid g.dag g.event (g.inbox x) x i = true ↔
      ∀ j ∈ g.dag.past i \ g.inbox x, ¬ Active g.dag g.event (g.dag.atEvent j) x := by
  simp only [Policy.paid,decide_eq_true_eq,Policy.active_iff,Finset.mem_sdiff]
  constructor
  · exact fun ok j hj active ↦ hj.2 (ok j hj.1 active)
  intro ok j hj active
  by_contra miss
  exact ok j ⟨hj,miss⟩ active

theorem flags_later (auth : Public sign st hs cert)
    (path : Path (Pool st hs cert) (fun _ ↦ none) xs db) (sent : h ∈ hs)
    (ready : Ready db (headerPacket (Sig := Sig) st h)) (x : Fin M)
    (later : Ledger.Progress st ft) (valid : Ledger.Valid ft) (locs : Located ft.hist) :
    flags (received ft x) (localRecords ft x xs) xs (headerPacket st h) =
      checks ft x h.number := by
  have hi := (auth.origins _ sent).known
  have same := later.hist.past _ hi
  rw [flags_local]
  unfold flags checks Policy.paid
  rw [same]
  congr 1
  · rw [Bool.eq_iff_iff,query_iff auth path sent ready,decide_eq_true_eq]
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    have known := st.hist.closed _ hi hj
    rw [← address_stable auth.valid later known]
    exact done_iff valid (later.hist.seen known)
  rw [Bool.eq_iff_iff,query_iff auth path sent ready,decide_eq_true_eq]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  have known := st.hist.closed _ hi hj
  rw [← address_stable auth.valid later known]
  exact clear_iff valid locs (later.hist.seen known)

theorem no_skip {req : Request (Fin M)} (hit : Ledger.plan st req = .receive x i)
    (later : (Ledger.step st req).hist.Extends t)
    (new : j ∈ (Ledger.step st req).hist.inbox x \ st.hist.inbox x) (prior : j ≠ i) :
    ¬ Active t.dag t.event (t.dag.atEvent j) x := by
  obtain ⟨_,ready,known,_,_,merged⟩ := Ledger.receive_origin hit
  rw [merged] at new
  obtain ⟨now,miss⟩ := Finset.mem_sdiff.mp new
  have past := (Finset.mem_insert.mp ((Finset.mem_union.mp now).resolve_left miss)).resolve_left prior
  have old := st.hist.closed i known past
  have ext := (Ledger.step_extends st req).trans later
  rw [ext.active_event old]
  exact paid_iff.mp (ready_paid ready) _ (Finset.mem_sdiff.mpr ⟨past,miss⟩)

end BeeKEMVariants.Dynamic.D1Paid
end
