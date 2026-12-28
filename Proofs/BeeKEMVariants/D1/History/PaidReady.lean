module

public import Proofs.BeeKEMVariants.D1.History.PaidLocation

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Paid

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Head.LocalName

variable {Q M i j n k : ℕ} {x : Fin M} {A α β γ Sig : Type}
    {g t : Variants.C1.History (Fin M)} {st ft : Ledger.State (Fin M)}
variable {hs : List (Head.Decode.Header (Fin M))}
    {sign : Head.Sign (Fin M) Sig} {cert : Fin M → Head.Archive (Fin M) Sig}
    {h : Head.Decode.Header (Fin M)} {db out : Cache (Fin M)} {xs : List (Packet (Fin M) Sig)}

abbrev Positions (M : ℕ) := Name (Fin M) → Option (Option ℕ)

def record (st : Ledger.State (Fin M)) (x : Fin M) (a : Name (Fin M)) :=
  (st.index a.1 a.2).map fun i ↦ loc st.hist i x

theorem record_packet (w : Stage.Public Q M α γ) (ok : Ledger.Valid w.idx.state)
    (mem : i ∈ w.idx.state.hist.seen) (x : Fin M) :
    record w.idx.state x (address w.idx.state i) =
      some (packetLoc (w.fetch i) (fun j _ ↦ w.fetch j) x
        (D1Correct.packet_coherent mem x ([] : Stage.Held Unit))) := by
  have idx : w.idx.state.index (address w.idx.state i).1 (address w.idx.state i).2 = some i :=
    (address_iff ok).mpr ⟨mem,rfl⟩
  rw [record,idx,packetLoc_eq w mem x]
  rfl

def received (st : Ledger.State (Fin M)) (x : Fin M) :=
  (st.hist.inbox x).image (address st)

def done (S : Finset (Name (Fin M))) (a : Name (Fin M)) := decide (a ∈ S)

def clear (S : Finset (Name (Fin M))) (table : Positions M) (a : Name (Fin M)) :=
  match table a with
  | none => false
  | some seat => !seat.isSome || done S a

theorem done_iff (ok : Ledger.Valid st) (mem : i ∈ st.hist.seen) :
    done (received st x) (address st i) = true ↔ i ∈ st.hist.inbox x := by
  rw [done,decide_eq_true_eq,received,Finset.mem_image]
  constructor
  · rintro ⟨j,hj,eq⟩
    exact (address_injective ok (st.hist.sub _ hj) mem eq) ▸ hj
  exact fun h ↦ ⟨i,h,rfl⟩

theorem clear_iff (ok : Ledger.Valid st) (locs : Located st.hist) (mem : i ∈ st.hist.seen) :
    clear (received st x) (record st x) (address st i) = true ↔
      (Policy.active st.hist.dag st.hist.event (st.hist.dag.atEvent i) x = true →
        i ∈ st.hist.inbox x) := by
  have idx : st.index (address st i).1 (address st i).2 = some i :=
    (address_iff ok).mpr ⟨mem,rfl⟩
  unfold clear
  simp only [record,idx,Option.map_some,Bool.or_eq_true,Bool.not_eq_true',done_iff ok mem,
    Policy.active_iff,← locs i mem x]
  cases (loc st.hist i x).isSome <;> simp

structure Flags where
  predecessor : Bool
  paid : Bool

def flags (S : Finset (Name (Fin M))) (table : Positions M)
    (xs : List (Packet (Fin M) Sig)) (p : Packet (Fin M) Sig) : Flags :=
  ⟨query (bits (done S) xs) p,query (bits (clear S table) xs) p⟩

def checks (st : Ledger.State (Fin M)) (x : Fin M) (i : ℕ) : Flags :=
  ⟨decide (st.hist.dag.past i ⊆ st.hist.inbox x),
    Policy.paid st.hist.dag st.hist.event (st.hist.inbox x) x i⟩

theorem flags_eq (auth : Public sign st hs cert) (locs : Located st.hist)
    (path : Path (Pool st hs cert) (fun _ ↦ none) xs db)
    (sent : h ∈ hs) (ready : Ready db (headerPacket (Sig := Sig) st h)) (x : Fin M) :
    flags (received st x) (record st x) xs (headerPacket st h) = checks st x h.number := by
  have known := st.hist.closed _ (auth.origins h sent).known
  unfold flags checks
  congr 1
  · rw [Bool.eq_iff_iff,query_iff auth path sent ready,decide_eq_true_eq]
    exact forall_congr' fun j ↦ forall_congr' fun hj ↦ done_iff auth.valid (known hj)
  rw [Bool.eq_iff_iff,query_iff auth path sent ready,Policy.paid,decide_eq_true_eq]
  exact forall_congr' fun j ↦ forall_congr' fun hj ↦ clear_iff auth.valid locs (known hj)

def localRecords (st : Ledger.State (Fin M)) (x : Fin M)
    (xs : List (Packet (Fin M) Sig)) : Positions M :=
  fun a ↦ if a ∈ visible xs then record st x a else none

theorem fold_congr {mark other : Name (Fin M) → Bool}
    (eq : ∀ a ∈ visible xs, mark a = other a) (acc : Bits (Fin M)) :
    xs.foldl (put mark) acc = xs.foldl (put other) acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons p xs ih =>
    have same : self mark p.id = self other p.id := by
      cases p with
      | real h => exact eq h.name (by simp [visible,message])
      | aux _ => rfl
    have tail : ∀ a ∈ visible xs, mark a = other a := by
      intro a ha
      obtain ⟨u,hu,hit⟩ := List.mem_filterMap.mp ha
      exact eq a (List.mem_filterMap.mpr ⟨u,List.mem_cons_of_mem _ hu,hit⟩)
    rw [List.foldl_cons,List.foldl_cons]
    have change : put mark acc p = put other acc p := by rw [put,put,same]
    rw [change]
    exact ih tail _

theorem flags_local (st : Ledger.State (Fin M)) (x : Fin M) (xs : List (Packet (Fin M) Sig))
    (p : Packet (Fin M) Sig) :
    flags (received st x) (localRecords st x xs) xs p =
      flags (received st x) (record st x) xs p := by
  have eq (a) (mem : a ∈ visible xs) :
      clear (received st x) (localRecords st x xs) a = clear (received st x) (record st x) a := by
    rw [clear,clear,localRecords,ite_eq_left mem]
  unfold flags query bits
  rw [fold_congr eq]

theorem visible_known (auth : Public sign st hs cert) (path : Path (Pool st hs cert) db xs out)
    {a : Name (Fin M)} (hit : a ∈ visible xs) :
    ∃ i ∈ st.hist.seen, address st i = a := by
  induction path with
  | nil => simp [visible] at hit
  | cons src _ _ ih =>
    obtain ⟨p,hp,eq⟩ := List.mem_filterMap.mp hit
    rcases List.mem_cons.mp hp with rfl | back
    · cases src with
      | main mem => exact ⟨_,(auth.origins _ mem).known,Option.some.inj eq⟩
      | aux _ => contradiction
    exact ih (List.mem_filterMap.mpr ⟨_,back,eq⟩)

def inspect (db : Cache (Fin M)) (S : Finset (Name (Fin M))) (table : Positions M)
    (xs : List (Packet (Fin M) Sig)) (p : Packet (Fin M) Sig) : Option Flags :=
  if (check db p.refs).1 && (visible xs).all fun a ↦ (table a).isSome
    then some (flags S table xs p) else none

theorem record_known (auth : Public sign st hs cert)
    (path : Path (Pool st hs cert) (fun _ ↦ none) xs db) (x : Fin M) :
    ((visible xs).all fun a ↦ (localRecords st x xs a).isSome) = true := by
  rw [List.all_eq_true]
  intro a ha
  obtain ⟨i,hi,eq⟩ := visible_known auth path ha
  have hit : st.index a.1 a.2 = some i := (address_iff auth.valid).mpr ⟨hi,eq⟩
  rw [localRecords,ite_eq_left ha,record,hit]
  rfl

theorem inspect_eq (auth : Public sign st hs cert) (locs : Located st.hist)
    (path : Path (Pool st hs cert) (fun _ ↦ none) xs db) (sent : h ∈ hs) (x : Fin M) :
    inspect db (received st x) (localRecords st x xs) xs (headerPacket st h) =
      if (check db (headerPacket (Sig := Sig) st h).refs).1
      then some (checks st x h.number) else none := by
  rw [inspect,record_known auth path x,Bool.and_true,flags_local]
  split
  · rename_i full
    rw [flags_eq auth locs path sent ((check_iff _ _).mp full)]
  rfl

theorem inspect_known (auth : Public sign st hs cert) (locs : Located st.hist)
    (path : Path (Pool st hs cert) (fun _ ↦ none) xs db) (sent : h ∈ hs)
    (ready : Ready db (headerPacket (Sig := Sig) st h)) (x : Fin M) :
    inspect db (received st x) (localRecords st x xs) xs (headerPacket st h) =
      some (checks st x h.number) := by
  rw [inspect_eq auth locs path sent,(check_iff _ _).mpr ready,ite_eq_left rfl]

end BeeKEMVariants.Dynamic.D1Paid
end
