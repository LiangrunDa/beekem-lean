module

public import Proofs.BeeKEMVariants.D1.Tables.HistoryAtlas

@[expose] public section

namespace BeeKEMVariants.Dynamic.HistoryPull
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {V : Type}

namespace Named
open Head.LocalName
variable {U Sig : Type} {st : Ledger.State U} {cert : U → Head.Archive U Sig}
  {hs : List (Head.Decode.Header U)} {sign : Head.Sign U Sig}
  {v w : Ptr U} {i : Nat}

abbrev Directory (U Sig : Type) := Source (Ptr U) (Packet U Sig)

variable {D : Directory U Sig}

def tier : Ptr U → Nat
  | .inl _ => 0
  | .inr (_,n) => n+1

variable [DecidableEq U]

structure Verified (sign : Head.Sign U Sig) (st : Ledger.State U)
    (hs : List (Head.Decode.Header U)) (cert : U → Head.Archive U Sig) (D : Directory U Sig) : Prop where
  publicData : Public sign st hs cert
  auth : ∀ {v p}, D.load v = some p → p.id = v ∧ Pool st hs cert p
  serves : ∀ {v p w}, D.load v = some p → w ∈ p.refs → ∃ q, D.load w = some q

def number (st : Ledger.State U) : Ptr U → Option Nat
  | .inl (x,n) => st.index x n
  | .inr _ => none

def raw (st : Ledger.State U) (cert : U → Head.Archive U Sig) : Ptr U → View
  | .inl (x,n) => (st.index x n).elim ∅ st.hist.dag.atEvent
  | .inr (x,n) => Head.archive st.hist.dag (cert x) n

def label (D : Directory U Sig) (st : Ledger.State U) (v : Ptr U) :=
  (D.load v).bind fun _ ↦ number st v

def meaning (D : Directory U Sig) (st : Ledger.State U) (cert : U → Head.Archive U Sig) (v : Ptr U) :=
  (D.load v).elim ∅ fun _ ↦ raw st cert v

theorem number_at (ok : Ledger.Valid st) (known : i ∈ st.hist.seen) :
    number st (.inl (address st i)) = some i :=
  (address_iff ok).mpr ⟨known,rfl⟩

theorem tag_at (ok : Ledger.Valid st) (eq : label D st v = some i) :
    i ∈ st.hist.seen ∧ v = .inl (address st i) := by
  obtain ⟨p,_,hit⟩ := Option.bind_eq_some_iff.mp eq
  cases v with
  | inr _ => contradiction
  | inl a =>
    obtain ⟨mem,name⟩ := (address_iff ok).mp hit
    exact ⟨mem,congrArg Sum.inl name.symm⟩

theorem raw_at (ok : Ledger.Valid st) (known : i ∈ st.hist.seen) :
    raw st cert (.inl (address st i)) = st.hist.dag.atEvent i := by
  have eq := number_at ok known
  change (number st (.inl (address st i))).elim ∅ _ = _
  rw [eq]
  rfl

theorem gather_direct (ok : Ledger.Valid st) (author : U) {rs : List Head.Link}
    (valid : ∀ j, Head.Link.real j ∈ rs → j ∈ st.hist.seen) :
    gather (raw st cert) ((links (address st) rs).map (ptr author)) =
      Head.expand st.hist.dag (Head.archive st.hist.dag (cert author)) rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have tail := ih fun j hj ↦ valid j (List.mem_cons_of_mem _ hj)
    cases r with
    | real j =>
      have value : raw st cert (.inl (address st j)) = _ := raw_at ok (valid j List.mem_cons_self)
      simp only [links,List.map_cons,link,ptr,gather,Head.expand,Head.read,value]
      exact congrArg _ tail
    | note n =>
      simp only [links,List.map_cons,link,ptr,gather,Head.expand,Head.read]
      exact congrArg _ tail

def Shape (d : DAG) (tag : Ptr U → Option Nat) (cover : Ptr U → View)
    (v : Ptr U) (rs : List (Ptr U)) : Prop :=
  match tag v with
  | some i => cover v = d.atEvent i ∧ gather cover rs = d.past i
  | none => cover v = gather cover rs ∧ ∀ u ∈ rs, tier u < tier v

theorem direct (ok : Public sign st hs cert) {p : Packet U Sig} (src : Pool st hs cert p) :
    Shape st.hist.dag (number st) (raw st cert) p.id p.refs := by
  cases src with
  | @main h mem =>
    have origin := ok.origins h mem
    have valid := fun j m ↦ st.hist.closed _ origin.known (origin.real j m)
    simp only [Shape,Packet.id,Packet.refs,header,number_at ok.valid origin.known,
      raw_at ok.valid origin.known,address_author,origin.author]
    exact ⟨trivial,(gather_direct ok.valid h.author valid).trans origin.past⟩
  | @aux y p mem =>
    obtain ⟨_,who,_,_,safe,same⟩ := (ok.notes y).readback st.hist.dag p mem
    have valid := fun j m ↦ st.hist.sub y (safe (Head.Link.real j) m)
    simp only [Shape,Packet.id,Packet.refs,note,who,number]
    constructor
    · rw [raw,same,gather_direct ok.valid y valid]
    intro u hu
    obtain ⟨r,m,rfl⟩ := List.mem_map.mp hu
    obtain ⟨k,inBody,rfl⟩ := List.mem_map.mp m
    cases k with
    | real j => exact Nat.zero_lt_succ _
    | note n => exact Nat.succ_lt_succ (safe _ inBody)

theorem gather_same {xs : List (Ptr U)}
    (available : ∀ v ∈ xs, ∃ p, D.load v = some p) :
    gather (meaning D st cert) xs = gather (raw st cert) xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨p,hit⟩ := available y List.mem_cons_self
    rw [gather,gather,ih (fun v m ↦ available _ (List.mem_cons_of_mem _ m))]
    rw [meaning,hit]
    rfl

theorem Verified.shape (ok : Verified sign st hs cert D) (v : Ptr U) :
    Shape st.hist.dag (label D st) (meaning D st cert) v (D.refs Packet.refs v) := by
  cases hit : D.load v with
  | none => simp [Shape,meaning,label,Source.refs,hit,gather]
  | some p =>
    obtain ⟨eq,src⟩ := ok.auth hit
    have rawData := direct ok.publicData src
    rw [eq] at rawData
    have every : ∀ w ∈ p.refs, ∃ q, D.load w = some q := fun _ m ↦ ok.serves hit m
    have same : meaning D st cert v = raw st cert v := by rw [meaning,hit]; rfl
    have num : label D st v = number st v := by rw [label,hit]; rfl
    unfold Shape at *
    rw [num,same,Source.refs,hit,Option.elim_some,gather_same every]
    exact rawData

end Named
end BeeKEMVariants.Dynamic.HistoryPull
