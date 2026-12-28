module

public import Proofs.BeeKEMVariants.D1.Tables.HistoryPointer
public import Proofs.BeeKEMVariants.D1.Transport.NameRelay

@[expose] public section

namespace BeeKEMVariants.Dynamic.HistoryPull
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {V : Type}

namespace Named
open Head.LocalName
variable {U Sig : Type} {st : Ledger.State U} {cert : U → Head.Archive U Sig}
  {hs : List (Head.Decode.Header U)} {sign : Head.Sign U Sig}
  {v w : Ptr U} {i : Nat}

variable {D : Directory U Sig}
abbrev Files (U Sig : Type) := Ptr U → Option (Packet U Sig)

structure Published (pool : Packet U Sig → Prop) (files : Files U Sig) : Prop where
  issued : ∀ {v p}, files v = some p → p.id = v ∧ pool p
  serves : ∀ {p}, pool p → ∃ q, files p.id = some q

def Title (D : Directory U Sig) (pool : Packet U Sig → Prop) :=
  ∀ {v p}, D.here v = .held p → p.id = v ∧ pool p

theorem empty : Published (fun _ : Packet U Sig ↦ False) (fun _ ↦ none) :=
  ⟨by simp, by simp⟩

variable [DecidableEq U]

def post (files : Files U Sig) (p : Packet U Sig) :=
  Function.update files p.id (some p)

theorem Published.add {pool : Packet U Sig → Prop} {files : Files U Sig}
    (ok : Published pool files) (p : Packet U Sig) :
    Published (fun u ↦ pool u ∨ u = p) (post files p) := by
  constructor
  · intro v q h
    by_cases eq : v = p.id
    · simp [post,eq] at h
      exact ⟨by rw [eq,← h],.inr h.symm⟩
    rw [post,Function.update_of_ne eq] at h
    exact ⟨(ok.issued h).1,.inl (ok.issued h).2⟩
  · intro q src
    by_cases eq : q.id = p.id
    · exact ⟨p,by simp [post,eq]⟩
    rw [post,Function.update_of_ne eq]
    rcases src with old | rfl
    · exact ok.serves old
    exact (eq rfl).elim

omit [DecidableEq U] in
theorem Published.at_id {pool : Packet U Sig → Prop}
    (pub : Published pool D.get) {p : Packet U Sig} (src : pool p) :
    ∃ q, D.load p.id = some q := by
  cases h : D.here p.id with
  | held u => exact ⟨u,by simp [Source.load,h]⟩
  | absent | reserved => simpa only [Source.load,h] using pub.serves src

theorem main (ok : Public sign st hs cert) (pub : Published (Pool st hs cert) D.get)
    (known : i ∈ st.hist.seen) : ∃ p, D.load (.inl (address st i)) = some p := by
  obtain ⟨h,mem,rfl⟩ := ok.covered i known
  exact pub.at_id (.main mem)

theorem aux (ok : Public sign st hs cert) (pub : Published (Pool st hs cert) D.get)
    (y : U) {k : Nat} (lt : k < (cert y).length) : ∃ p, D.load (.inr (y,k)) = some p := by
  have mem : k ∈ (cert y).map Head.Note.seq := by
    rw [(ok.notes y).sequence,List.mem_reverse,List.mem_range]
    exact lt
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp mem
  have who := ((ok.notes y).readback st.hist.dag p h).2.1
  have win := pub.at_id (.aux h)
  simpa only [Packet.id,note,who] using win

theorem covers (ok : Public sign st hs cert) (pub : Published (Pool st hs cert) D.get)
    {p : Packet U Sig} (src : Pool st hs cert p) (ref : v ∈ p.refs) :
    ∃ q, D.load v = some q := by
  cases src with
  | @main h mem =>
    have o := ok.origins h mem
    simp only [Packet.refs,header,address_author,o.author] at ref
    obtain ⟨r,m,rfl⟩ := List.mem_map.mp ref
    obtain ⟨k,b,rfl⟩ := List.mem_map.mp m
    cases k with
    | real j => exact main ok pub (st.hist.closed _ o.known (o.real j b))
    | note n => exact aux ok pub h.author (o.count n b)
  | @aux y p mem =>
    obtain ⟨lt,who,_,_,safe,_⟩ := (ok.notes y).readback st.hist.dag p mem
    simp only [Packet.refs,note,who] at ref
    obtain ⟨r,m,rfl⟩ := List.mem_map.mp ref
    obtain ⟨k,b,rfl⟩ := List.mem_map.mp m
    cases k with
    | real j => exact main ok pub (st.hist.sub y (safe _ b))
    | note n => exact aux ok pub y (Nat.lt_trans (safe _ b) lt)

theorem verified (ok : Public sign st hs cert) (pub : Published (Pool st hs cert) D.get)
    (localOK : Title D (Pool st hs cert)) : Verified sign st hs cert D := by
  have auth : ∀ {v p}, D.load v = some p → p.id = v ∧ Pool st hs cert p := by
    intro v p hit
    cases h : D.here v with
    | held q =>
      simp [Source.load,h] at hit
      exact localOK (hit ▸ h)
    | absent | reserved =>
      exact pub.issued (by simpa only [Source.load,h] using hit)
  exact ⟨ok,auth,fun hit ref ↦ covers ok pub (auth hit).2 ref⟩

theorem onWire {M : Nat} (sign : Hot.Authorize (Fin M) Sig) (anchor : Fin M)
    (rs : List (Request (Fin M))) {D : Directory (Fin M) Sig}
    (pub : Published (Hot.OnWire sign anchor rs) D.get)
    (localOK : Title D (Hot.OnWire sign anchor rs)) :
    let st := final anchor rs
    let key := Hot.labels sign anchor rs
    Verified key st (publicHeaders key anchor rs) (publicFiles key anchor rs) D ∧
      ∀ i ∈ st.hist.seen, ∃ p, D.load (.inl (address st i)) = some p := by
  rw [Hot.source] at pub localOK
  have ok := actual (Hot.labels sign anchor rs) anchor rs
  exact ⟨verified ok pub localOK,fun _ known ↦ main ok pub known⟩

end Named
end BeeKEMVariants.Dynamic.HistoryPull
