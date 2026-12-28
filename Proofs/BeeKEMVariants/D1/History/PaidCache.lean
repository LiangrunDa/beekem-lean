module

public import Proofs.BeeKEMVariants.D1.Transport.NameReplay

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Paid

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Head.LocalName

variable {U Sig : Type} [DecidableEq U]
    {db out : Cache U} {p : Packet U Sig} {v : Values U}
    {xs : List (Packet U Sig)} {pool : Packet U Sig → Prop}

abbrev Bits (U : Type) := Ptr U → Bool

def self (mark : Name U → Bool) : Ptr U → Bool
  | .inl a => mark a
  | .inr _ => true

def put (mark : Name U → Bool) (prev : Bits U) (p : Packet U Sig) : Bits U :=
  Function.update prev p.id (self mark p.id && p.refs.all prev)

def bits (mark : Name U → Bool) (xs : List (Packet U Sig)) : Bits U :=
  xs.foldl (put mark) (fun _ ↦ false)

def Accurate (mark : Name U → Bool) (db : Cache U) (acc : Bits U) (v : Values U) : Prop :=
  ∀ k, Known db k → (acc k = true ↔ ∀ a ∈ v k, mark a = true)

variable {mark : Name U → Bool} {acc : Bits U}

theorem Accurate.refs (ok : Accurate mark db acc v) {rs : List (Ptr U)}
    (ready : ∀ k ∈ rs, Known db k) :
    rs.all acc = true ↔ ∀ a ∈ gather v rs, mark a = true := by
  induction rs with
  | nil => simp [gather]
  | cons k ks ih =>
    have tail := ih (fun u hu ↦ ready u (List.mem_cons_of_mem _ hu))
    rw [List.all_cons,Bool.and_eq_true,ok k (ready k (List.mem_cons_self ..)),tail,gather]
    constructor
    · rintro ⟨left,right⟩ a ha
      exact (Finset.mem_union.mp ha).elim (left a) (right a)
    exact fun all ↦ ⟨fun a h ↦ all _ (Finset.mem_union_left _ h),
      fun a h ↦ all _ (Finset.mem_union_right _ h)⟩

theorem Accurate.put (ok : Accurate mark db acc v) (ready : Ready db p)
    (good : Head.LocalName.Correct v p) :
    Accurate mark (store db p) (D1Paid.put mark acc p) v := by
  intro k hit
  by_cases same : k = p.id
  · subst k
    rw [D1Paid.put,Function.update_self,Bool.and_eq_true,ok.refs ready,good]
    cases p.id <;> simp [self,close]
  rw [D1Paid.put,Function.update_of_ne same]
  apply ok
  obtain ⟨rs,hit⟩ := hit
  refine ⟨rs,?_⟩
  unfold store at hit
  split at hit
  · exact hit
  rwa [Function.update_of_ne same] at hit

theorem accumulate (path : Path pool db xs out)
    (ok : Accurate mark db acc v) (auth : ∀ p, pool p → Head.LocalName.Correct v p) :
    Accurate mark out (xs.foldl (put mark) acc) v := by
  induction path generalizing acc with
  | nil => exact ok
  | cons src step _ ih =>
    obtain ⟨ready,rfl⟩ := receive_iff.mp step
    exact ih (ok.put ready (auth _ src))

variable {st : Ledger.State U} {sign : Head.Sign U Sig} {hs : List (Head.Decode.Header U)}
    {cert : U → Head.Archive U Sig}

theorem accurate (auth : Public sign st hs cert)
    (path : Path (Pool st hs cert) (fun _ ↦ none) xs db) (mark : Name U → Bool) :
    Accurate mark db (bits mark xs) (expected st cert) :=
  accumulate path (by simp [Accurate,Known]) auth.correct

def query (acc : Bits U) (p : Packet U Sig) : Bool := p.refs.all acc

def headerPacket (st : Ledger.State U) (h : Head.Decode.Header U) : Packet U Sig :=
  .real (header (address st) h)

theorem strict (auth : Public sign st hs cert) {h : Head.Decode.Header U} (sent : h ∈ hs) :
    gather (expected st cert) (headerPacket (Sig := Sig) st h).refs =
      (st.hist.dag.past h.number).image (address st) := by
  have ok := auth.origins h sent
  have safe := fun j m ↦ st.hist.closed _ ok.known (ok.real j m)
  simp only [headerPacket,Packet.refs,header,address_author,ok.author]
  rw [gather_expansion auth.valid cert _ safe,ok.past]

theorem query_iff (auth : Public sign st hs cert)
    (path : Path (Pool st hs cert) (fun _ ↦ none) xs db)
    {h : Head.Decode.Header U} (sent : h ∈ hs)
    (ready : Ready db (headerPacket (Sig := Sig) st h)) (mark : Name U → Bool) :
    query (bits mark xs) (headerPacket (Sig := Sig) st h) = true ↔
      ∀ j ∈ st.hist.dag.past h.number, mark (address st j) = true := by
  rw [query,(accurate auth path mark).refs ready,strict auth sent]
  exact Finset.forall_mem_image

theorem schedule (auth : Public sign st hs cert) {h : Head.Decode.Header U} (sent : h ∈ hs)
    {ids : List ℕ} (top : Boundary.Topo st.hist.dag (st.hist.dag.past h.number) ids) :
    ∃ xs db, Path (Pool st hs cert) (fun _ ↦ none) xs db ∧
      visible xs = ids.map (address st) ∧
      Ready db (headerPacket (Sig := Sig) st h) := by
  have ok := auth.origins _ sent
  obtain ⟨xs,db,path,vis,installed⟩ := auth.schedule (st.hist.closed _ ok.known)
    (st.hist.dag.past_closed h.number) top
  obtain ⟨tail,before,eq,signed,safe,_⟩ := ok.old
  have inside : ∀ p ∈ before, p ∈ cert h.author := by
    intro p hp
    rw [eq]
    exact List.mem_append_right _ hp
  obtain ⟨ys,out,more,hidden,aux⟩ := attach hs signed inside installed
  refine ⟨xs ++ ys,out,path.append more,?_,?_⟩
  · rw [visible_append,vis,hidden,List.append_nil]
  change ∀ k ∈ (links (address st) h.refs).map (ptr (address st h.number).1), Known out k
  rw [address_author,ok.author]
  exact references_ready safe (installed.later more.le) aux

end BeeKEMVariants.Dynamic.D1Paid
end
