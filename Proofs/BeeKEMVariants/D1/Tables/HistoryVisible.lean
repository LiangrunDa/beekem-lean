module

public import Proofs.BeeKEMVariants.D1.Tables.HistoryGraph

@[expose] public section

namespace BeeKEMVariants.Dynamic.HistoryPull
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {V : Type}

namespace Named
open Head.LocalName
variable {U Sig : Type} {st : Ledger.State U} {cert : U → Head.Archive U Sig}
  {hs : List (Head.Decode.Header U)} {sign : Head.Sign U Sig}
  {v w : Ptr U} {i : Nat}

variable {D : Directory U Sig} {done : Ptr U → Bool} {root : Ptr U}

def message : Ptr U → Option (Name U)
  | .inl name => some name
  | .inr _ => none

def noteName : Ptr U → Option (Name U)
  | .inl _ => none
  | .inr name => some name

def messages (z : Result (Ptr U)) := z.order.filterMap message
def notes (z : Result (Ptr U)) := z.order.filterMap noteName

theorem lengths (xs : List (Ptr U)) :
    xs.length = (xs.filterMap message).length + (xs.filterMap noteName).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a <;> simp only [List.length_cons,List.filterMap_cons,message,noteName] <;> omega

variable [DecidableEq U]

theorem Verified.complete (ok : Verified sign st hs cert D) (available : ∃ p, D.load root = some p)
    {done : Ptr U → Bool} {v : Ptr U} (mem : v ∈ (ok.run done root).order) :
    ∃ p, D.load v = some p := by
  rcases (ok.exact_run done root).origin v mem with rfl | ⟨parent,_,edge⟩
  · exact available
  change v ∈ D.refs Packet.refs parent at edge
  cases hit : D.load parent with
  | none => simp [Source.refs,hit] at edge
  | some p =>
    rw [Source.refs,hit,Option.elim_some] at edge
    exact ok.serves hit edge

theorem Verified.message_eq (ok : Verified sign st hs cert D)
    (available : ∃ p, D.load v = some p) :
    message v = (label D st v).map (address st) := by
  obtain ⟨p,hit⟩ := available
  obtain ⟨eq,src⟩ := ok.auth hit
  rw [label,hit]
  subst v
  cases src with
  | @main h mem =>
    have tag := number_at ok.publicData.valid (ok.publicData.origins h mem).known
    simp only [Packet.id,header,message,Option.bind_some,tag,Option.map_some]
  | aux => rfl

theorem Verified.names_eq (ok : Verified sign st hs cert D) (done : Ptr U → Bool)
    (available : ∃ p, D.load root = some p) :
    let z := ok.run done root
    messages z = (z.order.filterMap (label D st)).map (address st) := by
  have each : ∀ v ∈ (ok.run done root).order,
      message v = (label D st v).map (address st) :=
    fun _ h ↦ ok.message_eq (ok.complete available h)
  dsimp only [messages]
  rw [List.map_filterMap]
  exact List.filterMap_congr rfl each

theorem Verified.lengths (ok : Verified sign st hs cert D)
    {s : View} (old : Processed ok.atlas done s) (known : i ∈ st.hist.seen)
    (available : ∃ p, D.load (.inl (address st i)) = some p) :
    let z := ok.run done (.inl (address st i))
    let h := (st.hist.dag.atEvent i \ s).card
    (messages z).length = h ∧ z.order.length = h + (notes z).length := by
  have top := (ok.local_order old known available).1
  let z := ok.run done (.inl (address st i))
  have len : (messages z).length = (st.hist.dag.atEvent i \ s).card := by
    rw [ok.names_eq done available,List.length_map,← top.listed,
      List.toFinset_card_of_nodup top.nodup]
  exact ⟨len,(Named.lengths z.order).trans (congrArg (· + (notes z).length) len)⟩

theorem Verified.path_of_adds (ok : Verified sign st hs cert D)
    {xs : List (Ptr U)} {finish : Ptr U → Bool} (order : Adds ok.graph done xs finish)
    (available : ∀ v ∈ xs, ∃ p, D.load v = some p)
    {cache : Cache U} (before : ∀ v, done v = true → Known cache v) :
    ∃ after, Path (Pool st hs cert) cache (xs.filterMap D.load) after ∧
      ∀ v, finish v = true → Known after v := by
  induction order generalizing cache with
  | nil => exact ⟨_,.nil _,before⟩
  | @cons done finish v xs _ ready _ ih =>
    obtain ⟨p,hit⟩ := available _ List.mem_cons_self
    obtain ⟨id,src⟩ := ok.auth hit
    have refs : ok.graph.refs v = p.refs := by
      change D.refs Packet.refs v = _
      rw [Source.refs,hit]
      rfl
    rw [refs] at ready
    have step : Head.LocalName.receive cache p = some (store cache p) :=
      receive_iff.mpr ⟨fun u m ↦ before u (ready u m),rfl⟩
    have known (u : Ptr U) (mark : marked done v u = true) : Known (store cache p) u := by
      rcases (marked_iff ..).mp mark with earlier | rfl
      · exact (store_le cache p).known (before _ earlier)
      rw [← id]
      exact store_known _ _
    obtain ⟨out,path,last⟩ := ih (fun u h ↦ available u (List.mem_cons_of_mem _ h)) known
    rw [List.filterMap_cons,hit]
    exact ⟨out,.cons src step path,last⟩

theorem Verified.packet_path (ok : Verified sign st hs cert D)
    (available : ∃ p, D.load root = some p)
    {cache : Cache U} (before : ∀ v, done v = true → Known cache v) :
    let z := ok.run done root
    ∃ after, Path (Pool st hs cert) cache (z.order.filterMap D.load) after ∧
      ∀ v, z.done v = true → Known after v :=
  ok.path_of_adds (ok.exact_run _ _).schedule (fun _ h ↦ ok.complete available h) before

end Named
end BeeKEMVariants.Dynamic.HistoryPull
