module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryPrefix

@[expose] public section

namespace BeeKEMVariants.Dynamic.Delivery

open Proofs.BeeKEM.Security.PPT (Word)
open Proofs.BeeKEM.Variants.C1.Head.LocalName
open D1Wire Directory

variable {M b : ℕ} {x : Fin M} {k : Code Word} {pool : Frame M → Prop}
    {s : IndexState M} {d : Store M} {vs : List (Frame M)} {v w : Frame M}
    {h : Handle} {a : Directory.Record M Unit}
variable {f : Codec.Field k} {auth : Meta.Auth M} {fee : Fee M} {group : Word}

def Authenticated (pool : Frame M → Prop) (x : Fin M) (auth : Meta.Auth M)
    (group u : Word) : Prop :=
  ∃ v, pool v ∧ Meta.accept x auth group u = some v

def Priced (pool : Frame M → Prop) (x : Fin M) (f : Codec.Field k) (b : ℕ) : Prop :=
  ∀ v, pool v → Codec.Service f b v (Meta.keyPackets k b v).1 (Meta.encode x v)
    (8000*(Meta.encode x v).length)

variable {us : List Word} {ws : List (Frame M)}

theorem unpacked (prices : Priced pool x f b)
    (legit : ∀ u ∈ us, Authenticated pool x auth group u) :
    ∃ ws, packets x ws = us ∧ (∀ v ∈ ws, pool v) ∧
      ∀ v ∈ ws, Certified x f b auth group v := by
  induction us with
  | nil => exact ⟨[],rfl,by simp,by simp⟩
  | cons u us ih =>
    obtain ⟨v,made,hit⟩ := legit _ (List.mem_cons_self ..)
    obtain ⟨⟨⟨fit,eq⟩,signed⟩,same⟩ := (Meta.accept_iff ..).mp hit
    obtain ⟨vs,all,members,valid⟩ := ih (fun _ h ↦ legit _ (List.mem_cons_of_mem _ h))
    refine ⟨v :: vs,congrArg₂ List.cons eq all,?_,?_⟩
    · intro w mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact made
      exact members w old
    intro w mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact ⟨fit,same,signed,prices _ made⟩
    exact valid w old

theorem original_list (valid : ∀ v ∈ ws, Certified x f b auth group v) :
    let us := packets x ws
    let res := (Codec.receiveAll x f b auth group us).val.1
    res = us.map (Meta.unpack x auth group k b) ∧
      res = ws.map (fun v ↦ some (expected x k b v).content) := by
  induction ws with
  | nil => exact ⟨rfl,rfl⟩
  | cons v ws ih =>
    have c := valid _ (List.mem_cons_self ..)
    obtain ⟨same,content,_⟩ := c.service.authenticated x auth c.signed
    rw [c.groupEq] at same content
    obtain ⟨tail,rest⟩ := ih (fun _ h ↦ valid _ (List.mem_cons_of_mem _ h))
    exact ⟨congrArg₂ List.cons same tail,congrArg₂ List.cons content rest⟩

structure Batch (x : Fin M) (f : Codec.Field k) (b : ℕ) (auth : Meta.Auth M) (fee : Fee M)
    (group : Word) (pool : Frame M → Prop) (vs : List (Frame M)) (s : IndexState M)
    (d : Store M) (us : List Word) (ws : List (Frame M)) (o : Result M) : Prop where
  source : ∀ v ∈ ws, pool v
  canonical : packets x ws = us
  accepted : us.map (Meta.accept x auth group) = ws.map some
  codec : (Codec.receiveAll x f b auth group us).val.1 = us.map (Meta.unpack x auth group k b)
  content : (Codec.receiveAll x f b auth group us).val.1 =
    ws.map (fun v ↦ some (expected x k b v).content)
  net : Continued x k b pool vs s d ws o.state
  cost : Cost x f b auth fee group d ws o
  checks : o.checks = us.length
  inside : o.inside = verifiedCost x fee ws
  total : o.total ≤ 8151*lengthBits us+3+verifiedCost x fee ws
  keys : (extend s ws).book.bits ≤ s.book.bits + lengthBits us
  located : ∀ v ∈ vs ++ ws, ∃ h a, Located x k b (vs ++ ws) (extend s ws) o.state v h a
  lookup : ∀ p, Correct x k b (vs ++ ws) p (o.state.seek p).content

theorem batch (before : Covers x k b pool vs s d) (unq : Unique pool)
    (prices : Priced pool x f b) (fee : Fee M)
    (legit : ∀ u ∈ us, Authenticated pool x auth group u) :
    ∃ ws, Batch x f b auth fee group pool vs s d us ws (run x f b auth fee group d us) := by
  obtain ⟨ws,rfl,made,valid⟩ := unpacked prices legit
  obtain ⟨eq,content⟩ := original_list valid
  have net := more before made valid fee
  have bill := cost before valid fee
  refine ⟨ws,made,rfl,valid_decode valid,eq,content,net,bill,?_,bill.inside,bill.total,?_,
    fun _ mem ↦ net.covers.locate unq mem,net.covers.search unq⟩
  · rw [bill.checks,packets,List.length_map]
  have count := input_lengths x ws
  exact net.bits.trans (Nat.add_le_add_left (by omega) _)

end BeeKEMVariants.Dynamic.Delivery
