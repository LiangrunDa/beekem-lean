module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryBatch

@[expose] public section

namespace BeeKEMVariants.Dynamic.Delivery

open Proofs.BeeKEM.Security.PPT (Word)
open Proofs.BeeKEM.Variants.C1.Head.LocalName
open D1Wire Directory

variable {M b : ℕ} {x : Fin M} {k : Code Word} {pool : Frame M → Prop}
    {s : IndexState M} {d : Store M} {vs : List (Frame M)} {v w : Frame M}
    {h : Handle} {a : Directory.Record M Unit}
variable {f : Codec.Field k} {auth : Meta.Auth M} {fee : Fee M} {group : Word}

variable {us tail : List Word} {ws : List (Frame M)} {u : Word} {o : Result M}

theorem Batch.member (r : Batch x f b auth fee group pool vs s d us ws o)
    (hit : Meta.accept x auth group u = some v) :
    u ∈ us ↔ v ∈ ws := by
  constructor
  · intro mem
    have someMem : Meta.accept x auth group u ∈ us.map (Meta.accept x auth group) :=
      List.mem_map.mpr ⟨u,mem,rfl⟩
    rw [hit,r.accepted] at someMem
    obtain ⟨w,seen,eq⟩ := List.mem_map.mp someMem
    exact Option.some.inj eq ▸ seen
  intro mem
  rw [← r.canonical,packets]
  exact List.mem_map.mpr ⟨v,mem,((Meta.accept_iff ..).mp hit).1.1.2⟩

theorem Batch.received (r : Batch x f b auth fee group pool vs s d us ws o)
    (mem : u ∈ us) (hit : Meta.accept x auth group u = some v) :
    ∃ h a, Located x k b (vs ++ ws) (extend s ws) o.state v h a ∧
      o.state.openAt h = some ⟨v,(Meta.keyPackets k b v).1,u⟩ := by
  obtain ⟨h,a,found⟩ := r.located v (List.mem_append_right _ ((r.member hit).mp mem))
  exact ⟨h,a,found,by rw [found.raw,expected,((Meta.accept_iff ..).mp hit).1.1.2]⟩

theorem every_prefix (before : Covers x k b pool vs s d) (unq : Unique pool)
    (prices : Priced pool x f b) (fee : Fee M)
    (legit : ∀ u ∈ us, Authenticated pool x auth group u) (n : ℕ) :
    let out := run x f b auth fee group d (us.take n)
    ∃ ws, Batch x f b auth fee group pool vs s d (us.take n) ws out ∧
      (run x f b auth fee group out.state (us.drop n)).state =
        (run x f b auth fee group d us).state := by
  obtain ⟨ws,summary⟩ := batch before unq prices fee
    (fun u hu ↦ legit u (List.take_subset n us hu) : ∀ u ∈ us.take n, Authenticated pool x auth group u)
  exact ⟨ws,summary,by rw [← run_append,List.take_append_drop]⟩

theorem Batch.continue_with
    (r : Batch x f b auth fee group pool vs s d us ws (run x f b auth fee group d us))
    (unq : Unique pool) (prices : Priced pool x f b)
    (legit : ∀ u ∈ tail, Authenticated pool x auth group u) :
    let mid := (run x f b auth fee group d us).state
    let next := run x f b auth fee group mid tail
    ∃ zs, Batch x f b auth fee group pool (vs ++ ws) (extend s ws) mid tail zs next ∧
      next.state = (run x f b auth fee group d (us ++ tail)).state := by
  obtain ⟨zs,endState⟩ := batch r.net.covers unq prices fee legit
  exact ⟨zs,endState,(run_append ..).symm⟩

end BeeKEMVariants.Dynamic.Delivery
