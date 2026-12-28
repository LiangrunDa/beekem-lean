module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryStorage

@[expose] public section

namespace BeeKEMVariants.Dynamic.Delivery

open Proofs.BeeKEM.Security.PPT (Word)
open Proofs.BeeKEM.Variants.C1.Head.LocalName
open D1Wire Directory

variable {M b : ℕ} {x : Fin M} {k : Code Word} {pool : Frame M → Prop}
    {s : IndexState M} {d : Store M} {vs : List (Frame M)} {v w : Frame M}
    {h : Handle} {a : Directory.Record M Unit}

def Store.commit (d : Store M) (o : Original M) : Store M :=
  d.save (process d.localDir o.frame).val o

theorem saved (d : Store M) (x : Fin M) (k : Code Word) (b : ℕ) (v : Frame M) :
    d.commit (expected x k b v) = d.save (d.localDir.process v) (expected x k b v) := by
  rw [Store.commit]
  change d.save (process d.localDir v).val _ = _
  rw [(process_eq _ x v).1]

theorem Covers.advance (ok : Covers x k b pool vs s d) (made : pool v) :
    Covers x k b pool (vs ++ [v]) (Wire.process s v).state (d.commit (expected x k b v)) := by
  let t := (Wire.identify s (Wire.who v)).state
  let r := t.register (Meta.cachePacket v)
  have grow : s.Expansion t := (Wire.identify_spec ok.valid (Wire.who v)).1
  have now : Archive.Registered t (Meta.cachePacket v) r :=
    Archive.register_spec grow.valid (Meta.cachePacket v)
  have done := Depot.process_eq ok.layout ok.valid v
  have add : (d.localDir.process v).added = r.added := done.added
  have slot : (d.localDir.process v).slot = r.slot := done.slot
  rw [saved]
  refine ⟨now.valid,done.layout,?_,?_,?_⟩
  · intro w mem
    rcases List.mem_append.mp mem with old | last
    · exact ok.all _ old
    rwa [List.mem_singleton.mp last]
  · intro w mem gap
    obtain ⟨ne,empty⟩ := (now.miss grow.valid (address w)).mp gap
    rcases List.mem_append.mp mem with old | last
    · exact ok.present _ old ((grow.read_eq ok.valid _).symm.trans empty)
    exact ne (congrArg address (List.mem_singleton.mp last))
  intro h a hit
  change r.state.cell h = some a at hit
  change ∃ w ∈ vs ++ [v], a.packet = Meta.cachePacket w ∧
    (d.save (d.localDir.process v) (expected x k b v)).raw h = _
  simp only [Store.save,add,slot]
  cases flag : r.added with
  | false =>
    rw [(now.duplicate flag).1,grow.same] at hit
    obtain ⟨w,old,eq,bytes⟩ := ok.origin hit
    exact ⟨w,List.mem_append_left _ old,eq,bytes⟩
  | true =>
    rw [ite_eq_left rfl]
    by_cases same : h = r.slot
    · rw [same,now.saved,Option.some.injEq] at hit
      subst a
      exact ⟨v,List.mem_append_right _ (List.mem_singleton_self _),
        (now.fresh flag).1,by rw [same,Function.update_self]⟩
    rw [now.old h same,grow.same] at hit
    obtain ⟨w,old,eq,bytes⟩ := ok.origin hit
    exact ⟨w,List.mem_append_left _ old,eq,by rw [Function.update_of_ne same,bytes]⟩

theorem Covers.first (ok : Covers x k b pool vs s d) (unique : Unique pool) (made : pool v) :
    (process d.localDir v).val.added = true ↔ v ∉ vs := by
  rw [(process_eq d.localDir x v).1,(Depot.process_eq ok.layout ok.valid v).added,
    (Wire.process_spec ok.valid v).added]
  exact ok.not_yet unique made

theorem Covers.retains (ok : Covers x k b pool vs s d) (full : s.cell h = some a)
    (v : Frame M) :
    (Wire.process s v).state.cell h = some a ∧
      (d.commit (expected x k b v)).raw h = d.raw h := by
  let t := (Wire.identify s (Wire.who v)).state
  have grow : s.Expansion t := (Wire.identify_spec ok.valid (Wire.who v)).1
  have occupied : t.cell h = some a := by rw [grow.same,full]
  have now := Archive.register_spec grow.valid (Meta.cachePacket v)
  have done := Depot.process_eq ok.layout ok.valid v
  refine ⟨now.retains grow.valid occupied,?_⟩
  simp only [saved,Store.save,done.added,done.slot]
  split
  · rename_i fresh
    apply Function.update_of_ne
    intro same
    have old : t.read (Meta.cachePacket v).id = some a := by
      have old := grow.valid.book.back now.valid.book now.grows (grow.valid.live occupied)
        (by rw [same]; exact now.here : (t.register (Meta.cachePacket v)).state.book.resolve
          (Meta.cachePacket v).id = some h)
      rw [Archive.read,old]
      exact occupied
    have bad := old.symm.trans (now.first.mp fresh)
    contradiction
  rfl

end BeeKEMVariants.Dynamic.Delivery
