module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryBuild

@[expose] public section

namespace BeeKEMVariants.Dynamic.Delivery

open Proofs.BeeKEM.Security.PPT (Word)
open Proofs.BeeKEM.Variants.C1.Head.LocalName
open D1Wire Directory

abbrev Frame (M : ℕ) := Meta.Frame (Fin M)
abbrev IndexState (M : ℕ) := Archive M Unit

structure Store (M : ℕ) where
  localDir : DeviceState M
  raw : Handle → Option (Original M)

variable {M : ℕ}

def Store.empty (m : Memory) (f : ℕ → Heap) (c : Handle → Option (Directory.Record M Unit))
    (bytes : Handle → Option (Original M)) : Store M := ⟨Depot.empty m f c,bytes⟩

def Store.save (d : Store M) (a : Depot.ReadyInput M) (file : Original M) : Store M :=
  ⟨a.state,if a.added then Function.update d.raw a.slot (some file) else d.raw⟩

def Store.openAt (d : Store M) (h : Handle) : Option (Original M) :=
  (d.localDir.cell h).bind fun _ ↦ d.raw h

def address (v : Frame M) : Id M := (Meta.cachePacket v).id

def Unique (pool : Frame M → Prop) : Prop :=
  ∀ ⦃v w⦄, pool v → pool w → address v = address w → v = w

structure Covers (x : Fin M) (k : Code Word) (b : ℕ) (pool : Frame M → Prop)
    (vs : List (Frame M)) (s : IndexState M) (d : Store M) : Prop where
  valid : s.Valid
  layout : Depot.Layout s d.localDir
  all : ∀ v ∈ vs, pool v
  present : ∀ v ∈ vs, s.read (address v) ≠ none
  origin : ∀ ⦃h a⦄, s.cell h = some a → ∃ v ∈ vs,
    a.packet = Meta.cachePacket v ∧ d.raw h = some (expected x k b v)

variable {b : ℕ} {x : Fin M} {k : Code Word} {pool : Frame M → Prop}
    {s : IndexState M} {d : Store M} {vs : List (Frame M)} {v w : Frame M} {h : Handle}

theorem initial (x : Fin M) (k : Code Word) (b : ℕ) (pool : Frame M → Prop)
    (m : Memory) (f : ℕ → Heap) (c : Handle → Option (Directory.Record M Unit))
    (bytes : Handle → Option (Original M)) :
    Covers x k b pool [] (Archive.empty M Unit) (Store.empty m f c bytes) :=
  ⟨Archive.valid_empty ..,Depot.initial ..,by simp,by simp,fun _ _ bad ↦ by contradiction⟩

theorem Covers.contents (ok : Covers x k b pool vs s d) (unique : Unique pool)
    (received : v ∈ vs) :
    ∃ h a, s.book.resolve (address v) = some h ∧ s.cell h = some a ∧
      a.packet = Meta.cachePacket v ∧ d.raw h = some (expected x k b v) := by
  have used := ok.present v received
  obtain ⟨a,hit⟩ := Option.ne_none_iff_exists'.mp used
  obtain ⟨h,slot,full⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨w,member,eq,orig⟩ := ok.origin full
  have same : w = v := unique (ok.all w member) (ok.all v received)
    ((congrArg Packet.id eq.symm).trans (ok.valid.key hit))
  subst w
  exact ⟨h,a,slot,full,eq,orig⟩

theorem Covers.miss (ok : Covers x k b pool vs s d) (p : Id M) :
    s.read p = none ↔ ∀ v ∈ vs, address v ≠ p := by
  constructor
  · intro gap v mem same
    exact ok.present v mem (by rw [same]; exact gap)
  intro missing
  cases hit : s.read p with
  | none => rfl
  | some a =>
    obtain ⟨h,_,stored⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨v,mem,eq,_⟩ := ok.origin stored
    exact False.elim (missing v mem ((congrArg Packet.id eq.symm).trans (ok.valid.key hit)))

theorem Covers.not_yet (ok : Covers x k b pool vs s d) (unique : Unique pool)
    (made : pool v) : s.read (address v) = none ↔ v ∉ vs := by
  rw [ok.miss]
  exact ⟨fun missing got ↦ missing v got rfl,fun absent w mem eq ↦
    absent ((unique (ok.all _ mem) made eq) ▸ mem)⟩

open scoped Classical in
theorem Covers.read (ok : Covers x k b pool vs s d) (unique : Unique pool)
    (made : pool v) (hit : s.book.resolve (address v) = some h) :
    d.openAt h = if v ∈ vs then some (expected x k b v) else none := by
  by_cases mem : v ∈ vs
  · obtain ⟨j,a,slot,full,_,orig⟩ := ok.contents unique mem
    obtain rfl := Option.some.inj (slot.symm.trans hit)
    rw [ite_eq_left mem,Store.openAt,ok.layout.cell _ (ok.valid.live full),full]
    exact orig
  have gap := (ok.not_yet unique made).mpr mem
  rw [Archive.read,hit,Option.bind_some] at gap
  rw [ite_eq_right mem,Store.openAt,ok.layout.cell _ (ok.valid.book.hit hit),gap]
  rfl

end BeeKEMVariants.Dynamic.Delivery
