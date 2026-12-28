module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPointRead

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Finset
open Online (Covers)
open Online.Adaptive (Policy Reader)
open Online.Adaptive.Ordinal (Chart)
open Turns (demand mem_demand want bans mem_bans atSlot segment)
open TracePlan (required)
open Timing (counter)

variable {m q h k R r l : Nat} {hh : 0 < h} {i j : Slot q}
    {t : Transcript (User m)} {s : View} {b : User m} {M : Mask m q}
    {C : Word m q R}

namespace Personal

open Online.Adaptive.Ordinal (index index_eq target_le issued_le)
open Branching (fits)
open Family.Disclosure.Reads.ByRequest.Share.Paid (constant)

open TracePlan (members roster LocalPeers InitialClear mem_chosen)
open Online.Adaptive.Ordinal (order_eq)
namespace Position

variable {d : Nat}

abbrev Names (m q : Nat) := User m → Equiv.Perm (Fin (q+2))

def entry (ρ : Names m q) (i : Slot q) (t : Transcript (User m)) (b : User m) :=
  ρ b (chosen i t b)

def decode (ρ : Names m q) (b : User m) (v : Code q) : Code q :=
  v.map (ρ b).symm

def table (tag : User m → Fin d) (ρ : Names m q) (v : Fin d → Code q) (b : User m) :=
  decode ρ b (v (tag b))

theorem decode_iff (ρ : Names m q) (b : User m) (v : Code q) :
    decode ρ b v = some (chosen i t b) ↔ v = some (entry ρ i t b) := by
  cases v with
  | none => simp [decode]
  | some a =>
    simp only [decode,entry,Option.map_some,Option.some.injEq]
    exact (ρ b).symm_apply_eq

def sync (tag : User m → Fin d) (ρ : Names m q) (i : Slot q) (t : Transcript (User m)) :=
  ∀ b ∈ members i t, ∀ c ∈ members i t, tag b = tag c → entry ρ i t b = entry ρ i t c

def spare (tag : User m → Fin d) (ρ : Names m q) (k : Nat) (i : Slot q)
    (t : Transcript (User m)) :=
  ∀ b ∈ members i t, ∀ c ∉ members i t, tag b = tag c →
    avoids k i t c (some ((ρ c).symm (entry ρ i t b)))

theorem appoint (tag : User m → Fin d) (ρ : Names m q) (same : sync tag ρ i t)
    (safe : spare tag ρ k i t) (a : Fin d) :
    ∃ v : Code q, ∀ b, tag b = a →
      (b ∈ members i t → v = some (entry ρ i t b)) ∧
      (b ∉ members i t → avoids k i t b (decode ρ b v)) := by
  by_cases yes : ∃ b ∈ members i t, tag b = a
  · obtain ⟨b,m,rfl⟩ := yes
    refine ⟨some (entry ρ i t b),fun c eq ↦ ⟨?_,?_⟩⟩
    · exact fun live ↦ congrArg some (same b m c live eq.symm)
    exact fun out ↦ safe b m c out eq.symm
  exact ⟨none,fun b eq ↦ ⟨fun live ↦ (yes ⟨b,live,eq⟩).elim,
    fun _ _ h ↦ by contradiction⟩⟩

theorem table_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (vis : LocalPeers i t) (tag : User m → Fin d) (ρ : Names m q) :
    (∃ v, Covers ((policy i (read (table tag ρ v))).atLog t) hh k i t) ↔
      InitialClear k i t ∧ sync tag ρ i t ∧ spare tag ρ k i t := by
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨clear,mem,out⟩ := (read_iff run hit vis _).mp h
    have code := fun b m ↦ (decode_iff (i := i) (t := t) ρ b (v (tag b))).mp (mem b m)
    refine ⟨clear,?_,?_⟩
    · intro b m c n eq
      exact Option.some.inj ((code b m).symm.trans ((congrArg v eq).trans (code c n)))
    intro b m c n eq
    have off := out c n
    unfold table at off
    rw [← eq,code b m] at off
    exact off
  rintro ⟨clear,same,safe⟩
  choose v ok using appoint tag ρ same safe
  exact ⟨v,(read_iff run hit vis _).mpr ⟨clear,
    fun b m ↦ (decode_iff ρ b _).mpr ((ok _ b rfl).1 m),
    fun b n ↦ (ok _ b rfl).2 n⟩⟩

end Position

end Personal

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.RunBook.Restriction
