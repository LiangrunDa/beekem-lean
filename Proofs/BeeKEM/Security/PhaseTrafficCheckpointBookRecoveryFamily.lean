module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointBookRecoveryTable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Rows

open Check (preMark)
open Pack (Online)
open Pack.Meter (Routine)

namespace Recovery

open Private.Window
open Sampling (Setup)
open Private (Original Tagged rawPlayer flexPlayer count protocol)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat}
    {σ : Nat → Type} {hh : ∀ z, 0 < h z} {S : Setup P bits}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Nat → Derived.Actors P bits m q} {A : Original P bits m σ r}
    {T : Tagged P bits m q σ r}

variable {L : Nat → Nat}

abbrev Choices (m q L : Nat → Nat) :=
  Nat → ∀ z, Nat → Fin (L z) → Tick (Wide.Slot (q z) × Vector Bool (m z+1))

def lower (E : Choices m q L) (j z k : Nat) (s : Fin (L z)) : Wide.Slot (q z) :=
  (E j z k s).value.1

def early (E : Choices m q L) (j z k : Nat) (s : Fin (L z)) (x : User (m z)) : Bool :=
  (E j z k s).value.2.get x

def Budget (E : Choices m q L) : Prop :=
  ∃ p, PolyBound p ∧ ∀ j z k s, 1 ≤ k → (E j z k s).steps ≤ p z

def rules (E : Choices m q L) : Options.Rules m q L (fun z ↦ q z+2) :=
  fun j z k s ↦ rows (lower E j z k s) (early E j z k s)

def compiled (E : Choices m q L) : Options.Codes (rules E) :=
  fun j z k s ↦ ⟨code (lower E j z k s) (early E j z k s),(E j z k s).steps + m z + 12⟩

variable {E : Choices m q L} {pos : ∀ z, 0 < L z}

theorem ready (pm : PolyBound m) (init : Budget E) : Options.Ready (compiled E) := by
  obtain ⟨a,pa,ok⟩ := init
  refine ⟨_,(pa.add pm).add (PolyBound.const 12),?_⟩
  intro j z k s hk
  have le : m z+12 ≤ a z + m z + 12 := Nat.add_le_add_right (Nat.le_add_left ..) _
  have run := code_within (lower E j z k s) (early E j z k s)
  exact ⟨Nat.add_le_add_right (Nat.add_le_add_right (ok j z k s hk) _) _,
    fun i x ↦ (run.initial i x).trans le,fun i v xs len views ↦ (run.read i v xs len views).trans le⟩

def book (pos : ∀ z, 0 < L z) (E : Choices m q L) :=
  Options.assemble pos (fun z ↦ Nat.succ_pos (q z+1)) (compiled E) (plainPrograms m q)

theorem fast (pm : PolyBound m) (init : Budget E) : (book pos E).Fast :=
  Options.assemble_fast (ready pm init) (timely m q)

def Runs (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (r : Nat → Nat) (E : Choices m q L) (X : Nat → Derived.Actors P bits m q) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (count r z)) ω,
    let t := Learning.Joint.run k (protocol S hh m q z) (f z) (X j.val z) ω false
    ∃ s, AtCut (lower E j.val z k s) (early E j.val z k s) t

theorem Runs.all (ok : Runs hh S f r E X) : (book pos E).All hh S f r X := by
  apply Options.assemble_all
  intro z k hk le j ω
  obtain ⟨s,ok⟩ := ok z k hk le j ω
  exact ⟨s,AtCut.last (protocol S hh m q z) (f z) k ω (fun _ ↦ false)
    (X j.val z (Derived.tags ω.1)) k ok⟩

open Check.Paths (Path)
open Check.Eval (run)

def Policy (r : Nat → Nat) (E : Choices m q L) (X : Nat → Derived.Actors P bits m q) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (count r z)) tags initial rs b,
    Path (X j.val z tags (.inl (.ready initial))) rs b →
      ∃ s, AtCut (lower E j.val z k s) (early E j.val z k s) (run none rs)

theorem Policy.runs (ok : Policy r E X) : Runs hh S f r E X := by
  intro z k hk le j ω
  let D := protocol S hh m q z
  let Y := X j.val z (Derived.tags ω.1)
  obtain ⟨rs,b,path,eq⟩ := Check.Paths.run D (f z) k ω.1 ω.2 (fun _ ↦ false) Y
  obtain ⟨s,yes⟩ := ok z k hk le j _ _ _ _ path
  change ∃ s, AtCut _ _ (Public.visible ((D.derived (f z)).game.run Y k (fun _ ↦ false) (ω.1,ω.2)))
  rw [eq]
  exact ⟨s,yes⟩

def Raw (E : Choices m q L) (A : Original P bits m σ r) : Prop :=
  Policy r E (fun j z _ ↦ rawPlayer q A j z)

def Flex (E : Choices m q L) (T : Tagged P bits m q σ r) : Prop :=
  Policy r E (flexPlayer T)

theorem Raw.all (ok : Raw E A) : (book pos E).RawAll hh S r A := (Policy.runs ok).all
theorem Flex.all (ok : Flex E T) : (book pos E).FlexAll hh S r T := (Policy.runs ok).all

def allCuts (q : Nat → Nat) (V : Options.Choices m L) :
    Choices m q (fun z ↦ L z * (q z+1)) :=
  fun j z k s ↦
    let p : Fin (L z) × Wide.Slot (q z) := finProdFinEquiv.symm s
    let e := V j z k p.1
    ⟨(p.2,e.value),e.steps+4⟩

theorem cuts_positive (q : Nat → Nat) (pl : ∀ z, 0 < L z) :
    ∀ z, 0 < L z * (q z+1) :=
  fun z ↦ Nat.mul_pos (pl z) (Nat.succ_pos _)

theorem cuts_width (pl : PolyBound L) (pq : PolyBound q) :
    PolyBound (fun z ↦ L z * (q z+1) * (q z+2)) :=
  Options.width (pl.mul (pq.add (PolyBound.const 1))) pq

variable {V : Options.Choices m L}

theorem cuts_budget (q : Nat → Nat) (ok : Options.Budget V) : Budget (allCuts q V) := by
  obtain ⟨p,pp,fit⟩ := ok
  exact ⟨_,pp.add (PolyBound.const 4),fun j z k _ hk ↦
    Nat.add_le_add_right (fit j z k _ hk) _⟩

theorem at_cuts {j z k : Nat} {t : Trace (m z)}
    (ok : ∃ s lo, AtCut (q := q z) lo (Options.marks V j z k s) t) :
    ∃ s, AtCut (lower (allCuts q V) j z k s) (early (allCuts q V) j z k s) t := by
  obtain ⟨s,lo,hit⟩ := ok
  refine ⟨finProdFinEquiv (s,lo),?_⟩
  let a := finProdFinEquiv (s,lo)
  have eq : early (allCuts q V) j z k a = Options.marks V j z k s := by
    funext x
    simp only [early,a,allCuts,Equiv.symm_apply_apply,Options.marks]
  rw [eq]
  simpa only [lower,a,allCuts,Equiv.symm_apply_apply] using hit

theorem cuts_policy
    (ok : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (count r z)) tags initial rs b,
      Path (X j.val z tags (.inl (.ready initial))) rs b →
        ∃ s lo, AtCut (q := q z) lo (Options.marks V j.val z k s) (run none rs)) :
    Policy r (allCuts q V) X :=
  fun z k hk le j tags initial rs b path ↦ at_cuts (ok z k hk le j tags initial rs b path)

theorem cuts_runs
    (ok : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ (j : Fin (count r z)) ω,
      let t := Learning.Joint.run k (protocol S hh m q z) (f z) (X j.val z) ω false
      ∃ s lo, AtCut (q := q z) lo (Options.marks V j.val z k s) t) :
    Runs hh S f r (allCuts q V) X :=
  fun z k hk le j ω ↦ at_cuts (ok z k hk le j ω)

end Recovery

end Rows

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
