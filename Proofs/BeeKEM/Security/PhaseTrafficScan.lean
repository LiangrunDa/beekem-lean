module

public import Proofs.BeeKEM.Security.PhaseTrafficLongSparseMain
public import Proofs.BeeKEM.Security.PhaseLearningColorCostScan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Online Serial throughRow)
open Pack.Labeling (Site Limits Palette permitted_initial permitted_row)
open Learning.BatchFit.Prune
open Learning.Joint.Meter.Color (Lookup Program)
open Pack.Meter (Routine)
open Cost (Tick ViewBound)

variable {m q B W k p u : Nat} {F : Feature m q W} {D : Online m q B}
    {v : Transcript (User m)} {i : Fin B}

def bit (D : Online m q B) (i : Fin B) : Site m q → Bool
  | .inl x => D.initial i x
  | .inr (s,[.create x n]) => D.read i s [.create x n]
  | _ => false

theorem fit_iff :
    (Learning.Joint.limits F k v).Fits (bit D i) ↔ Between F k D i v := by
  constructor
  · intro h
    refine ⟨fun x ↦ (h (.inl x)).1,fun j ↦ (h (.inr j)).1,?_⟩
    intro x s leak
    exact ⟨fun yes ↦ permitted_initial.mp ((h (.inl x)).2 yes) s leak,
      fun j yes ↦ permitted_row.mp ((h (.inr j)).2 yes) x s leak⟩
  intro h
  rintro (x | j)
  · exact ⟨h.initial x,fun on ↦ permitted_initial.mpr fun s leak ↦ (h.wallet x s leak).1 on⟩
  exact ⟨h.row j,fun on ↦ permitted_row.mpr fun x s leak ↦ (h.wallet x s leak).2 j on⟩

def choose (D : Online m q B) (pos : 0 < B) (F : Feature m q W) (k : Nat) :
    Shard.Rule m q B W :=
  ⟨pos,F,fun t ↦ (Palette.scan pos (bit D)).group (Learning.Joint.limits F k t)⟩

theorem serving (pos : 0 < B) :
    Between F k D ((choose D pos F k).group v) v ↔ ∃ i, Between F k D i v := by
  simp only [← fit_iff]
  exact Palette.scan_iff pos (bit D)

theorem buckets (pos : 0 < B) {pool : Set (Learning.HeldOut.Trace m)}
    (ok : ∀ t ∈ pool, ∃ i, Between F k D i t) :
    Shard.Buckets (choose D pos F k) k 2 pool := by
  intro j
  refine ⟨⟨fun _ ↦ D.initial j, fun _ ↦ D.read j⟩,?_⟩
  rintro t ⟨inside,rfl⟩
  obtain ⟨a,b,c⟩ := (serving pos).mpr (ok t inside)
  exact ⟨0,a,b,c⟩

def inspect (V : Routine D) (i : Fin B) : Site m q → Tick Bool
  | .inl x =>
      let z := V.initial i x
      ⟨z.value,z.steps+3⟩
  | .inr (s,[.create x n]) =>
      let z := V.read i s [.create x n]
      ⟨z.value,z.steps+8⟩
  | _ => ⟨false,8⟩

theorem inspect_eq (V : Routine D) (i : Fin B) (s : Site m q) :
    (inspect V i s).value = bit D i s := by
  unfold inspect
  split
  · exact V.initial_value _ _
  · exact V.read_value _ _ _
  · unfold bit
    split <;> grind

def query (V : Routine D) (i : Fin B) : Lookup (bit D i) :=
  ⟨inspect V i, inspect_eq V i⟩

theorem query_bound {V : Routine D} (fast : V.Within u) (i : Fin B) :
    (query V i).Within (u+8) := by
  intro s
  change (inspect V i s).steps ≤ _
  unfold inspect
  split
  · exact Nat.add_le_add (fast.initial _ _) (by decide)
  · exact Nat.add_le_add_right (fast.read _ _ _ (by simp) (by simp [ViewBound])) 8
  · exact Nat.le_add_left _ _

def code (pos : 0 < B) (V : Routine D) (A : Feature.Program F) (k : Nat) :
    Shard.Meter.Program (choose D pos F k) :=
  let C := (Program.scan pos (query V)).code pos A k
  ⟨A,C.group,C.group_value⟩

def price (m q B p u : Nat) :=
  Program.codeCost m q p (Program.scanCost m q B (u+8))

theorem cheap (pos : 0 < B) {V : Routine D} {A : Feature.Program F}
    (fast : V.Within u) (read : A.Within p) (k : Nat) :
    (code pos V A k).Within (price m q B p u) :=
  let h := Program.code_within _ pos A k
    (Program.scan_within pos _ (query_bound fast)) read
  ⟨h.field,h.group⟩

theorem price_poly {m q B p u : Nat → Nat}
    (pm : PolyBound m) (pq : PolyBound q) (pb : PolyBound B)
    (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ price (m z) (q z) (B z) (p z) (u z)) :=
  Program.code_poly pm pq pp (Program.scan_poly pm pq pb (pu.add (PolyBound.const 8)))

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows
