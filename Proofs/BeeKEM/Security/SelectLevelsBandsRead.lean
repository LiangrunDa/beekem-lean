module

public import Proofs.BeeKEM.Security.SelectLevelsBandsPick

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Bands

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near)
open TracePlan (required)
open Cover (touched)
open Levels.Retention (forced Graded level want Good)

variable {t : Transcript (User m)} {i j : Slot q} {a : Coord m q}
    {k R d A B : Nat} {hh : 0 < h} {M N : Profile m q} {T : Finset (Coord m q)}

open Cost (Tick ViewBound scanBound scan_poly)
open Select.Meter (first_steps first_value)

def indexing (n : Nat) := n * (n*4+20) + 10

def read (h A B k : Nat) (i : Slot q) (t : Transcript (User m)) :
    Tick (Label m q h A B) :=
  let l := BoundedProfile.least h i t
  let r := Grow.reconstruct (Evidence.separate m q h) k t
  let base : Profile m q := ⟨fun _ ↦ false,fun _ ↦ 0⟩
  let out := pick h (l.value.getD base) (r.value.getD base) (coords i t) A B
  ⟨out.value,l.steps + r.steps + indexing t.log.length + out.steps + (m+1) + (q+1)⟩

theorem read_named (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (full : (Evidence.byLog q h k t).optimal.keep i = h)
    (far : ¬ Near (paths (h := h) m q) k (A+B) i t) :
    Named (required hh i t) (Evidence.byLog q h k t).optimal (touched i t.log)
      (read h A B k i t).value := by
  have small := Family.FinalTests.anchor_bound run
  have one := BoundedProfile.least_some hh small (run.ready hit)
  have two : (Grow.reconstruct (Evidence.separate m q h) k t).value =
      some (Evidence.byLog q h k t).optimal := Grow.reconstruct_value _ _ _ small
  simp only [read,one,two,Option.getD_some]
  have cut := split_of_far run full far
  rw [← coords_eq] at cut ⊢
  exact picked (List.nodup_dedup _) cut

def fee (m q h A B : Nat) :=
  BoundedProfile.fee m q h + Grow.fee m q h + indexing (q+1) +
    pickFee h A B (q+1) + (m+1) + (q+1)

theorem read_steps (h A B k : Nat) (i : Slot q) (len : t.log.length ≤ q+1)
    (views : ViewBound t.log (q+1)) :
    (read h A B k i t).steps ≤ fee m q h A B := by
  have prep : indexing t.log.length ≤ indexing (q+1) :=
    Nat.add_le_add_right (Nat.mul_le_mul len
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _)) _
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.add_le_add (BoundedProfile.least_steps h i len views)
      (Grow.reconstruct_steps _ k _ len views)) prep)
    (pick_steps h _ _ ((coords_len i t).trans len) A B)) _) _

theorem poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (A B : Nat) : PolyBound (fun z ↦ fee (m z) (q z) (h z) A B) :=
  let len := pq.add (PolyBound.const 1)
  let index := (len.mul ((len.mul (PolyBound.const 4)).add (PolyBound.const 20))).add
    (PolyBound.const 10)
  (((((BoundedProfile.poly pm pq ph).add (Grow.poly pm pq ph)).add index).add
    (pick_poly ph len A B)).add (pm.add (PolyBound.const 1))).add len

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Bands
