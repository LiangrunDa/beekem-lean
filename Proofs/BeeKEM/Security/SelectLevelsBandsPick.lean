module

public import Proofs.BeeKEM.Security.SelectLevelsBandsList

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

def passFee (N : Nat) := N * 24 + 10

def pass (M N : Profile m q) (xs : List (Coord m q)) (A B : Nat) (d : Fin (h+1)) :
    Tick Bool :=
  ⟨decide (0 < d.val ∧ A < (plus M xs d.val).length ∧ B < (minus N xs d.val).length),
    passFee xs.length⟩

theorem pass_iff {xs : List (Coord m q)} (nd : xs.Nodup) (d : Fin (h+1)) :
    (pass M N xs A B d).value = true ↔ Split M N xs.toFinset A B d.val := by
  simp only [pass,decide_eq_true_eq,Split,← plus_eq,← minus_eq]
  unfold plus minus
  rw [List.toFinset_card_of_nodup (nd.filter _),List.toFinset_card_of_nodup (nd.filter _)]

def find (h : Nat) (M N : Profile m q) (xs : List (Coord m q)) (A B : Nat) :=
  Select.Meter.first (pass M N xs A B) (List.finRange (h+1))

def pick (h : Nat) (M N : Profile m q) (xs : List (Coord m q)) (A B : Nat) :
    Tick (Label m q h A B) :=
  let res := find h M N xs A B
  let d := res.value.getD 0
  ⟨(d,sample A (plus M xs d.val),sample B (minus N xs d.val)),
    res.steps + 4*(h+1) + passFee xs.length + (A+B+2)*(xs.length*3+8) + 6⟩

theorem picked {xs : List (Coord m q)} (nd : xs.Nodup)
    (existsSplit : ∃ d ≤ h, Split M N xs.toFinset A B d) :
    Named M N xs.toFinset (pick h M N xs A B).value := by
  obtain ⟨d,cap,split⟩ := existsSplit
  cases res : (find h M N xs A B).value with
  | none =>
    rw [find,first_value,List.find?_eq_none] at res
    let j : Fin (h+1) := ⟨d,Nat.lt_succ_of_le cap⟩
    exact (res j (List.mem_finRange _) ((pass_iff nd j).mpr split)).elim
  | some p =>
    simp only [pick,res,Option.getD_some]
    rw [find,first_value] at res
    have good := List.find?_some res
    exact named nd ((pass_iff nd p).mp good)

def pickFee (h A B r : Nat) :=
  scanBound (h+1) (passFee r) + 4*(h+1) + passFee r + (A+B+2)*(r*3+8) + 6

theorem pick_steps (h : Nat) (M N : Profile m q) {xs : List (Coord m q)} {r : Nat}
    (len : xs.length ≤ r) (A B : Nat) : (pick h M N xs A B).steps ≤ pickFee h A B r := by
  have low : passFee xs.length ≤ passFee r := Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _
  have good : (find h M N xs A B).steps ≤ scanBound (h+1) (passFee r) :=
    first_steps (by simp) (fun _ _ ↦ low)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right good _) low)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ len) _))) _

theorem pick_poly {h r : Nat → Nat} (ph : PolyBound h) (pr : PolyBound r) (A B : Nat) :
    PolyBound (fun z ↦ pickFee (h z) A B (r z)) :=
  let len := ph.add (PolyBound.const 1)
  let test := (pr.mul (PolyBound.const 24)).add (PolyBound.const 10)
  ((((scan_poly len test).add ((PolyBound.const 4).mul len)).add test).add
    ((PolyBound.const (A+B+2)).mul ((pr.mul (PolyBound.const 3)).add (PolyBound.const 8)))).add
    (PolyBound.const 6)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Bands
