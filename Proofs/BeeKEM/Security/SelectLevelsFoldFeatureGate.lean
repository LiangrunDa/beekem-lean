module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPackBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Finset
open Neighborhood (Coord)
open Cost (Tick ViewBound)

variable {a k N L : Nat}

namespace Encoder

abbrev Limit (N : Nat) := Fin (N+2) → Fin (N+2) → Bool

def under (N L : Nat) : Limit N :=
  fun x y ↦ decide ((x.val+y.val).choose x.val ≤ L)

variable (D : Encoder m q N) (hh : 0 < h) (k : Nat) (i : Slot q)
    (f : Limit N) (t : Transcript (User m))

def allowed := D.consistent hh k i t ∧
  f (Cuts.index (D.invert hh k i t)) (Cuts.index (D.keep hh k i t)) = true

theorem under_iff : D.allowed hh k i (under N L) t ↔
    D.consistent hh k i t ∧ D.cost hh k i t ≤ L :=
  and_congr_right fun _ ↦ decide_eq_true_iff

def check (A B : Finset (Coord m q)) (label : Coord m q → Signal N) (f : Limit N) : Bool :=
  let X := changeSet label A B
  let Y := changeSet label B A
  decide (Disjoint X Y) && f (Cuts.index X) (Cuts.index Y)

def overhead (m q N : Nat) := 32*(m+q+N+5)^2 + (N+2)^2

def gate : Tick Bool :=
  let y := Cuts.read hh k i t
  let w := D.run t
  let A := y.value.x.disjSum y.value.u
  let B := y.value.y.disjSum y.value.v
  let ok := check A B (Sum.elim D.initial w.value) f
  ⟨ok,y.steps + w.steps + overhead m q N⟩

theorem gate_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    (D.gate hh k i f t).value = true ↔ D.allowed hh k i f t := by
  simp only [gate,Cuts.read_eq hh k i t run hit,check,Bool.and_eq_true,decide_eq_true_eq]
  rfl

def gateFee (m q N h p : Nat) := Cuts.readFee m q h + p + overhead m q N

theorem gate_steps {p : Nat} (cheap : D.Within p)
    (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (D.gate hh k i f t).steps ≤ gateFee m q N h p :=
  Nat.add_le_add_right (Nat.add_le_add (Cuts.read_steps hh k i t len views) (cheap t len views)) _

theorem gate_poly {m q N h p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pn : PolyBound N) (ph : PolyBound h) (pp : PolyBound p) :
    PolyBound fun z ↦ gateFee (m z) (q z) (N z) (h z) (p z) :=
  let u := ((pm.add pq).add pn).add (PolyBound.const 5)
  let v := pn.add (PolyBound.const 2)
  by simpa only [gateFee,overhead,pow_two] using
    (((Cuts.read_poly pm pq ph).add pp).add (((PolyBound.const 32).mul (u.mul u)).add (v.mul v)))

end Encoder

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
