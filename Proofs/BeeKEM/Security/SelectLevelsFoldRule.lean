module

public import Proofs.BeeKEM.Security.SelectLevelsFoldData

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Cuts

open Finset
open TracePlan (chosen required mem_chosen roster Ordered InitialClear ExtraClear)
open LeafChoice (blocked)
open Exposure (fee revealed)
open Common.Pack (Labeling)
open Neighborhood (Coord value)

variable {k L R r : Nat} {A : Finset (User m)} {J : Finset (Slot q)}

open Cost (Tick ViewBound)

abbrev Rule (m q : Nat) := Fin (m+2) → Fin (m+2) → Fin (q+2) → Fin (q+2) → Bool

def index {n : Nat} (A : Finset (Fin (n+1))) : Fin (n+2) :=
  ⟨A.card,Nat.lt_succ_of_le ((card_le_univ A).trans (Fintype.card_fin _).le)⟩

def Rule.under (m q L : Nat) : Rule m q :=
  fun a b c d ↦ decide ((a.val+b.val).choose a.val * (c.val+d.val).choose c.val ≤ L)

def Data.clear (D : Data m q) := Disjoint D.x D.y ∧ Disjoint D.u D.v

instance (D : Data m q) : Decidable D.clear := by unfold Data.clear; infer_instance

def Data.test (D : Data m q) (f : Rule m q) :=
  f (index D.x) (index D.y) (index D.u) (index D.v)

def Data.allowed (D : Data m q) (f : Rule m q) :=
  decide D.clear && D.test f

theorem clear_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    (data hh k i t).clear ↔ Full hh k i t := (full_iff run hit).symm

theorem test_under :
    (data hh k i t).test (Rule.under m q L) = true ↔ price hh k i t ≤ L := decide_eq_true_iff

def boardFee (m q : Nat) := (m+2)*(m+2)*(q+2)*(q+2)

def gate (hh : 0 < h) (k : Nat) (i : Slot q) (f : Rule m q) (t : Transcript (User m)) : Tick Bool :=
  let r := read hh k i t
  ⟨r.value.allowed f,r.steps + boardFee m q + 24*(m+q+4)^2⟩

theorem gate_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (f : Rule m q) :
    (gate hh k i f t).value = true ↔ Full hh k i t ∧ (data hh k i t).test f = true := by
  simp only [gate,read_eq _ _ _ _ run hit,Data.allowed,Bool.and_eq_true,decide_eq_true_eq,
    clear_iff run hit]

theorem under_iff (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    (gate hh k i (Rule.under m q L) t).value = true ↔ Full hh k i t ∧ price hh k i t ≤ L := by
  rw [gate_iff run hit,test_under]

def gateFee (m q h : Nat) := readFee m q h + boardFee m q + 24*(m+q+4)^2

theorem gate_steps (hh : 0 < h) (k : Nat) (i : Slot q) (f : Rule m q) (t : Transcript (User m))
    (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (gate hh k i f t).steps ≤ gateFee m q h :=
  Nat.add_le_add_right (Nat.add_le_add_right (read_steps hh k i t len views) _) _

theorem gate_poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) : PolyBound (fun z ↦ gateFee (m z) (q z) (h z)) :=
  let a := pm.add (PolyBound.const 2)
  let b := pq.add (PolyBound.const 2)
  let count := (((a.mul a).mul b).mul b)
  let v := (pm.add pq).add (PolyBound.const 4)
  by simpa only [gateFee,boardFee,pow_two] using
    ((read_poly pm pq ph).add count).add ((PolyBound.const 24).mul (v.mul v))

end Cuts

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
