module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCommonBits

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

namespace CommonBits

variable {X : Type} {W B : Nat}

open PartialCover (Directory)

def length (N W : Nat) := (N+1+(N+1))*W+1

def width (N W B : Nat) := PartialCover.bound B (N+2) (length N W)

theorem bits_lt (N : Nat) : Fintype.card (BitsAt N) < 2^(N+2) := by
  rw [Fintype.card_finset,Fintype.card_fin]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)

theorem pattern_lt (N W : Nat) : Fintype.card (Pattern N W) < 2^length N W := by
  simp only [Pattern,BitsAt,User,Fintype.card_fun,Fintype.card_prod,Fintype.card_finset,
    Fintype.card_fin,← pow_add,← pow_mul,length]
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _)

theorem width_poly {N W B : Nat → Nat} (pn : PolyBound N) (pw : PolyBound W) (pb : PolyBound B) :
    PolyBound fun z ↦ width (N z) (W z) (B z) :=
  let a := pn.add (PolyBound.const 1)
  let u := ((a.add a).mul pw).add (PolyBound.const 1)
  (((PolyBound.const 8).mul pb).mul u).add (pb.mul (pn.add (PolyBound.const 2)))

variable {f : X → Pattern N W} {p : X → Prop}

def accepts (T : BitsAt N) : Finset (Pattern N W) :=
  univ.filter fun u ↦ ∃ w, (u w).1 ⊆ T ∧ Disjoint T (u w).2

theorem mem_accepts (x : X) (T : BitsAt N) :
    f x ∈ accepts (W := W) T ↔ serves f T x := by
  simp only [accepts,mem_filter,mem_univ,true_and,serves]

theorem directory (pos : 0 < B) (each : ∀ x, p x → possible f x)
    (all : test f p B (N+2)) : Directory p (serves f) (width N W B) := by
  classical
  exact PartialCover.directory (bits_lt N) (pattern_lt N W) pos (Nat.succ_pos _)
    (H := accepts) (label := f) (fun T x ↦ mem_accepts x T)
    (fun x yes ↦ (possible_iff f x).mp (each x yes)) ((test_iff f p _ _).mp all)

theorem of_directory {u : Nat} (dir : Directory p (serves f) u) (pos : 0 < B) (le : u ≤ B) :
    (∀ x, p x → possible f x) ∧ ∀ s, 0 < s → test f p B s :=
  ⟨fun x yes ↦ (possible_iff f x).mpr (dir.individual x yes),
    fun s hs ↦ (test_iff f p B s).mpr (dir.batch pos le hs)⟩

end CommonBits

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
