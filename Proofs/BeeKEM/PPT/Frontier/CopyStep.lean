module

public import Proofs.BeeKEM.PPT.Frontier.CopyEval
public import Proofs.BeeKEM.PPT.Frontier.CopyPut

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path Agreement
open Phase.Private Phase.Private.Window
open Select.Meter (Actor)
open Neighborhood (Coord)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

namespace Copies

variable {M Q H N : Nat} {P : Suite} {K : Keys P} {x y : Draw P M Q H}
    {hh : 0 < H} {c : Coord M Q}

variable {τ : Type}

theorem different (hh : 0 < H) (c d : Coord M Q) (h : c ≠ d) :
    location hh c ≠ location hh d := by
  rcases c with b|i <;> rcases d with b'|j <;>
    simp_all [location,Wide.init,Wide.focus]

theorem bank_location (hh : 0 < H) (w : Draw P M Q H) (c : Coord M Q) :
    bank hh w c = (w.1 (location hh c)).2 := by
  cases c <;> rfl

theorem put_right (hh : 0 < H) (s : Plain.Reserve P N M Q H) (c : Coord M Q)
    (z : Batch.Pair P) :
    bank hh (put s (location hh c) z).1.1.1 c = z.2 := by
  rw [bank_location]
  simp [put]

theorem put_left (hh : 0 < H) (s : Plain.Reserve P N M Q H) (c d : Coord M Q)
    (z : Batch.Pair P) (ne : d ≠ c) :
    bank hh (put s (location hh c) z).1.1.1 d = bank hh s.1.1.1 d := by
  rw [bank_location,bank_location]
  simp [put,Function.update_of_ne (different hh d c ne)]

theorem put_pair (hh : 0 < H) (s : Plain.Reserve P N M Q H) (c : Coord M Q)
    (z w : Batch.Pair P) :
    Apart hh c (put s (location hh c) z).1.1.1
      (put s (location hh c) (z.1,w.2)).1.1.1 := by
  refine ⟨rfl,?_,?_⟩
  · funext a
    by_cases eq : a = location hh c
    · subst a; simp [put,Wide.table]
    simp [put,Wide.table,Function.update_of_ne eq]
  intro a ne
  simp [put,Function.update_of_ne ne]

theorem fresh_valid (s : Plain.Reserve P N M Q H) (a : Wide.Address M Q H) (z : Batch.Pair P)
    (valid : Wide.Valid K s.1.1.1) (ok : K.sk z.1 = z.2) :
    Wide.Valid K (put s a z).1.1.1 := by
  refine ⟨fun j ↦ ?_,valid.2⟩
  by_cases eq : j = a
  · simpa [put,eq] using ok
  simpa [put,Function.update_of_ne eq] using valid.1 j

theorem put_mix (hh : 0 < H) (s t : Plain.Reserve P N M Q H) (c : Coord M Q)
    (z w : Batch.Pair P) :
    tableFor hh (finSumFinEquiv c).val (put s (location hh c) (z.1,w.2)) t =
      tableFor hh ((finSumFinEquiv c).val+1) (put s (location hh c) z)
        (put t (location hh c) w) := by
  funext d
  by_cases eq : d = c
  · subst d
    simp only [tableFor,mix,lt_self_iff_false,ite_false,Nat.lt_succ_self,ite_true,put_right]
  have ne : (finSumFinEquiv d).val ≠ (finSumFinEquiv c).val :=
    fun bad ↦ eq (finSumFinEquiv.injective (Fin.ext bad))
  have lt : (finSumFinEquiv d).val < (finSumFinEquiv c).val+1 ↔
      (finSumFinEquiv d).val < (finSumFinEquiv c).val := by omega
  simp only [tableFor,mix,lt,put_left _ _ _ _ _ eq]

def replay (C : Actor (User M) (Response (User M) P N) τ) (hh : 0 < H)
    (c : Coord M Q) (e : P.SK ↪ Bits N) (fill : P.SK) (k : Nat) (pad : Bits N) (b : Bool)
    (d : Nat) (s t : Plain.Reserve P N M Q H) : Bool :=
  test C hh c e fill k pad b (tableFor hh d s t) s

theorem step (C : Actor (User M) (Response (User M) P N) τ)
    (hh : 0 < H) (c : Coord M Q) (e : P.SK ↪ Bits N) (fill : P.SK)
    (k : Nat) (pad : Bits N) (b : Bool) (s t : Plain.Reserve P N M Q H)
    (z w : Batch.Pair P) (room : Nat.clog 2 (Q+2) < H) (valid : Wide.Valid K s.1.1.1)
    (ok : K.sk z.1 = z.2) :
    replay C hh c e fill k pad b (finSumFinEquiv c).val
        (put s (location hh c) (z.1,w.2)) t =
      replay C hh c e fill k pad b ((finSumFinEquiv c).val+1)
        (put s (location hh c) z) (put t (location hh c) w) := by
  have good := fresh_valid s (location hh c) z valid ok
  have self : Apart hh c (put s (location hh c) z).1.1.1 (put s (location hh c) z).1.1.1 :=
    ⟨rfl,rfl,fun _ _ ↦ rfl⟩
  apply Bool.eq_iff_iff.mpr
  simp only [replay,put_mix]
  rw [test_iff _ _ _ _ _ _ _ _ _ _ _ room good (put_pair hh s c z w) rfl,
    test_iff _ _ _ _ _ _ _ _ _ _ _ room good self rfl]

end Copies

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
