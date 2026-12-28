module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorCompare
public import Proofs.BeeKEM.Security.CommonPackSyntaxPath

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Bands

open Wide.Select.Common.Pack

variable {r h : Nat}

namespace Mirror

open Neighborhood (Sub)
open Common (ValidMask)
open Learning (Replayed)

variable {X Y Z : Mask m q} {c : Book m q r} {l : Fin r}

def Test (r q k : Nat) (t : Transcript (User m)) : Prop :=
  Common.clear q (Common.all m) k t = true ∧ minimum q k (Common.all m) t ≤ r

theorem Test.of_accounted (log : RealLog t.dag t.log) (actual : Replayed t)
    (pos : 0 < k) (accepted : Game.Accept k true t) (ok : Accounted r q k t) : Test r q k t := by
  have clear := Common.lottery_clear_iff.mp ((Lottery.clear_iff_duties log pos).mpr ok.2) accepted
  exact ⟨clear,min_of_enough actual.serial clear ok.1⟩

theorem test_iff (log : RealLog t.dag t.log) (pos : 0 < k) (accepted : Game.Accept k true t) :
    Test r q k t ↔ DutiesAt q k t ∧ minimum q k (Common.all m) t ≤ r := by
  rw [Test,DutiesAt,← Lottery.clear_iff_duties log pos, Common.lottery_clear_iff]
  exact and_congr (Iff.intro (fun h _ ↦ h) (fun h ↦ h accepted)) Iff.rfl

theorem Test.use (ok : Test r q k t) (actual : Replayed t) :
    Available r q k (Common.all m) t := (covered_iff actual ok.2).mpr ok.1

theorem retained_cap {N : Nat} (lim : qs.length ≤ N) :
    retained q (min k (N+1)) qs = retained q k qs := by
  have bound (x : User m) (v : View) (d : Nat) :
      Scan.issuedAfter qs v x d < N+1 := Nat.lt_succ_of_le (Scan.issuedAfter_bound.trans lim)
  have last (x : User m) (v : View) (d : Nat) : Scan.later qs v x d < N+1 :=
    Scan.later_le.trans_lt (bound x v d)
  refine congrArg₂ Mask.mk (funext fun x ↦ Bool.eq_iff_iff.mpr ?_) (funext fun i ↦ Bool.eq_iff_iff.mpr ?_)
  · simp only [lt_min_iff,last,and_true]
  · simp only [lt_min_iff,bound,and_true]

theorem minimum_cap {N : Nat} (lim : t.log.length ≤ N) {use : Common.Access m} :
    minimum q (min k (N+1)) use t = minimum q k use t := by
  simp only [minimum,count,retained_cap lim]

theorem Test.cap {N : Nat} (lim : t.log.length ≤ N) (short : Test r q (min k (N+1)) t) :
    Test r q k t :=
  ⟨clear_cap lim short.1,(minimum_cap lim).symm.le.trans short.2⟩

def score (r q k : Nat) (t : Transcript (User m)) : Bool :=
  Common.clear q (Common.all m) k t && decide (minimum q k (Common.all m) t ≤ r)

theorem score_iff : score r q k t = true ↔ Test r q k t := by
  simp only [score,Bool.and_eq_true,decide_eq_true_eq,Test]

def verifyAll (F : Syntax.Form (User m)) (r q : Nat) : Bool :=
  (List.range (F.limit+1)).all fun i ↦ (F.scored (i+1)).all (score r q (i+1))

theorem verify_iff (F : Syntax.Form (User m)) :
    verifyAll F r q = true ↔ ∀ k, 0 < k → ∀ t ∈ F.scored k, Test r q k t := by
  simp only [verifyAll,List.all_eq_true,List.mem_range,score_iff]
  constructor
  · intro ok k pos u hit
    have mem := ((Syntax.Form.mem_scored k _).mp hit).1
    apply Test.cap (Syntax.Form.length mem)
    obtain ⟨i,eq⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt (show 0 < min k (F.limit+1) from lt_min pos (Nat.succ_pos _)))
    rw [eq]
    have le := min_le_right k (F.limit+1)
    have played := F.cap_scored pos hit
    rw [eq] at le played
    exact ok i le u played
  · exact fun ok i _ ↦ ok _ (Nat.succ_pos i)

variable {Ω : Type} {P : Suite} {n : Nat} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (w : Nat → Bool) (x : Ω) (y : Nat → IdealSecret.Bits n)

theorem verify_paths (F : Syntax.Form (User m)) :
    verifyAll F r q = true ↔ ∀ k, 0 < k → ∀ A, F.Allows A →
      let t := Public.visible ((D.derived f).game.run A k w (x,y))
      Game.Accept k true t → ∃ z : Index m q r, Fits k (Common.all m) t z := by
  rw [verify_iff]
  constructor
  · intro ok k pos A played u accepted
    exact (fits_iff (Replayed.derived D f A k w x y).serial).mpr
      (ok k pos _ (played.scored k D f x y w accepted))
  intro checked k pos t hit
  obtain ⟨A,played,accepted,rfl⟩ := (F.scored_iff k D f x y w).mp hit
  exact (fits_iff (Replayed.derived D f A k w x y).serial).mp (checked k pos A played accepted)

end Mirror

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
