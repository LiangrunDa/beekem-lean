module

public import Proofs.BeeKEM.Security.CoverTouched

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Cover

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L d : Nat}

open Neighborhood (Coord value)
open CoveringArray (Agrees Covers)

def mask (i : Slot q) (r : CoveringArray.Row (Coord m q)) : Mask m q where
  initial b := r (.inl b)
  row j := if j = i then true else if j < i then r (.inr j) else false

def menu (T : CoveringArray.Table (Coord m q) L) (pos : 0 < L) : Menu m q L where
  mask i a := mask i (T a)
  active i a := by simp [mask]
  fallback := ⟨0,pos⟩

variable {i j : Slot q} {g : DAG} {qs : List (Query (User m))} {b : User m}
    {k : Nat} {r : CoveringArray.Row (Coord m q)}

theorem prior (mark : (mask i r).row j = true) : j ≤ i := by
  by_contra out
  simp [mask, ne_of_gt (lt_of_not_ge out), not_lt.mpr (not_le.mp out).le] at mark

theorem row (eq : Agrees (touched i qs) (value (least g qs i)) r) (le : j ≤ i)
    (up : Query.update b (j.val+1) ∈ qs) :
    (mask i r).row j = (least g qs i).row j := by
  rcases le.eq_or_lt with same | lt
  · subst j
    simp [mask, least_active]
  · simp only [mask, ite_eq_right lt.ne, ite_eq_left lt]
    exact eq _ (of_update lt up)

theorem required (eq : Agrees (touched i qs) (value (least g qs i)) r) :
    (mask i r).Required g qs := by
  intro j mark
  have le := prior mark
  constructor
  · intro u need
    have copy := need
    obtain ⟨a,sent,_⟩ := copy
    have active : (least g qs i).row j = true := (row eq le sent).symm.trans mark
    exact (eq _ (of_initial le need)).trans ((least_required g qs i j active).1 u need)
  · intro p dep
    have copy := dep
    obtain ⟨a,b,up,_,_,rot,_⟩ := copy
    have active : (least g qs i).row j = true := (row eq le up).symm.trans mark
    exact (row eq (dep.lt.le.trans le) rot).trans ((least_required g qs i j active).2 p dep)

theorem timed (eq : Agrees (touched i qs) (value (least g qs i)) r)
    (ok : (least g qs i).Timed g qs k (i.val+1)) :
    (mask i r).Timed g qs k (i.val+1) := by
  constructor
  · intro x mark v leak
    have same : (mask i r).initial x = (least g qs i).initial x := eq _ (of_leak leak)
    exact ok.1 _ (same.symm.trans mark) _ leak
  · intro j mark x v leak seen up
    have active := (row eq (prior mark) up).symm.trans mark
    exact ok.2 j active x v leak seen up

variable {T : CoveringArray.Table (Coord m q) L} (pos : 0 < L) (t : Transcript (User m))

theorem covers_iff (cover : Covers d T) (small : (touched i t.log).card ≤ d) :
    (menu T pos).CoversRequired k i t ↔ (least t.dag t.log i).Timed t.dag t.log k (i.val+1) := by
  refine ⟨fun ok ↦ (menu T pos).timed_of_required ok, fun ok ↦ ?_⟩
  obtain ⟨a,agree⟩ := cover _ small (value (least t.dag t.log i))
  exact ⟨a, required agree, timed agree ok⟩

theorem screen (cover : Covers d T)
    (small : ∀ i : Slot q, Screen.Accept k i.val t → (touched i t.log).card ≤ d) :
    Residual.requiredScreen (menu T pos) k t = Residual.timely q k t := by
  apply Bool.eq_iff_iff.mpr
  rw [Residual.requiredScreen_iff, Residual.timely_iff]
  exact forall_congr' fun i ↦ forall_congr' fun sc ↦ covers_iff pos t cover (small i sc)

theorem screen_budget (cover : Covers (q-1) T) (bound : t.log.length ≤ q+1) :
    Residual.requiredScreen (menu T pos) k t = Residual.timely q k t := by
  refine screen pos t cover fun i score ↦ ?_
  obtain ⟨x,c,ask⟩ := score.2.1
  obtain ⟨y,up⟩ := score.2.2
  have le := count_marked i t.log x y c ask up
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Cover
