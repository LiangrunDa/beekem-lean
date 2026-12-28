module

public import Proofs.BeeKEM.Security.CommonMassEvent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Mass

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M : Nat}

def any (m : Nat) : Residual.Rule m := fun _ ↦ true

variable (J : Design m q k L M) (p : Residual.Rule m)

def Admits (p : Residual.Rule m) (k : Nat) : Prop :=
  ∀ t, Game.Accept k true t → p t = true

theorem admits_any : Admits (any m) k := fun _ _ ↦ rfl

theorem admits_verdict : Admits (verdict (U := User m) k) k :=
  fun t hs ↦ (verdict_iff k t).mpr hs

def probe (r : Fin L) : Component m q where
  mask := J.mask r
  test t := ((t.guess && p t) && J.ok t) && J.choose t r

theorem probe_iff (r : Fin L) (t : Transcript (User m)) :
    (probe J p r).Accept t ↔
      ((t.guess = true ∧ p t = true) ∧ J.ok t = true) ∧ J.choose t r = true := by
  simp only [Component.Accept, probe, Bool.and_eq_true]

theorem guess (r : Fin L) (t : Transcript (User m)) (yes : (probe J p r).Accept t) :
    t.guess = true := ((probe_iff J p r t).mp yes).1.1.1

structure Strong (use : User m → Nat → Prop) : Prop where
  permits : Admits p k
  count : ∀ t, t.guess = true → p t = true → J.ok t = true →
    (Finset.univ.filter fun r ↦ J.choose t r).card = M
  includes : ∀ r, Includes (probe J p r) use
  enough : ∀ r t, Timing.Actual t.dag t.log → (probe J p r).Accept t →
    (J.mask r).Rostered t.dag t.log ∧ (J.mask r).OutsideWallet t.log k

variable {J p} {use : User m → Nat → Prop}

theorem Strong.sub (good : Strong J p use) {r : Fin L} {t : Transcript (User m)}
    (yes : (cell J r).Accept t) : (probe J p r).Accept t := by
  obtain ⟨⟨score,ok⟩,hit⟩ := (cell_iff _ _ _).mp yes
  exact (probe_iff ..).mpr ⟨⟨⟨score.2,good.permits t score⟩,ok⟩,hit⟩

theorem Strong.sound (good : Strong J p use) : Sound J use where
  includes r t yes := good.includes r t (good.sub yes)
  enough r t actual yes := good.enough r t actual (good.sub yes)

theorem of_sound (good : Sound J use) : Strong J (verdict k) use := by
  have eq (r : Fin L) (t : Transcript (User m)) (yes : (probe J (verdict k) r).Accept t) :
      (cell J r).Accept t := by
    obtain ⟨⟨⟨_,pass⟩,ok⟩,chosen⟩ := (probe_iff ..).mp yes
    exact (cell_iff ..).mpr ⟨⟨(verdict_iff k t).mp pass,ok⟩,chosen⟩
  exact ⟨admits_verdict, fun t _ pass ↦ J.count t ((verdict_iff k t).mp pass),
    fun r t yes ↦ good.includes r t (eq r t yes),
    fun r t actual yes ↦ good.enough r t actual (eq r t yes)⟩

theorem menu (C : Menu m q L) (k : Nat) (use : Access m) (permits : Admits p k) :
    Strong (C.design k use) p (fun a c ↦ use a c = true) := by
  have hit {r : Fin L} {t : Transcript (User m)}
      (yes : (probe (C.design k use) p r).Accept t) : ValidMask use k t (C.mask r) := by
    obtain ⟨⟨_,ok⟩,take⟩ := (probe_iff ..).mp yes
    have eq : C.pick k use t = r := of_decide_eq_true take
    rw [← eq]
    exact (fits_iff ..).mp ok
  refine ⟨permits, ?_, ?_, fun _ _ _ yes ↦ (hit yes).2⟩
  · intro t _ _ _
    change (Finset.univ.filter fun r ↦ decide (C.pick k use t = r)).card = 1
    rw [show (Finset.univ.filter fun r ↦ decide (C.pick k use t = r)) = {C.pick k use t} by
      ext r; simp [eq_comm], Finset.card_singleton]
  · intro r t yes i a c read ask up
    exact (hit yes).1 i ⟨⟨a,c,read,ask⟩,a,up⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Mass
