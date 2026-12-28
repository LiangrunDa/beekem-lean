module

public import Proofs.BeeKEM.Security.CommonKeyedSearch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L M B : Nat}

open Neighborhood (Coord)

namespace Policy

variable (D : Policy P m q h B) (T : Table P m q h) (k : Nat)

theorem chosen {r : Fin (Size m q B)} {t : Transcript (User m)}
    (yes : (D.design T k).choose t r = true) :
    code r = Sum.elim (D.first T (group r)) (fun s ↦ D.row T (group r) s t.log) := by
  have eq : r = D.label T ((D.plan T).first D.pos k D.use t) t := of_decide_eq_true yes
  rw [eq,group_label,label,code_index]

theorem strong {p : Residual.Rule m} (permit : Mass.Admits p k) :
    Mass.Strong (D.design T k) p (fun u c ↦ D.use u c = true) := by
  have hit (r : Fin (Size m q B)) (t)
      (yes : (Mass.probe (D.design T k) p r).Accept t) :
      ValidMask D.use k t ((D.design T k).mask r) := by
    obtain ⟨⟨_,ok⟩,take⟩ := (Mass.probe_iff ..).mp yes
    have eq : r = D.label T ((D.plan T).first D.pos k D.use t) t := of_decide_eq_true take
    change ValidMask D.use k t (mask r)
    rw [eq,mask_label]
    exact (fits_iff ..).mp ok
  refine ⟨permit,?_,?_,fun _ _ _ yes ↦ (hit _ _ yes).2⟩
  · intro t _ _ _
    let r := D.label T ((D.plan T).first D.pos k D.use t) t
    change (Finset.univ.filter fun i ↦ decide (i = r)).card = 1
    rw [show (Finset.univ.filter fun i ↦ decide (i = r)) = {r} by ext; simp,
      Finset.card_singleton]
  · intro r t yes i a c read ask up
    exact (hit r t yes).1 i ⟨⟨a,c,read,ask⟩,a,up⟩

variable (F : Family P m q h B) (hh : 0 < h) (g : MapKey P n)
    (fill : P.SK) (A : Derived.Tagged P n m q) (pad : Bits n)

theorem recover (j : Slot q) (b : Bool) (r : Fin (Size m q B)) (v : Input P n m q h)
    (clean : Agrees v.side.1.1.1)
    (pass : (transcript (mask r) hh g fill k A pad j b v).guess = true)
    (take : ((F v.tags).design (view (mask r) j v) k).choose
      (transcript (mask r) hh g fill k A pad j b v) r = true) :
    let R := search F hh g fill k A pad
    R.decoder.solve j b (R.decoder.group j b r) v = some r := by
  intro R
  have eq := (F v.tags).chosen _ _ take
  have done : R.guess j b (R.group j b r) v R.steps = R.code r := by
    refine R.recover_at j b r v order order_lt ?_
    intro c a earlier
    change ∀ y, order y < order c → a y = code r y at earlier
    change next F hh g fill k A pad j b (group r) v a c = code r c
    cases c with
    | inl u =>
      refine ((F v.tags).first_eq (group r) j v (N := unpack a) (W := mask r)
        (u := u) (fun l lt ↦ earlier (.inl l) lt)).trans (congrFun eq (.inl u)).symm
    | inr s =>
      have same : Before s (mask r) (unpack a) := by
        constructor
        · funext u
          exact (earlier (.inl u) (by simp only [order]; omega)).symm
        · intro i lt
          exact (earlier (.inr i) (Nat.add_lt_add_left lt _)).symm
      have log := through hh g fill k A pad j b v clean same pass
      exact ((F v.tags).row_eq (group r) j v same.truncated log.symm).symm.trans
        (congrFun eq (.inr s)).symm
  change R.gather j b (R.group j b r) (R.guess j b (R.group j b r) v R.steps) = some r
  rw [done]
  exact Search.coords_correct start (next F hh g fill k A pad) (m+1+(q+1)) j b r

end Policy

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Keyed
