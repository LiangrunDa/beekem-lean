module

public import Proofs.BeeKEM.Security.PhaseRepeatedRowsCover
public import Proofs.BeeKEM.Security.PhaseRepeatedSeries

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

namespace Rows

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m d : Nat} {a b : User m} {xs : List (User m)}
    {i : Wide.Slot q} {s : View} {rs : List Nat}

variable {Ω : Type} (D : Data (User m) Ω P (n+1)) (f : Transform Ω (n+1))
    (k : Nat) (w : Nat → Bool) (ω : SingleChallenge.Coins Ω (Bits (n+1)))
    (good : (a :: b :: xs).Nodup) (next : Bool → Rounds) (use : Common.Access m)

include good in
theorem actor :
    let t := (D.derived f).game.run (Cycles.actor a b xs next) k w ω
    BeePred t.dag k t.log → Common.ValidMask use k t
      ((program m q (xs.length+5)).plan.selected 0 t) := by
  obtain ⟨x,y⟩ := ω
  intro t safe
  obtain ⟨_,g,h,_,_,_,log⟩ := score D f k x y w good next
  exact cover good h.secondMem log (actual_derived D k (x,y) w _ f) safe

theorem realized {l : Nat} {A : Wide.Player P (n+1) m} (ok : Realized l A) :
    let t := (D.derived f).game.run A k w ω
    BeePred t.dag k t.log → Common.ValidMask use k t
      ((program m q (l+5)).plan.selected 0 t) := by
  obtain ⟨a,b,xs,next,good,rfl,rfl⟩ := ok
  exact actor D f k w ω good next use

theorem selected {l : Nat} {A : Wide.Player P (n+1) m} (ok : Realized l A) :
    let t := (D.derived f).game.run A k w ω
    BeePred t.dag k t.log →
      ((program m q (l+5)).plan.earliest (by decide) k use).ok t = true :=
  fun safe ↦ (RowPlan.earliest_iff ..).mpr ⟨0,realized D f k w ω use ok safe⟩

section Families

variable {P : Nat → Suite} {n m q l r d h : Nat → Nat}

def series (m q l : Nat → Nat) (z : Nat) (_ : Nat) : Common.Pack.Online (m z) (q z) 1 :=
  program (m z) (q z) (l z+5)

abbrev plans (l r d : Nat → Nat) := series (Series.people l) (Series.queries l r d) l

theorem covered (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (positive n z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (positive n z))
    (A : Derived.Actors P (positive n) m q)
    (shape : ∀ z tags, Realized (l z) (A z tags)) (z k : Nat) (w : Nat → Bool)
    (x : Draw (P z) (m z) (q z) (h z)) (y : Nat → Bits (positive n z)) (use : Common.Access (m z)) :
    let D := generate _ _ _ (hh z) (K z) (e z)
    let t := (D.derived (f z)).game.run (A z (Derived.tags x)) k w (x,y)
    Game.Accept k true t →
      ∃ i, Common.ValidMask use k t ((series m q l z k).plan.selected i t) :=
  fun ok ↦ ⟨0,realized (generate _ _ _ (hh z) (K z) (e z)) (f z) k w (x,y) use
    (shape z (Derived.tags x)) ok.1⟩

theorem all_covered (l r d : Nat → Nat)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (positive n z))
    (f : ∀ z, Transform (Draw (P z) (Series.people l z) (Series.queries l r d z)
      (Series.levels l r d z)) (positive n z)) (z k : Nat) (w : Nat → Bool)
    (x : Draw (P z) (Series.people l z) (Series.queries l r d z) (Series.levels l r d z))
    (y : Nat → Bits (positive n z)) (use : Common.Access (Series.people l z)) :
    let D := generate _ _ _ (Series.depth l r d z) (K z) (e z)
    let t := (D.derived (f z)).game.run (Series.family P n l r d z) k w (x,y)
    Game.Accept k true t →
      ∃ i, Common.ValidMask use k t ((plans l r d z k).plan.selected i t) :=
  covered (l := l) (Series.depth l r d) K e f (Series.tagged P n l r d)
    (fun _ _ ↦ All.shape _ _) z k w x y use

end Families
end Rows
end Cycles
end Proofs.BeeKEM.Security.Live.Phase
