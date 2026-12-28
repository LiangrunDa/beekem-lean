module

public import Proofs.BeeKEM.Security.CommonCostAdaptiveRepairPath

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter.Sheet

open MeasureTheory

variable {P : Nat → Suite} {m q h L bits : Nat → Nat} {I σ : Nat → Type}
    (F : Family P m q h L I σ) (d : Nat → Nat)

def repair : Family P m q h L I (fun z ↦ σ z × List (Field (m z) (q z))) :=
  fun z k ↦ (F z k).repair (d z)

theorem fast_repair (ok : Fast F d) : Fast (repair F d) d := by
  obtain ⟨p,pp,single⟩ := ok.single
  exact ⟨ok.depth,_,Builder.repair_poly ok.depth pp,fun z k hk ↦
    (F z k).repair_steps (d z) (single z k hk)⟩

def Unrestricted : Prop :=
  ∀ z k, 1 ≤ k → ∀ input w, ((F z k).final (d z) input w).access = all (m z)

theorem unrestricted_repair (ok : Unrestricted F d) : Unrestricted (repair F d) d := by
  intro z k hk input w
  exact ((F z k).access_repair (d z) input w).trans (ok z k hk input w)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (start : ∀ z, Tags (P z) (q z) → I z)
    (S : ∀ z, Batch.Path.Sources (P z) Unit) (A : Derived.Actors P bits m q)

theorem allowed_all (ok : Unrestricted F d) : Allowed F d start S A := by
  intro z k hk
  refine ae_of_all _ fun x _ ↦ ?_
  rw [ok z k hk]
  simpa only [all,eq_self] using Public.Reads.all (A z (Derived.tags x))

def Reads : Prop :=
  ∀ z k, 1 ≤ k → ∀ᵐ x ∂draws (S z) (m z) (q z) (h z),
    let input := start z (Derived.tags x)
    let w := Adaptive.tape x
    Public.Reads
      (fun a c ↦ ((F z k).final (d z) input w).access a c = true)
      (A z (Derived.tags x))

theorem reads_all (ok : Unrestricted F d) : Reads F d start S A := by
  intro z k hk
  refine ae_of_all _ fun x ↦ ?_
  dsimp only
  rw [ok z k hk]
  simpa only [all,eq_self] using Public.Reads.all (A z (Derived.tags x))

theorem allowed_repair (ok : Reads F d start S A) : Allowed (repair F d) d start S A := by
  intro z k hk
  refine (ok z k hk).mono fun x reads _ ↦ ?_
  simp only [repair,Factory.access_repair]
  exact reads

variable (D : ∀ z, Data (User (m z)) (Draw (P z) (m z) (q z) (h z)) (P z) (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))

def One : Prop :=
  ∀ z k, 1 ≤ k → ∀ᵐ x ∂draws (S z) (m z) (q z) (h z), ∀ y,
    let t := Public.visible (((D z).derived (f z)).game.run (A z (Derived.tags x))
      k (fun _ ↦ false) (x,y))
    let input := start z (Derived.tags x)
    let w := Adaptive.tape x
    let log := ((F z k).result (d z) input w).2
    let out := (F z k).final (d z) input w
    Game.Accept k true t → ∃ r, Compatible log (out.menu.mask r) ∧
      ValidMask out.access k t (out.menu.mask r)

theorem full_repair (ok : One F d start S A D f) :
    Full (repair F d) d start S A D f := by
  intro z k hk
  refine (ok z k hk).mono fun x hit y pass ↦ ?_
  obtain ⟨r,good,valid⟩ := hit y pass
  let input := start z (Derived.tags x)
  let w := Adaptive.tape x
  refine ⟨(F z k).permitted_repair (d z) input w good,r,?_⟩
  simp only [repair,Factory.access_repair]
  rw [(F z k).survives (d z) input w r good]
  exact valid

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter.Sheet
