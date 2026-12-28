module

public import Proofs.BeeKEM.Security.PhaseTrafficScanMain
public import Proofs.BeeKEM.Security.ResidualSupport

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Online Serial throughRow)
open Pack.Labeling (Site Limits Palette permitted_initial permitted_row)
open Learning.BatchFit.Prune
open Learning.Joint.Meter.Color (Lookup Program)
open Pack.Meter (Routine)
open Cost (Tick ViewBound)

open Phase.Auto (Cuts)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (originals DerivedCode)

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N : Nat → Nat}
    {J : Cuts q N} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {B : Derived.Actors P bits m q}

open MeasureTheory
open Lottery.Retry (mean_const)
open Residual (Amount magnitude)
variable {L W : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {S : ∀ z, Sources (P z) Unit}

namespace Family

variable (T : Family m q L W)

def Covers (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (B : Derived.Actors P bits m q) (z k : Nat)
    (x : Draw (P z) (m z) (q z) (h z)) : Prop :=
  ∀ y, let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
       let t := Public.visible ((D.derived (f z)).game.run (B z (Derived.tags x)) k
         (fun _ ↦ false) (x,y))
       Game.Accept k true t → ∃ j, Between (T.field z k) k (T.rows z k) j t

noncomputable def risk (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (B : Derived.Actors P bits m q) : Amount :=
  fun z k ↦ (draws (S z) (m z) (q z) (h z)).real {x | ¬T.Covers hh K e f B z k x}

variable {T}

theorem support (J : Cuts q N) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (B : Derived.Actors P bits m q) (T : Family m q L W) :
    Shard.Supported J hh K e S f B (T.rules bits N) 0 (T.risk hh K e S f B) := by
  intro z k hk
  refine ⟨fun _ ↦ T.risk hh K e S f B z k,?_,?_⟩
  · intro u
    let pool := {t | ∃ j, Between (T.field z k) k (T.rows z k) j t}
    refine ⟨pool,buckets _ (fun _ mem ↦ mem),?_⟩
    let μ := draws (S z) (m z) (q z) (h z)
    let ν := law μ (uniform (bits z))
    let bad := {x | ¬T.Covers hh K e f B z k x}
    have first : MeasurePreserving Prod.fst ν μ := measurePreserving_fst
    apply le_trans _ (ENNReal.toReal_mono (measure_ne_top _ _) (first.measure_preimage_le bad))
    refine measureReal_mono ?_
    rintro ⟨x,y⟩ badRun
    change ¬T.Covers hh K e f B z k x
    intro good
    apply badRun
    intro bit win
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let A := B z (Derived.tags x)
    let a := Phase.stage (J z) k u A
    let input := ticket (bits z) (N z) (q z+1) u
    let j := input.1
    let p := truncate (((J z).ord j).trans ((J z).le j)) input.2
    have cap := game_capture D (f z) A k p bit ((J z).ord j) (x,y)
    let w := switch (boundary ((J z).left j) ((J z).right j) bit)
    obtain ⟨b,eq⟩ := Residual.realized D (f z) (fun _ ↦ A) k x (attach p (x,y)).2 w
    have complete : Game.Accept k true (Public.visible ((D.derived (f z)).game.run A k
      (fun _ ↦ false) (x,b))) → ∃ i, Between (T.field z k) k (T.rows z k) i
        (Public.visible ((D.derived (f z)).game.run A k (fun _ ↦ false) (x,b))) := good b
    rw [← eq] at complete
    obtain ⟨i,yes⟩ := complete (cap.score.mp win)
    exact ⟨i,captured yes (T.stable z k) cap (Pack.serial_derived D (f z) A k _ _)
      (Pack.serial_derived D (f z) a k (fun _ ↦ bit) (x,y))⟩
  · rw [mean_const ((J z).nonempty (bits z))]

theorem rare (ok : UniformSmall (magnitude (T.risk hh K e S f B))) :
    Shard.Unary.Covered J hh K e S f B (T.rules bits N) :=
  ⟨0,_,ok,support J hh K e S f B T⟩

theorem ideal (ok : ∀ z k, 1 ≤ k → ∀ᵐ x ∂draws (S z) (m z) (q z) (h z),
    T.Covers hh K e f B z k x) :
    Shard.Unary.Covered J hh K e S f B (T.rules bits N) := by
  apply rare
  obtain ⟨ε,small,zero⟩ := (Learning.Teach.no_exceptions :
    UniformSmall (magnitude (fun _ _ ↦ 0)))
  refine ⟨ε,small,fun z k hk ↦ ?_⟩
  have nil : T.risk hh K e S f B z k = 0 := by
    have nz : draws (S z) (m z) (q z) (h z) {x | ¬T.Covers hh K e f B z k x} = 0 :=
      measure_eq_zero_iff_ae_notMem.mpr ((ok z k hk).mono fun _ good miss ↦ miss good)
    rw [risk,measureReal_def,nz,ENNReal.toReal_zero]
  simp only [magnitude,nil]
  exact zero z k hk

end Family

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows
