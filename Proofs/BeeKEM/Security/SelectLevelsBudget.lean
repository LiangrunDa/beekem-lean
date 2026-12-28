module

public import Proofs.BeeKEM.Security.SelectLevelsMain
public import Proofs.BeeKEM.Security.SelectLevelsCodeLaw
public import Proofs.BeeKEM.Security.SelectLevelsQueryLaw
public import Proofs.BeeKEM.Security.SelectLevelsAdvice
public import Proofs.BeeKEM.Security.OraclePaperCore
public import Proofs.BeeKEM.Security.OracleRandomBitsCapStable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Wide.Select.Meter (Classifier)
open Phase.Learning.Meter (Generator)

abbrev Classifiers (G : Plans m q L) := ∀ z k, Classifier (G z k).part

def Cheap {G : Plans m q L} (C : Classifiers G) :=
  ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → (C z k).Within (p z)

def packed (G : Plans m q L) (d : Target.Selectors m q) (h : Nat → Nat) : Plans m q L :=
  fun z k ↦ (G z k).packed (h z) (d z).2.2.1

def sites (L : Nat → Nat) (d : Target.Selectors m q) (z : Nat) :=
  L z * ((d z).2.2.1.val + 1)

theorem sites_poly (pl : PolyBound L) (pq : PolyBound q) (d : Target.Selectors m q) :
    PolyBound (sites L d) := by
  obtain ⟨c,a,ok⟩ := pl.mul (pq.add (PolyBound.const 1))
  exact ⟨c,a,fun z hz ↦ (Nat.mul_le_mul_left _ (d z).2.2.1.isLt).trans (ok z hz)⟩

variable {X : Nat → Type}

def charge {Y : Type} (p : Program Y) (fee : Nat) : Program Y where
  width := p.width
  read t := ⟨(p.read t).value,(p.read t).steps + fee⟩

theorem charge_gap {Y Ω : Type} [MeasurableSpace Ω] (p : Program Y) (fee : Nat)
    (μ : Measure Ω) (test : Bool → Y → Ω → Bool) :
    (charge p fee).gap μ test = p.gap μ test := rfl

def preload (L h : Nat → Nat) (d : Target.Selectors m q)
    (S : Setup P bits) (A : Phase.Private.DrawCode (fun _ ↦ 0) X) (z : Nat) :=
  8 * (Advice.width (m z) (h z) (L z) (d z).2.2.1 + L z * (q z+1)) +
    (A z ⟨0,Phase.Private.positive _ z⟩).steps +
    ((S.pairs z).run (fun _ ↦ false)).steps + q z + 16

theorem preload_poly (d : Target.Selectors m q)
    {S : Setup P bits} {A : Phase.Private.DrawCode (fun _ ↦ 0) X}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)
    (ok : S.Fast) (active : Phase.Private.Fast A) : PolyBound (preload L h d S A) := by
  obtain ⟨u,pu,time⟩ := active
  obtain ⟨v,pv,draw⟩ := ok.pairs.cost
  have read := (Advice.width_poly pm pq ph pl (fun z ↦ (d z).2.2.1)).add
    (pl.mul (pq.add (PolyBound.const 1)))
  obtain ⟨c,r,high⟩ :=
    (((((PolyBound.const 8).mul read).add pu).add pv).add pq).add (PolyBound.const 16)
  refine ⟨c,r,fun z hz ↦ le_trans ?_ (high z hz)⟩
  exact Nat.add_le_add_right (Nat.add_le_add_right
    (Nat.add_le_add (Nat.add_le_add_left (time z _) _) (draw z _)) _) _

def bounded (q fee : Nat → Nat) (a : Programs X) : Programs X :=
  fun z k ↦ charge (a z (clipped q z k)) (fee z)

theorem bounded_fast {price : ∀ z, X z → Nat → Prop} {a : Programs X}
    {fee : Nat → Nat} (q : Nat → Nat) (small : PolyBound fee) (fast : RandomBits.Fast price a) :
    RandomBits.Fast price (bounded q fee a) := by
  obtain ⟨p,pp,run⟩ := fast
  refine ⟨_,pp.add small,?_⟩
  intro z k pos
  have ok := run z _ (clipped_pos q z pos)
  refine ⟨ok.1.trans (Nat.le_add_right _ _),?_⟩
  intro t
  obtain ⟨r,cost,done⟩ := ok.2 t
  refine ⟨r,?_,done⟩
  change (a z (clipped q z k) |>.read t).steps + fee z + r ≤ p z + fee z
  rw [Nat.add_right_comm]
  exact Nat.add_le_add_right cost _

theorem bounded_stable (q fee : Nat → Nat) (a : Programs X)
    (rate : ∀ z, Program (X z) → ℝ) :
    RandomBits.Unary.Stabilizes rate (fun z ↦ q z+2) (fun b ↦ b = bounded q fee a) := by
  rintro _ rfl z k pos
  refine ⟨_,clipped_pos q z pos,clipped_le q z k,?_⟩
  simp only [bounded,clipped,Phase.cap,min_assoc,min_self]

def cut {Y : Nat → Type} (q : Nat → Nat) (a : ∀ z, Nat → Y z) :=
  fun z k ↦ a z (clipped q z k)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
