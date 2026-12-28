module

public import Proofs.BeeKEM.Security.PhaseLearningPruneSupported
public import Proofs.BeeKEM.Security.PhaseCostTicket

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Advice

open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open HeldOut (Trace)

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide.Select.Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open scoped ENNReal
open Pack.Keyed (Policy)

section Literal

variable {n m q N B W : Nat}

abbrev Note (n m q N B W : Nat) :=
  Seed n N (q+1) × Bits (Teach.capacity m q B W)

def address (m q B W : Nat) :
    Fin B × Feature.Cell m q W ≃ Fin (Teach.capacity m q B W) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans
    finSumFinEquiv)).trans finProdFinEquiv

def record (d : Seed n N (q+1)) (D : Online m q B) (W : Nat) : Note n m q N B W :=
  (d,fun j ↦ encode W D ((address m q B W).symm j))

def read (a : Note n m q N B W) : Code m q B W :=
  fun j ↦ a.2 (address m q B W j)

theorem read_record (d : Seed n N (q+1)) (D : Online m q B) (W : Nat) :
    read (record d D W) = encode W D := by
  funext j
  simp [read,record]

def length (n m q N B W : Nat) :=
  Nat.clog 2 (N * 2^(n*(q+1))) + Teach.capacity m q B W

theorem select {u : Nat} (pos : 0 < u) (a b : Fin u → ℝ) {δ : ℝ} (le : mean b ≤ δ) :
    ∃ i, |mean a| ≤ δ + (|a i| - b i) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |a i| - b i)
    ⟨⟨0,pos⟩,Finset.mem_univ _⟩
  refine ⟨i,?_⟩
  calc
    |mean a| ≤ mean (fun j ↦ |a j|) := by
      rw [mean,abs_div,Nat.abs_cast]
      exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ mean (fun j ↦ b j + (|a i| - b i)) := by
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun j hj ↦ ?_) (by positivity)
      exact (sub_le_iff_le_add'.mp (hi j hj))
    _ = mean b + (|a i| - b i) := by
      rw [mean,Finset.sum_add_distrib,add_div]
      exact congrArg (mean b + ·) (mean_const pos _)
    _ ≤ _ := add_le_add_left le _

end Literal

variable {bits m q N B W : Nat → Nat}

abbrev Notes (bits m q N B W : Nat → Nat) :=
  ∀ z, Note (bits z) (m z) (q z) (N z) (B z) (W z)

theorem length_poly (pn : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q)
    (pN : PolyBound N) (pB : PolyBound B) (pW : PolyBound W) :
    PolyBound (fun z ↦ length (bits z) (m z) (q z) (N z) (B z) (W z)) :=
  PolyBound.add (Phase.Meter.seed_short pn pN.clog_two (pq.add (PolyBound.const 1)))
    (Teach.capacity_poly pm pq pB pW)

theorem uniform_notes {X : Nat → Type} [∀ z, Fintype (X z)] (inh : ∀ z, Nonempty (X z))
    (a : ∀ z, Nat → X z → ℝ≥0∞)
    (tiny : ∀ f : ∀ z, X z, UniformSmall (fun z k ↦ a z k (f z))) :
    UniformSmall (fun z k ↦ ⨆ x, a z k x) := by
  classical
  let score (z : Nat) (x : X z) := ⨆ k : Nat, ⨆ _ : 1 ≤ k, a z k x
  have best (z : Nat) : ∃ x, ∀ y, score z y ≤ score z x := by
    obtain ⟨x,_,hx⟩ := Finset.exists_max_image Finset.univ (score z)
      ⟨(inh z).some, Finset.mem_univ _⟩
    exact ⟨x,fun y ↦ hx y (Finset.mem_univ y)⟩
  choose f hf using best
  obtain ⟨ε,small,le⟩ := tiny f
  refine ⟨ε,small,fun z k hk ↦ iSup_le fun y ↦ ?_⟩
  have low : a z k y ≤ score z y := le_iSup₂ (f := fun j (_ : 1 ≤ j) ↦ a z j y) k hk
  exact low.trans ((hf z y).trans (iSup₂_le fun j hj ↦ le z j hj))

variable {P : Nat → Suite}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {h : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

variable {J : Cuts q N}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} {F : Fields bits m q N W} {err : Amount}

def policy (F : Fields bits m q N W) (pos : ∀ z, 0 < B z)
    (z k : Nat) (a : Note (bits z) (m z) (q z) (N z) (B z) (W z)) (P : Suite) (h : Nat) :
    Policy P (m z) (q z) h (B z) :=
  install P h (pos z) (F z k a.1) (BatchFit.decode (read a))

noncomputable def risk (J : Cuts q N) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (F : Fields bits m q N W) (pos : ∀ z, 0 < B z)
    (z k : Nat) (a : Note (bits z) (m z) (q z) (N z) (B z) (W z)) : ℝ :=
  Joint.risk k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
    (fun t ↦ stage (J z) k a.1 (A z t)) (S z)
    (Policy.profile (fun _ ↦ policy F pos z k a (P z) (h z)))

theorem witness (pos : ∀ z, 0 < B z)
    (ok : Supported J hh K e S f A F B err) (z k : Nat) (hk : 1 ≤ k)
    (value : Seeds bits q N z → ℝ) :
    ∃ a, |mean value| ≤ err z k +
      (|value a.1| - risk J hh K e S f A F pos z k a) := by
  obtain ⟨b,each,price⟩ := ok z k hk
  obtain ⟨d,hd⟩ := select ((J z).nonempty (bits z)) value b price
  obtain ⟨pool,⟨D,valid⟩,rare⟩ := each d
  refine ⟨record d D (W z),hd.trans (add_le_add_right (sub_le_sub_left ?_ _) _)⟩
  refine le_trans ?_ rare
  rw [risk,policy,read_record]
  refine measureReal_mono ?_
  intro ω bad eligible
  obtain ⟨b,score,miss⟩ := bad
  obtain ⟨i,hit⟩ := valid _ (eligible b score)
  have actual : Replayed (Joint.outputs J hh K e f A z k d ω b) :=
    Replayed.derived _ _ _ _ _ _ _
  exact miss ⟨i,((between_iff k).mpr hit).valid actual⟩

theorem pad (ok : Supported J hh K e S f A F B err) :
    Supported J hh K e S f A F (fun z ↦ B z + 1) err := by
  intro z k hk
  obtain ⟨b,each,price⟩ := ok z k hk
  refine ⟨b,fun d ↦ ?_,price⟩
  obtain ⟨pool,⟨D,valid⟩,rare⟩ := each d
  let E : Online (m z) (q z) (B z + 1) :=
    ⟨Fin.cases (fun _ ↦ false) D.initial, Fin.cases (fun _ _ ↦ false) D.read⟩
  refine ⟨pool,⟨E,fun x hx ↦ ?_⟩,rare⟩
  obtain ⟨i,w⟩ := valid x hx
  exact ⟨i.succ,w.initial,w.row,w.wallet⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Advice
