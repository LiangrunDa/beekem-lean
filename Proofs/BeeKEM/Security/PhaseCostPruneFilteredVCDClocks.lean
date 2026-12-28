module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Neighborhood (Coord)
open Peel (Active On)

section History

variable {α X : Type} {L d B n : Nat}
    {allow : α → Prop} {read : X → α → Bool} {xs : Set X}

def History (allow : α → Prop) (read : X → α → Bool) (xs : Set X) (B : Nat) : Prop :=
  ∃ label : X → Fin B, ∀ x ∈ xs, ∀ y ∈ xs, label x = label y →
    ∀ c, allow c → read x c = read y c

theorem History.card [DecidableEq α] [Fintype α] {hot : α → Bool} {Y : Fin n → X}
    {I : Finset (Fin n)} (ok : History allow read xs B)
    (sub : ∀ c, hot c = true → allow c) (on : ∀ i ∈ I, Y i ∈ xs) :
    (I.image (fun i ↦ signature hot read (Y i))).card ≤ B := by
  classical
  obtain ⟨label,same⟩ := ok
  let g := fun i ↦ signature hot read (Y i)
  let T := I.image g
  have lift (t : T) : ∃ i ∈ I, g i = t.val := Finset.mem_image.mp t.2
  choose f mem code using lift
  have inj : Function.Injective (fun t : T ↦ label (Y (f t))) := by
    intro u v eq
    apply Subtype.ext
    rw [← code u,← code v]
    ext c
    by_cases h : hot c = true
    · simp [g,signature,h,same _ (on _ (mem u)) _ (on _ (mem v)) eq c (sub _ h)]
    simp [g,signature,h]
  exact (Fintype.card_coe T).symm.le.trans
    ((Fintype.card_le_of_injective _ inj).trans_eq (Fintype.card_fin _))

variable {T : Type} [Fintype T]

def Clocks (allow : α → Prop) (read : X → α → Bool) (xs : Set X)
    (L d : Nat) (T : Type) : Prop :=
  ∃ (mode : X → Fin L) (tick : X → Fin d → Nat)
    (test : Fin L → Fin d → T → Nat → Prop),
    (∀ i j u a b, a ≤ b → test i j u a → test i j u b) ∧
    ∀ x ∈ xs, ∀ y ∈ xs, mode x = mode y →
      (∀ j u, test (mode x) j u (tick x j) ↔ test (mode y) j u (tick y j)) →
      ∀ c, allow c → read x c = read y c

def price (L d w : Nat) := L * (w+1)^d

theorem Clocks.history (ok : Clocks allow read xs L d T) :
    History allow read xs (price L d (Fintype.card T)) := by
  classical
  obtain ⟨mode,tick,test,mono,same⟩ := ok
  let S := fun (x : X) (j : Fin d) ↦
    Finset.univ.filter fun t ↦ test (mode x) j t (tick x j)
  let rank := fun (x : X) (j : Fin d) ↦
    (⟨(S x j).card,Nat.lt_succ_of_le (Finset.card_le_univ _)⟩ : Fin (Fintype.card T+1))
  let R := Fin L × (Fin d → Fin (Fintype.card T+1))
  have count : Fintype.card R = price L d (Fintype.card T) := by
    simp only [R,price,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  let code := Fintype.equivFinOfCardEq count
  refine ⟨fun x ↦ code (mode x,rank x),?_⟩
  intro x hx y hy eq
  obtain ⟨branch,levels⟩ := Prod.mk.inj (code.injective eq)
  apply same _ hx _ hy branch
  intro j t
  have sizes : (S x j).card = (S y j).card := congrArg Fin.val (congrFun levels j)
  have sets : S x j = S y j := by
    rcases le_total (tick x j) (tick y j) with h|h
    · apply Finset.eq_of_subset_of_card_le _ sizes.ge
      intro t mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mono _ _ _ _ _ h (branch ▸ (Finset.mem_filter.mp mem).2)⟩
    symm
    apply Finset.eq_of_subset_of_card_le _ sizes.le
    intro t mem
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      mono _ _ _ _ _ h (branch.symm ▸ (Finset.mem_filter.mp mem).2)⟩
  simpa only [S,Finset.mem_filter,Finset.mem_univ,true_and] using
    (show t ∈ S x j ↔ t ∈ S y j by rw [sets])

end History

section Op

variable {m q k W B n d L r : Nat} {F : Feature m q W} {xs : Set (Trace m)} {b : Bool}

theorem of_history {R : Trace m → Prop} (yes : Clear q k xs)
    (ok : History (relevant F k xs) (side F k b) {v | v ∈ xs ∧ R v} B) :
    Blend.Candidate F k B xs R (select F k b) := by
  constructor
  · intro n Y a x on sub
    apply follows (g := key F k b Y a) (fun i hi ↦ (sub i hi).1)
    apply History.card (Y := Y) ok (hot_relevant on)
    intro i hi
    obtain ⟨mem,r⟩ := sub i (Finset.mem_filter.mp hi).2
    exact ⟨on i mem,r⟩
  intro n Y a on i j hi hj
  obtain ⟨ai,li⟩ := (Bool.and_eq_true ..).mp hi
  obtain ⟨aj,lj⟩ := (Bool.and_eq_true ..).mp hj
  exact matching yes on ai aj (alike a (key F k b Y a) _ li lj)

def Profiles (F : Feature m q W) (k B : Nat) (xs : Set (Trace m)) : Prop :=
  Clear q k xs ∧ ∃ R : Bool → Trace m → Prop,
    (∀ v ∈ xs, R true v ∨ R false v) ∧
    ∀ b, History (relevant F k xs) (side F k b) {v | v ∈ xs ∧ R b v} B

theorem Profiles.mono {C : Nat} (ok : Profiles F k B xs) (le : B ≤ C) :
    Profiles F k C xs := by
  obtain ⟨yes,R,split,h⟩ := ok
  refine ⟨yes,R,split,fun b ↦ ?_⟩
  obtain ⟨f,cmp⟩ := h b
  exact ⟨fun x ↦ (f x).castLE le,fun x hx y hy same ↦
    cmp x hx y hy (Fin.ext (congrArg (@Fin.val C) same))⟩

theorem Profiles.good (ok : Profiles F k B xs) :
    Peel.Good F k (B+B) xs (action F k) := by
  obtain ⟨yes,R,split,h⟩ := ok
  exact Blend.good (of_history yes (h true)) (of_history yes (h false)) split

theorem profiles (yes : Clear q k xs)
    (ok : History (relevant F k xs) (side F k b) xs B) :
    Profiles F k B xs := by
  obtain ⟨name,cmp⟩ := ok
  refine ⟨yes,fun j _ ↦ j = b,fun _ _ ↦ by cases b <;> simp,?_⟩
  intro j
  refine ⟨name,?_⟩
  intro x hx y hy eq
  rw [show j = b from hx.2]
  exact cmp _ hx.1 _ hy.1 eq

def Windows (F : Feature m q W) (k L d r : Nat) (b : Bool) (xs : Set (Trace m)) : Prop :=
  ∃ (mode : Trace m → Fin L) (tick : Trace m → Fin d → Nat)
    (win : Fin L → Coord m q → Fin d → Fin r → Nat × Nat),
    ∀ x ∈ xs, ∀ y ∈ xs, mode x = mode y → ∀ c, relevant F k xs c →
      (∀ j t, tick x j ∈ Set.Ico (win (mode x) c j t).1 (win (mode x) c j t).2 ↔
        tick y j ∈ Set.Ico (win (mode y) c j t).1 (win (mode y) c j t).2) →
      side F k b x c = side F k b y c

theorem Windows.clocks (ok : Windows F k L d r b xs) :
    Clocks (relevant F k xs) (side F k b) xs L d (Coord m q × Fin r × Bool) := by
  obtain ⟨mode,tick,win,same⟩ := ok
  let test := fun i j (t : Coord m q × Fin r × Bool) (x : Nat) ↦
    (if t.2.2 then (win i t.1 j t.2.1).1 else (win i t.1 j t.2.1).2) ≤ x
  refine ⟨mode,tick,test,fun _ _ _ _ _ le h ↦ h.trans le,?_⟩
  intro x hx y hy eq obs c active
  refine same x hx y hy eq c active ?_
  intro j t
  have lo := obs j (c,t,true)
  have hi := obs j (c,t,false)
  simp only [test,↓reduceIte,Bool.false_eq_true] at lo hi
  rw [Set.mem_Ico,Set.mem_Ico,lo,← not_le,← not_le,hi]

def windowsPrice (m q L d r : Nat) :=
  price L d ((m+1+(q+1))*(r*2))

theorem Windows.profiles (ok : Windows F k L d r b xs) (yes : Clear q k xs) :
    Profiles F k (windowsPrice m q L d r) xs := by
  have val : Fintype.card (Coord m q × Fin r × Bool) = (m+1+(q+1))*(r*2) := by
    simp only [Coord,User,Wide.Slot,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum,
      Fintype.card_bool]
  rw [windowsPrice,← val]
  exact VCD.profiles yes ok.clocks.history

end Op

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD
