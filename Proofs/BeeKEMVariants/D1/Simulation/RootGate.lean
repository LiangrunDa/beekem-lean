module

public import Proofs.BeeKEMVariants.D1.Controller.Gate

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Controller.RootGate

open Replay BeeKEM.Retry Finset
open scoped BigOperators

variable {B : ℕ} {P S W A α : Type}
    (π : Primitive P S W) (L : Program B P S W A) (G : Goal B A)
    (g : α → Material P S W) (s : Rule)

def atRule (w : Coins B α) : Lane B P S W :=
  fun i ↦ (g (w i), if i = G.slot then s else 0)

theorem atRule_zero (w : Coins B α) : atRule G g 0 w = plain (g ∘ w) := by
  funext i
  simp [atRule, plain]

theorem atRule_splice (w y : Coins B α) :
    atRule G g s (splice G.slot w y) =
      start (plain (g ∘ w)) G.slot s (g ∘ y) := by
  funext i
  by_cases hi : i < G.slot
  · simp [atRule, splice, start, plain, hi, hi.ne]
  simp [atRule, splice, start, hi]

theorem choose_kept (d : Lane B P S W) (y : Coins B (Material P S W)) :
    choose π L G (start d G.slot s y) = choose π L G d := by
  have same : Agree (tree π L) (start d G.slot s y) d G.slot :=
    tree_agree π L (fun _ hn ↦ prior π L fun _ hj ↦
      keep G.slot d s y (hj.trans_le hn)) (le_refl G.slot.val)
  have before := kept π L (d := d) G.slot s y
  have sameClean := clean_transfer (G := G) same before
  simp only [choose, before, sameClean]

def joint (d : Lane B P S W) : Prop :=
  G.live (prefixAt π L d G.slot.val).value ∧ win π L G d

instance (d : Lane B P S W) : Decidable (joint π L G d) := by
  unfold joint
  infer_instance

theorem joint_iff (d : Lane B P S W) :
    joint π L G d ↔ choose π L G d = some G.slot ∧ win π L G d := by
  constructor
  · rintro ⟨live, hit⟩
    exact ⟨chosen.mpr ⟨rfl, live, hit.2.smaller G.slot.isLt.le⟩, hit⟩
  rintro ⟨h, hit⟩
  exact ⟨(chosen.mp h).2.1, hit⟩

def indicator (d : Lane B P S W) : ℝ := if joint π L G d then 1 else 0

theorem indicator_eq (d : Lane B P S W) :
    indicator π L G d =
    if choose π L G d = some G.slot then score π L G G.slot d else 0 := by
  by_cases h : choose π L G d = some G.slot <;> simp [indicator, joint_iff, h, score]

variable [Fintype α] {R : ℕ}

theorem restart_first (hR : 0 < R) (d : Lane B P S W)
    (h : choose π L G d = some G.slot) :
    restart g (choose π L G) (score π L G) R s G.slot d =
      𝔼 y : Coins B α, score π L G G.slot (start d G.slot s (g ∘ y)) := by
  cases R with
  | zero => contradiction
  | succ k =>
    rw [restart, first, step]
    simp only [attempt, trial, choose_kept, h, ↓reduceIte, Option.elim_some]

variable [Nonempty α]

theorem paid_joint (hR : 0 < R) :
    paid (read g (choose π L G)) (pay g (score π L G)) R s =
      𝔼 w : Coins B α, indicator π L G (atRule G g s w) := by
  rw [sample_paid, lift_run, amount,
    ← resample G.slot (fun w ↦ indicator π L G (atRule G g s w))]
  refine expect_congr rfl fun w _ ↦ ?_
  simp only [Replay.read, pay, Function.comp_apply, encode_plain, atRule_splice,
    indicator_eq, choose_kept]
  cases h : choose π L G (plain (g ∘ w)) with
  | none => simp
  | some b =>
    obtain rfl : b = G.slot := (chosen.mp h).1
    simpa only [Option.elim_some, ↓reduceIte] using
      restart_first π L G g s hR (plain (g ∘ w)) h

theorem paid_zero (hR : 0 < R) :
    paid (read g (choose π L G)) (pay g (score π L G)) R 0 =
      amount (read g (choose π L G)) (pay g (score π L G)) := by
  rw [paid_joint π L G g 0 hR, amount]
  refine expect_congr rfl fun w _ ↦ ?_
  simp only [Replay.read, pay, Function.comp_apply, encode_plain, atRule_zero, indicator_eq]
  cases h : choose π L G (plain (g ∘ w)) with
  | none => simp
  | some b =>
    obtain rfl : b = G.slot := (chosen.mp h).1
    simp

theorem gap_joint (hR : 0 < R) :
    gap (read g (choose π L G)) (pay g (score π L G)) R =
      (𝔼 w : Coins B α, indicator π L G (plain (g ∘ w))) -
      (𝔼 w : Coins B α, indicator π L G (atRule G g 2 w)) := by
  rw [gap, ← paid_zero π L G g hR, paid_joint π L G g 0 hR, paid_joint π L G g 2 hR]
  simp only [atRule_zero]

variable {A' α' U V : Type} [Fintype α'] [Nonempty α']
    (L' : Program B P S W A') (G' : Goal B A') (g' : α' → Material P S W)

theorem paid_reindex (hR : 0 < R) (e : Coins B α ≃ Coins B α')
    (same : ∀ w, joint π L G (atRule G g s w) ↔
                 joint π L' G' (atRule G' g' s (e w))) :
    paid (read g (choose π L G)) (pay g (score π L G)) R s =
      paid (read g' (choose π L' G')) (pay g' (score π L' G')) R s := by
  rw [paid_joint π L G g s hR, paid_joint π L' G' g' s hR]
  exact Fintype.expect_equiv e _ _ (fun w ↦ by simp only [indicator, same w])

variable [Fintype U] [Fintype V]

theorem paid_outer (hR : 0 < R)
    (M : U → Program B P S W A) (N : V → Program B P S W A')
    (e : U × Coins B α ≃ V × Coins B α')
    (same : ∀ z, joint π (M z.1) G (atRule G g s z.2) ↔
                 joint π (N (e z).1) G' (atRule G' g' s (e z).2)) :
    (𝔼 u, paid (read g (choose π (M u) G)) (pay g (score π (M u) G)) R s) =
    (𝔼 v, paid (read g' (choose π (N v) G')) (pay g' (score π (N v) G')) R s) := by
  simp_rw [paid_joint π _ _ _ s hR]
  rw [← expect_product', ← expect_product', univ_product_univ, univ_product_univ]
  exact Fintype.expect_equiv e _ _ (fun z ↦ by simp only [indicator, same z])

section Words
variable {Q : ℕ} {D : Type}

def switch (j : Fin Q) (b : Fin B) (z : Coins Q W × Coins B (D × W)) :
    Coins Q W × Coins B (D × W) :=
  (Function.update z.1 j (z.2 b).2, Function.update z.2 b ((z.2 b).1,z.1 j))

theorem switch_twice (j : Fin Q) (b : Fin B) :
    Function.Involutive (switch (D := D) (W := W) j b) := by
  intro z
  apply Prod.ext
  · funext i
    by_cases h : i = j <;> simp [switch, h]
  funext a
  by_cases h : a = b <;> simp [switch, h]

def swapJI (j : Fin Q) (b : Fin B) :
    Equiv.Perm (Coins Q W × Coins B (D × W)) :=
  (switch_twice j b).toPerm _

theorem swapJI_apply (j : Fin Q) (b : Fin B) (I : Coins Q W) (w : Coins B (D × W)) :
    swapJI j b (I,w) =
      (Function.update I j (w b).2, Function.update w b ((w b).1,I j)) := rfl

def withWord (base : D → Material P S W) (z : D × W) : Material P S W :=
  { base z.1 with word := z.2 }

theorem emit_switch (base : D → Material P S W) (w : Coins B (D × W)) (u : W)
    (k : Role) (edge : Bool → Child B) (a : Fin B) :
    emit π k edge a (atRule G (withWord base) 2 w) =
      emit π k edge a (atRule G (withWord base) 2
        (Function.update w G.slot ((w G.slot).1,u))) := by
  have pub (i : Fin B) :
      ((atRule G (withWord base) 2 w i).1.pair).1 =
      ((atRule G (withWord base) 2 (Function.update w G.slot ((w G.slot).1,u)) i).1.pair).1 := by
    by_cases h : i = G.slot <;> simp [atRule, withWord, h]
  unfold emit
  apply packet_eq π (pub a)
  intro r b _
  rw [pub b]
  by_cases h : a = G.slot
  · subst a
    cases r <;> simp [cipher, atRule, withWord, low]
  simp [atRule, h]

variable [Fintype D] [Nonempty D] [Fintype W] [Nonempty W]

theorem paid_swapJI (hR : 0 < R) (j : Fin Q)
    (generate : D × W → Material P S W)
    (M : Coins Q W → Program B P S W A) (N : Coins Q W → Program B P S W A')
    (same : ∀ I w, joint π (M I) G (atRule G generate 2 w) ↔
      joint π (N (Function.update I j (w G.slot).2)) G'
        (atRule G' generate 2 (Function.update w G.slot ((w G.slot).1,I j)))) :
    (𝔼 I, paid (read generate (choose π (M I) G)) (pay generate (score π (M I) G)) R 2) =
    (𝔼 I, paid (read generate (choose π (N I) G')) (pay generate (score π (N I) G')) R 2) := by
  apply paid_outer π G generate 2 G' generate hR M N (swapJI j G.slot)
  rintro ⟨I,w⟩
  exact same I w

end Words

end BeeKEMVariants.Dynamic.Controller.RootGate
end
