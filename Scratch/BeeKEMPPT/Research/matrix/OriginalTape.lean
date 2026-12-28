import Scratch.BeeKEMPPT.Research.matrix.OriginalDraw

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide Finset
open scoped BigOperators

theorem redraw {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (g : X → Y) (p : X → Y → X) (read : ∀ x y, g (p x y) = y)
    (stay : ∀ x, p x (g x) = x) (overwrite : ∀ x y z, p (p x y) z = p x z)
    (f : X → ℝ) : (𝔼 x, f x) = 𝔼 x, 𝔼 y, f (p x y) := by
  let flip : X × Y → X × Y := fun x ↦ (p x.1 x.2, g x.1)
  have inv : Function.Involutive flip := by
    rintro ⟨x, y⟩
    simp only [flip, read, overwrite, stay]
  let e : Equiv.Perm (X × Y) := ⟨flip, flip, inv, inv⟩
  have h := Fintype.expect_equiv e (fun x ↦ f (p x.1 x.2)) (fun x ↦ f x.1) (fun _ ↦ rfl)
  rw [uniform_product, uniform_product (fun x : X × Y ↦ f x.1)] at h
  simpa only [Fintype.expect_const] using h.symm

set_option synthInstance.maxSize 1024
variable {m q h b l c : ℕ} (i : Wide.Slot q)

abbrev Earlier (m q h l : ℕ) := Bits l × Tail (Wide.count m q h) l
abbrev Later (m q h l c : ℕ) := Bits l × Tail h l × Coins h (Wide.count m q h) c

def getEarly (w : Trials m q h b l c) : Earlier m q h l :=
  ((w.1.2 i).1.1, w.1.1 ∘ (Wide.code m q h).symm)

def early (w : Trials m q h b l c) (a : Earlier m q h l) : Trials m q h b l c :=
  ((a.2 ∘ Wide.code m q h, fun j ↦
    let r := w.1.2 j
    (((if j = i then a.1 else r.1.1),r.1.2),r.2)), w.2)

theorem early_law (f : Trials m q h b l c → ℝ) :
    (𝔼 w, f w) = 𝔼 w, 𝔼 a, f (early i w a) := by
  refine redraw (getEarly i) (early i) ?_ ?_ ?_ f
  · intro w a
    simp [getEarly, early, Function.comp_def]
  · intro w
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · funext j
      simp [early, getEarly]
    · funext j
      by_cases e : j = i <;> simp [early, getEarly, e]
  · intro w a a'
    refine Prod.ext (Prod.ext rfl ?_) rfl
    funext j
    by_cases e : j = i <;> simp [early, e]

def getLate (w : Trials m q h b l c) : Later m q h l c :=
  ((w.1.2 i).1.2, fun j ↦ w.1.1 (Wide.focus i j), fun u ↦ ((w.1.2 i).2 u.1).2 u.2)

def atFocus (s : Address m q h → Bits l) (a : Tail h l) : Address m q h → Bits l
  | .inr (.inr (j,d)) => if j = i then a d else s (Wide.focus j d)
  | k => s k

def late (w : Trials m q h b l c) (u : Later m q h l c) : Trials m q h b l c :=
  ((atFocus i w.1.1 u.2.1, fun j ↦
    let r := w.1.2 j
    if j = i then ((r.1.1,u.1), fun d ↦ ((r.2 d).1, fun k ↦ u.2.2 (d,k)))
    else r), w.2)

theorem late_law (f : Trials m q h b l c → ℝ) :
    (𝔼 w, f w) = 𝔼 w, 𝔼 a, f (late i w a) := by
  refine redraw (getLate i) (late i) ?_ ?_ ?_ f
  · intro w a
    simp [getLate, late, Wide.focus, atFocus]
  · intro w
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · funext j
      rcases j with a | ⟨a,d⟩ | ⟨a,d⟩
      · rfl
      · rfl
      · by_cases e : a = i <;> simp [late, atFocus, getLate, e, Wide.focus]
    · funext j
      by_cases e : j = i <;> simp [late, getLate, e]
  · intro w a a'
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · funext j
      rcases j with x | ⟨x,d⟩ | ⟨x,d⟩
      · rfl
      · rfl
      · by_cases e : x = i <;> simp [late, atFocus, e, Wide.focus]
    · funext j
      by_cases e : j = i <;> simp [late, e]

theorem two_stage (f : Trials m q h b l c → ℝ) :
    (𝔼 w, f w) = 𝔼 w, 𝔼 a, 𝔼 u, f (late i (early i w a) u) := by
  exact (late_law i f).trans (early_law i _)

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
