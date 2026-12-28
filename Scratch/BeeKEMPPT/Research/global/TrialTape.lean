import Scratch.BeeKEMPPT.Research.matrix.OriginalDraw
import Scratch.BeeKEMPPT.Research.global.IndexWindows

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTape

open IdealSecret Live PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Original (Extra RowBits DrawBits Trials)
open scoped BigOperators

abbrev extraWidth (n b c : ℕ) := n*b + n*c
abbrev rowWidth (n h b l c : ℕ) := (l+l) + h*extraWidth n b c
abbrev drawWidth (n q h b l c : ℕ) := n*l + (q+1)*rowWidth n h b l c
abbrev width (n q h b l c r : ℕ) := r + (drawWidth n q h b l c + (q+1)*b)

section Fixed

variable (m q h b l c : ℕ)

def extras : Bits (extraWidth (Wide.count m q h) b c) ≃ Extra m q h b c :=
  let n := Wide.count m q h
  (cut (n*b) (n*c)).trans ((vector n b).prodCongr (vector n c))

def oneRow : Bits (rowWidth (Wide.count m q h) h b l c) ≃ RowBits m q h b l c :=
  let w := extraWidth (Wide.count m q h) b c
  (cut (l+l) (h*w)).trans ((cut l l).prodCongr
    ((vector h w).trans (Equiv.arrowCongr (Equiv.refl _) (extras m q h b c))))

def draw : Bits (drawWidth (Wide.count m q h) q h b l c) ≃ DrawBits m q h b l c :=
  let n := Wide.count m q h
  let w := rowWidth n h b l c
  (cut (n*l) ((q+1)*w)).trans
    (((vector n l).trans (Equiv.arrowCongr (Wide.code m q h).symm (Equiv.refl _))).prodCongr
      ((vector (q+1) w).trans (Equiv.arrowCongr (Equiv.refl _) (oneRow m q h b l c))))

def trial : Bits (drawWidth (Wide.count m q h) q h b l c + (q+1)*b) ≃ Trials m q h b l c :=
  let w := drawWidth (Wide.count m q h) q h b l c
  (cut w ((q+1)*b)).trans ((draw m q h b l c).prodCongr
    ((vector (q+1) b).trans (Equiv.arrowCongr (Oracle.RandomBits.number (q+1)).symm (Equiv.refl _))))

def split (r : ℕ) : Bits (width (Wide.count m q h) q h b l c r) ≃ Bits r × Trials m q h b l c :=
  (cut r _).trans ((Equiv.refl _).prodCongr (trial m q h b l c))

end Fixed

variable {P : ℕ → Suite} {bits m q h r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

def length (S : Setup P bits) (m q h r : ℕ → ℕ) (z : ℕ) :=
  width (Wide.count (m z) (q z) (h z)) (q z) (h z) (bits z)
    (S.pairs z).length (S.coins z).length (r z)

def join (S : Setup P bits) (z : ℕ) {m q h r : ℕ} (a : Bits r) (w : Record.Original.Trial S z m q h) : Word :=
  List.ofFn ((split m q h (bits z) (S.pairs z).length (S.coins z).length r).symm (a,w))

theorem count_time (p : Inputs S W m q r) (hh : ComputableInPolyTime h encUnary encUnary) :
    ComputableInPolyTime (fun z => Wide.count (m z) (q z) (h z)) encUnary encUnary := by
  have layer := unary_mul' (unary_add' p.size.queries (.const 1)) hh
  exact unary_add' (unary_add' p.size.members (.const 1)) (unary_add' layer layer)

theorem length_time (p : Inputs S W m q r) (hh : ComputableInPolyTime h encUnary encUnary) :
    ComputableInPolyTime (length S m q h r) encUnary encUnary := by
  have n := count_time p hh
  have a := unary_add' p.size.queries (.const 1)
  have l := p.size.pairs
  have b := p.size.secret
  have extra := unary_add' (unary_mul' n b) (unary_mul' n p.size.coins)
  have one := unary_add' (unary_add' l l) (unary_mul' hh extra)
  have raw := unary_add' (unary_mul' n l) (unary_mul' a one)
  exact unary_add' p.size.privateBits (unary_add' raw (unary_mul' a b))

theorem split_law {α β : Type} [Fintype α] [Fintype β] {l : ℕ}
    (e : Bits l ≃ α × β) (g : Word → ℝ) :
    (𝔼 t : Bits l, g (List.ofFn t)) = 𝔼 a : α, 𝔼 w : β, g (List.ofFn (e.symm (a,w))) := by
  refine Eq.trans ?_ (uniform_product (fun x => g (List.ofFn (e.symm x))))
  exact Fintype.expect_equiv e _ _ fun t => by rw [Equiv.symm_apply_apply]

theorem mean (S : Setup P bits) (m q h r : ℕ → ℕ) (z : ℕ) (g : Word → ℝ) :
    (𝔼 t : Bits (length S m q h r z), g (List.ofFn t)) =
      𝔼 a : Bits (r z), 𝔼 w : Record.Original.Trial S z (m z) (q z) (h z), g (join S z a w) := by
  exact split_law (split (m z) (q z) (h z) (bits z) (S.pairs z).length (S.coins z).length (r z)) g

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTape
