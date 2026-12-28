import Scratch.BeeKEMPPT.Research.global.ScalarMessage
import CslibFrontier.Probability.PMF.Uniform

noncomputable section

namespace Proofs.BeeKEM.Security.ScalarTransfer.Product

open IdealSecret PPT PPT.Frontier Cslib Cslib.Crypto Cslib.Probability
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Lottery.AddressSampler (finite finite_prod)
open Cslib.Probability.PMF (uniformOfFintype uniformOfFintype_map_equiv
  uniformOfFintype_prod_map_fst)

variable {P : Suite} {n b c : ℕ}

abbrev Bundle (n b c : ℕ) :=
  (Addresses n → Bits b) × (Addresses n → Bits c) × Tail n b

def record (H : Payload P n b) (m : Private P n) (v : Bits H.length) :=
  H.write (row (H.seed v) (m none))

def balance (H : Payload P n b) (m : Private P n) (c : ℕ) :
    Block n b × Bits (tapeWidth H c) ≃ Bundle n b c × Bits H.length where
  toFun y :=
    let t := coinTapes H c y.2
    ((getHead y.1.1, t.1, shift (record H m t.2) y.1.2), t.2)
  invFun x :=
    ((headEquiv n b x.1.1, shift (record H m x.2) x.1.2.2),
      (coinTapes H c).symm (x.1.2.1, x.2))
  left_inv y := by
    simp only [twice, Prod.mk.eta, Equiv.symm_apply_apply]
    rfl
  right_inv x := by
    simp only [Equiv.apply_symm_apply, twice]
    refine Prod.ext (Prod.ext ?_ rfl) rfl
    exact (headEquiv n b).left_inv _

def envelope (key : P.DK ≃ Bits b) (coins : Bits c → P.Coins)
    (m : Private P n) (v : Bundle n b c) : Cipher P n b :=
  ((fun i => P.enc (key.symm (v.1 i)) (m i) (coins (v.2.1 i))), v.2.2)

theorem balance_enc (H : Payload P n b) (m : Private P n) (key : P.DK ≃ Bits b)
    (coins : Bits c → P.Coins) (x : Block n b × Bits (tapeWidth H c)) :
    (suite key coins H).enc x.1 m x.2 =
      envelope key coins m (balance H m c x).1 := by
  exact Prod.ext rfl (funext fun _ => add_comm _ _)

section Family

variable {R : ℕ → Suite} {bits copies : ℕ → ℕ}
    (S : Setup R bits) (H : ∀ z, Payload (R z) (copies z) (bits z)) (W : Wire R)

abbrev RowTape (z : ℕ) := Bundle (copies z) (bits z) (S.coins z).length

def encWord (z : ℕ) (m : Private (R z) (copies z)) (v : RowTape (copies := copies) S z) : Word :=
  (wire S H W).ct z (envelope (S.key z) (fun u => ((S.coins z).run u).value) m v)

variable [∀ z, MeasurableSpace (R z).PK] [∀ z, MeasurableSpace (R z).SK]

theorem tape_pmf (z : ℕ) :
    let d := (setup S H).S z
    letI := d.keys_prob
    letI := d.coins_prob
    (d.keys.prod d.coins).toPMF =
      uniformOfFintype (Block (copies z) (bits z) × Bits (tapeWidth (H z) (S.coins z).length)) := by
  dsimp only
  ext x
  rw [MeasureTheory.Measure.toPMF_apply, keys_law]
  have raw : ((setup S H).S z).coins = uniform (tapeWidth (H z) (S.coins z).length) :=
    MeasureTheory.Measure.map_id
  rw [raw]
  unfold uniform
  rw [show MeasureTheory.Measure.uniformOfFinset Finset.univ =
    finite (Bits (tapeWidth (H z) (S.coins z).length)) from rfl, finite_prod]
  simp [finite, Cslib.Probability.PMF.uniformOfFintype_apply]

theorem encrypt_law (z : ℕ) (w : Word) :
    PPT.encrypt (setup S H) (wire S H W).ciphertext z w =
      (uniformOfFintype (RowTape (copies := copies) S z)).map
        (encWord S H W z (unpack (setup S H) z w)) := by
  let m := unpack (setup S H) z w
  let eq := balance (H z) m (S.coins z).length
  simp only [PPT.encrypt]
  have hp := tape_pmf S H z
  dsimp only at hp
  rw [hp]
  conv_rhs =>
    rw [← uniformOfFintype_prod_map_fst (β := Bits (H z).length),
      ← uniformOfFintype_map_equiv eq, PMF.map_comp, PMF.map_comp]
  congr 1
  funext x
  exact congrArg ((wire S H W).ct z)
    (balance_enc (H z) m (S.key z) (fun u => ((S.coins z).run u).value) x)

end Family

end Proofs.BeeKEM.Security.ScalarTransfer.Product
