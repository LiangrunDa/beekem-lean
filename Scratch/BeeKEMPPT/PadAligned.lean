import Scratch.BeeKEMPPT.PadLift

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators NNReal

open Finset
section
variable {P : Suite} {b n c l : ℕ}

theorem aligned (K : Keys P) (e : P.DK ≃ Bits b) (coin : Bits c → P.Coins)
    (H : Payload P n b) (g : Record.Decode P n b) (a f : Public P n)
    (k j : Block n b) (same : k.2 = j.2)
    (p q : (Product.suite e coin H).PK × (Product.suite e coin H).SK)
    (t : Bits (tapeWidth H c)) :
    value (P := Product.suite e coin H) (blocks n b).symm id
      (read e coin H g) k j p q t =
    Record.trial (P := Product.suite e coin H) (blocks n b).symm id
      (Record.packRead e coin H g) (a,K.sk ∘ a) (f,K.sk ∘ f) p q t := by
  dsimp only [value,read,Record.trial,Record.packRead,scalar,Product.suite,enclose,id]
  rw [symmetric K e a f, same]
  simp only [twice]

theorem packed (K : Keys P) (e : P.DK ≃ Bits b) (pair : Bits l → P.PK × P.SK)
    (coin : Bits c → P.Coins) (H : Payload P n b)
    (g : Record.Decode P n b) (hp : ∀ i, K.sk (pair i).1 = (pair i).2)
    (k j : Block n b) (same : k.2 = j.2) :
    (𝔼 x, 𝔼 y, 𝔼 t, value (P := Product.suite e coin H) (blocks n b).symm id
      (read e coin H g) k j (Record.packPairs pair n x) (Record.packPairs pair n y) t) =
    Record.oneMean (P := Product.suite e coin H) (blocks n b).symm
      (Record.packPairs pair n) id (Record.packRead e coin H g) := by
  unfold Record.oneMean
  symm
  refine Eq.trans (b := 𝔼 _ : Bits (headWidth n l), 𝔼 _ : Bits (headWidth n l),
      𝔼 x, 𝔼 y, 𝔼 t, value (P := Product.suite e coin H) (blocks n b).symm id
      (read e coin H g) k j (Record.packPairs pair n x) (Record.packPairs pair n y) t)
    ?_ (by simp only [Fintype.expect_const])
  refine expect_congr rfl fun i _ ↦ expect_congr rfl fun i' _ ↦ ?_
  refine expect_congr rfl fun x _ ↦ expect_congr rfl fun y _ ↦ expect_congr rfl fun t _ ↦ ?_
  let pk := fun v ↦ (Record.packPairs pair n v).1
  have pe (v) : Record.packPairs pair n v = (pk v,K.sk ∘ pk v) :=
    Prod.ext rfl (Record.pack_sk K pair hp v)
  rw [pe i,pe i']
  exact (aligned K e coin H g _ _ k j same _ _ t).symm

end

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad
end
