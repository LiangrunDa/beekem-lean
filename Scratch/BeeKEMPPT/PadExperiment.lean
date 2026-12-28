import Proofs.BeeKEM.PPT.Scalar.Observation

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators NNReal

abbrev Test := ℕ × Word × Word × Word × Word × Word × Word
abbrev code : Test ↪ Word :=
  encProd encUnary (encProd encBits (encProd encBits
    (encProd encBits (encProd encBits (encProd encBits encBits)))))
abbrev Time (T : Test → Bool) := ComputableInPolyTime T code encBool

abbrev Readout (P : Suite) := P.DK → P.PK → P.PK → P.CT → P.DK → ℝ

def value {P : Suite} {b c : ℕ} (e : P.DK ≃ Bits b) (coin : Bits c → P.Coins)
    (g : Readout P) (k j : P.DK) (p q : P.PK × P.SK) (t : Bits c) : ℝ :=
  let ct := P.enc k p.2 (coin t)
  let f := g j p.1 q.1 ct
  f (P.share q.1 p.2) - 𝔼 u, f (e.symm u)

variable {P : ℕ → Suite} {bits m q r D N copies : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Projection.Stages σ}

def observe (S : Setup P bits) (W : Wire P) (T : Test → Bool) (z : ℕ)
    (ω : Word) : Readout (P z) := fun j p q ct v ↦
  if T (z,ω,List.ofFn (S.enc z j),W.pk z p,W.pk z q,W.ct z ct,List.ofFn (S.enc z v))
  then 1 else 0

def atKeys (S : Setup P bits) (W : Wire P) (T : Test → Bool)
    (z : ℕ) (ω : Word) (k j : Bits (bits z)) : ℝ :=
  let pair := fun i ↦ ((S.pairs z).run i).value
  𝔼 x, 𝔼 y, 𝔼 t, value (S.key z) (fun l ↦ ((S.coins z).run l).value)
    (observe S W T z ω) ((S.key z).symm k) ((S.key z).symm j) (pair x) (pair y) t

def together (S : Setup P bits) (W : Wire P) (T : Test → Bool) (u : ℕ → ℕ) (z : ℕ) : ℝ :=
  𝔼 x : Bits (u z), 𝔼 k, atKeys S W T z (List.ofFn x) k k

def apart (S : Setup P bits) (W : Wire P) (T : Test → Bool) (u : ℕ → ℕ) (z : ℕ) : ℝ :=
  𝔼 x : Bits (u z), 𝔼 k, 𝔼 j, atKeys S W T z (List.ofFn x) k j

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Pad
end
