module

public import Proofs.BeeKEMVariants.D1.Index.PriceWidthLog

@[expose] public section

namespace BeeKEMVariants.Dynamic.PriceWidth

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Stage D1Wire
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open ScalarTransfer.KeyLaw UniformEntry

variable {Q M T z : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r cap : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}

def publicField (m t cap bits : ℕ → ℕ) (z : ℕ) :=
  bound (m z+1) (t z) (cap z+1) (bits z)

def publicUpper (m t cap bits : ℕ → ℕ) (z : ℕ) :=
  upper (m z+1) (t z) (cap z+1) (bits z)

def PrimLog (cap bits : ℕ → ℕ) :=
  ∃ C : ℕ, ∀ z M T, bound M T (cap z+1) (bits z) ≤
    11 + 2 * max (Nat.clog 2 (M+1) + C*Nat.log 2 (z+2)) (Nat.clog 2 (T+1))

theorem independent (hc : Unary cap) (hb : Unary bits) : PrimLog cap bits := by
  obtain ⟨C,tiny⟩ := from_power (power (unary_add' (unary_add' hc (.const 1)) hb))
  refine ⟨C,fun z M T ↦ (log_bound M T (cap z+1) (bits z)).trans ?_⟩
  have bound : Nat.clog 2 (cap z+1+bits z+1) ≤ C*Nat.log 2 (z+2) := by
    have h := tiny z
    dsimp only at h
    rw [width_eq] at h
    omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 (max_le_max
    (Nat.add_le_add_left bound _) le_rfl)) _

theorem upper_unary (I : Frontier.Inputs S W m t r) (hc : Unary cap) :
    Unary (publicUpper m t cap bits) :=
  upper_time (unary_add' I.size.members (.const 1)) I.size.queries
    (unary_add' hc (.const 1)) I.size.secret

theorem field_unary (I : Frontier.Inputs S W m t r) (hc : Unary cap) :
    Unary (publicField m t cap bits) :=
  width_time (upper_unary I hc)

theorem field_bound (I : Frontier.Inputs S W m t r) (hc : Unary cap) :
    Logarithmic (publicField m t cap bits) :=
  from_power (power (upper_unary I hc))

theorem field_bigO (I : Frontier.Inputs S W m t r) (hc : Unary cap) :
    RealLog (publicField m t cap bits) :=
  real_log (field_bound I hc)

structure Budget (S : Setup P bits) (W : Wire P) (m t cap : ℕ → ℕ) : Prop where
  fits : ∀ z (v : Seed S z), (W.pk z (generate S z v).1).length ≤ cap z
  time : Unary cap
  capPower : Power cap
  paddedPower : Power (fun z ↦ cap z+1)
  secretPower : Power bits
  seedPower : Power (fun z ↦ (S.pairs z).length)
  coinPower : Power (fun z ↦ (S.coins z).length)
  independent : PrimLog cap bits
  publicTime : Unary (publicField m t cap bits)
  publicPower : Power (publicUpper m t cap bits)
  pointwise : Logarithmic (publicField m t cap bits)
  asymptotic : RealLog (publicField m t cap bits)

theorem of_cap (I : Frontier.Inputs S W m t r) (hc : Unary cap)
    (fits : ∀ z (v : Seed S z), (W.pk z (generate S z v).1).length ≤ cap z) :
    Budget S W m t cap :=
  ⟨fits,hc,power hc,power (unary_add' hc (.const 1)),power I.size.secret,power I.size.pairs,
    power I.size.coins,independent hc I.size.secret,field_unary I hc,power (upper_unary I hc),
    field_bound I hc,field_bigO I hc⟩

theorem uniform (I : Frontier.Inputs S W m t r) : ∃ cap, Budget S W m t cap := by
  obtain ⟨cap,time,fits⟩ := public_width I
  exact ⟨cap,of_cap I time fits⟩

end BeeKEMVariants.Dynamic.PriceWidth
