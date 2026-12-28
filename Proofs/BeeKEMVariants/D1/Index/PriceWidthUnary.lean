module

public import Proofs.BeeKEMVariants.D1.Index.PriceWidthPosted
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max

@[expose] public section

namespace BeeKEMVariants.Dynamic.PriceWidth

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Stage D1Wire
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open ScalarTransfer.KeyLaw UniformEntry

abbrev Unary (f : ℕ → ℕ) := ComputableInPolyTime f encUnary encUnary

def Power (f : ℕ → ℕ) := ∃ c d : ℕ, ∀ z, f z ≤ c * (z+1)^d

theorem power {f : ℕ → ℕ} (time : Unary f) : Power f := by
  obtain ⟨c,d,h⟩ := time.polyBounded_length.exists_le
  exact ⟨c,d,by simpa only [encUnary_apply,List.length_replicate] using h⟩

theorem width_time {f : ℕ → ℕ} (time : Unary f) : Unary (fun z ↦ Meta.width (f z)) := by
  have eq : (fun z ↦ Meta.width (f z)) = (fun z ↦ 2*Nat.clog 2 (f z+1)+1) :=
    funext fun z ↦ width_eq _
  rw [eq]
  exact unary_add' (unary_mul' (.const 2) ((unary_clog_const 2).comp
    (unary_add' time (.const 1)))) (.const 1)

theorem upper_time {M T p b : ℕ → ℕ} (hm : Unary M) (ht : Unary T) (hp : Unary p) (hb : Unary b) :
    Unary (fun z ↦ upper (M z) (T z) (p z) (b z)) := by
  have amount := unary_add'
    (unary_mul' (unary_mul' (.const 2) hm)
      (unary_add' (unary_mul' (.const 3) hp) (unary_mul' (.const 2) hb)))
    (unary_mul' (.const 1) (unary_add' (unary_mul' (.const 2) hp) hb))
  have names := unary_add' (.const 25) (unary_mul' (.const 5) hm)
  have elapsed := unary_add' ht (.const 2)
  have letters := unary_max' hm
    (unary_add' (.const 5) (unary_mul' (.const 6) (unary_add' ht (.const 1))))
  exact unary_max' (unary_max' amount (unary_max' names elapsed)) letters

theorem bound_time {M T p b : ℕ → ℕ} (hm : Unary M) (ht : Unary T) (hp : Unary p) (hb : Unary b) :
    Unary (fun z ↦ bound (M z) (T z) (p z) (b z)) :=
  width_time (upper_time hm ht hp hb)

variable {Q M T z : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r cap : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}

theorem public_cap (I : Frontier.Inputs S W m t r) :
    ∃ cap : ℕ → ℕ, Unary cap ∧ Power cap ∧
      ∀ z (v : Seed S z), (W.pk z (generate S z v).1).length ≤ cap z := by
  obtain ⟨c,time,ok⟩ := public_width I
  exact ⟨c,time,power time,ok⟩

end BeeKEMVariants.Dynamic.PriceWidth
