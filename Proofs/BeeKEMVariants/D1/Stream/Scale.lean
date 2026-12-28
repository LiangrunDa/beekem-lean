module

public import Proofs.BeeKEMVariants.D1.Stream.Handling
public import Proofs.BeeKEMVariants.D1.Index.PriceWidthPublic

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

namespace Charge
open D1Wire D1Wire.Meta ScalarTransfer.KeyLaw UniformEntry
variable {α β γ : Type} {q : Fin Q} {a : Variants.C1.Event (Fin M)}

def packetUnit (I pk b : ℕ) (group auth : Word) :=
  contextBits group auth + 30*I + (5*pk + 3*b)

def cpuUnit (I pk b seed : ℕ) (group auth : Word) (extra gen derive mask session : ℕ) :=
  4*(5*seed+b) + (5900+3*extra)*packetUnit I pk b group auth + 64 +
    (5*gen + 3*derive + 3*mask + session)

theorem packet_bound {R d c I i pk b : ℕ} {group auth : Word} (one : 1 ≤ R)
    (dirty : d ≤ R) (coeff : c ≤ 30*R)
    (narrow : Meta.width (maxMain M i (payload pk b d true)) ≤ I) :
    capacity M i pk b c d true group auth ≤ R*packetUnit I pk b group auth := by
  have price := Nat.mul_le_mul coeff narrow
  have h₁ : contextBits group auth ≤ R * contextBits group auth :=
    Nat.le_mul_of_pos_left _ one
  have h₂ : 2*pk+b ≤ R*(2*pk+b) := Nat.le_mul_of_pos_left _ one
  have h₃ := Nat.mul_le_mul_right (3*pk+2*b) dirty
  unfold Meta.capacity packetUnit
  simp only [payload,Bool.toNat_true,one_mul] at price ⊢
  calc
    _ ≤ R*contextBits group auth + 30*R*I + (R*(3*pk+2*b) + R*(2*pk+b)) :=
      Nat.add_le_add (Nat.add_le_add h₁ price) (Nat.add_le_add h₃ h₂)
    _ = _ := by ring
theorem random_bound {R d : ℕ} (one : 1 ≤ R) (dirty : d ≤ R) (seed b : ℕ) :
    demand d seed b true ≤ R*(5*seed + b) := by
  change (3*d+2*1)*seed + 1*b ≤ _
  rw [mul_one,one_mul,Nat.mul_add R,← Nat.mul_assoc R]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) (Nat.le_mul_of_pos_left _ one)

theorem primitive_bound {R d : ℕ} (one : 1 ≤ R) (dirty : d ≤ R) (g s m u : ℕ) :
    cost (calls d true) g s m u ≤ R*(5*g + 3*s + 3*m + u) := by
  change (3*d + 2*1)*g + (2*d + 1)*s + (2*d + 1)*m + 1*u ≤ _
  rw [mul_one,one_mul]
  calc
    _ ≤ R*5*g + R*3*s + R*3*m + R*u := by
      apply Nat.add_le_add _ (Nat.le_mul_of_pos_left _ one)
      gcongr <;> omega
    _ = _ := by ring

structure Within (v : Paged.Result Q) (mem : Paged.PublicRAM)
    (group auth : Word) (seed b pk I R : ℕ) : Prop where
  main : v.out.sent.bytes.length ≤ R*packetUnit I pk b group auth
  coins : v.out.sent.exec.stop ≤ R*(5*seed+b)
  reads : v.out.sent.exec.reads ≤ 3*R
  bins : v.state.used ≤ mem.used+9*R
  compute : ∀ extra gen derive mask session,
    v.paid extra + cost v.out.sent.exec.result.cost gen derive mask session ≤
      R*cpuUnit I pk b seed group auth extra gen derive mask session

theorem scale {R h d c I i pk b seed : ℕ} {group auth : Word}
    {v : Paged.Result Q} {mem : Paged.PublicRAM}
    (one : 1 ≤ R) (dirty : d ≤ R) (height : h ≤ R) (coeff : c ≤ 30*R)
    (narrow : Meta.width (maxMain M i (payload pk b d true)) ≤ I)
    (report : SendBound v mem d seed b (capacity M i pk b c d true group auth) h true) :
    Within v mem group auth seed b pk I R := by
  have packet := packet_bound (group:=group) (auth:=auth) one dirty coeff narrow
  have rand := random_bound one dirty seed b
  have access := report.access
  have space := report.space
  simp only [Bool.toNat_true] at access space
  refine ⟨report.bytes.trans packet,report.bits.trans rand,by omega,by omega,?_⟩
  intro extra g s m u
  refine (report.cpu extra g s m u).trans ?_
  unfold time cpuUnit
  calc
    _ ≤ 4*(R*(5*seed+b)) + (5900+3*extra)*(R*packetUnit I pk b group auth) + 64*R +
        R*(5*g + 3*s + 3*m + u) :=
      Nat.add_le_add (Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_left _ rand) (Nat.mul_le_mul_left _ packet))
        (Nat.mul_le_mul_left _ height)) (primitive_bound one dirty g s m u)
    _ = _ := by ring
end Charge

end BeeKEMVariants.Dynamic.Stream
end
