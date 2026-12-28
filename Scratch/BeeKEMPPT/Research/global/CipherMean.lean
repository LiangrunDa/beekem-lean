import Scratch.BeeKEMPPT.Research.global.CipherSmall

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Cipher

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open scoped BigOperators NNReal ENNReal

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 720000

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
variable {D N L : ℕ → ℕ} {σ : Type} {s : σ ↪ Word} {A : Indexed.Family σ}

namespace Mean

def grow (q : ℕ → ℕ) (z : ℕ) := q z + 1

def inputs (p : Inputs S W m q r) : Inputs S W m (grow q) r :=
  ⟨⟨p.size.members,unary_add' p.size.queries (.const 1),p.size.privateBits,
    p.size.secret,p.size.pairs,p.size.coins⟩,p.program,p.good,p.coin⟩

def anchor (q : ℕ → ℕ) (A : Indexed.Family σ) : Indexed.Family σ := fun k i ↦
  ⟨(A k i).plan,fun x ↦ if i = q x.1 + 1 then true else (A k i).run x⟩

theorem time (hq : ComputableInPolyTime q encUnary encUnary) (ht : Indexed.Time s A) :
    Indexed.Time s (anchor q A) := by
  refine ⟨ht.plan,?_⟩
  let c := encProd Indexed.indices (encProd encUnary (encProd s
    (encProd encBits (encProd encBits (encProd encBits encBits)))))
  have x : ComputableInPolyTime (@id ((ℕ × ℕ) × (ℕ × σ × Word × Word × Word × Word))) c c := id'
  have n := unary_add' (hq.comp x.snd'.fst') (.const 1)
  exact (x.fst'.snd'.decide_eq' n).ite_decide (.const true) ht.run

variable (g : Run P bits σ)

def value : ℝ :=
  𝔼 f, ∑ j, ∑ v, (g.externalGap f f.1 j v - g.externalGap f f.2.2.1 j v)

def ext : Run P bits σ :=
  ⟨g.S,g.W,g.D,g.N,grow g.q,g.L,anchor g.q g.A,g.z,g.k⟩

def terminal : SlotAt (ext g) := ⟨g.q g.z + 1,Nat.lt_succ_self _⟩

def lift (i : SlotAt g) : SlotAt (ext g) := ⟨i.val,i.isLt.trans (Nat.lt_succ_self _)⟩

theorem terminal_one (f : g.Fixed) (y : Bool)
    (packet : Packet (P g.z) (g.D g.z) (g.N g.z)) :
    one (ext g) f (terminal g) y packet = 1 := by
  dsimp only [one,terminal,ext,anchor,Projection.score]
  rw [ite_eq_left rfl]
  rfl

theorem lift_one (f : g.Fixed) (i : SlotAt g) (y : Bool)
    (packet : Packet (P g.z) (g.D g.z) (g.N g.z)) :
    one (ext g) f (lift g i) y packet = one g f i y packet := by
  dsimp only [one,lift,ext,anchor,Projection.score]
  rw [ite_eq_right i.isLt.ne]

theorem item_mean (a : SlotAt g) (j : Layer g) (v : Column g) (b y : Bool) :
    item (ext g) (terminal g) (lift g a) j v (true,true,b,y) =
      𝔼 f, change g f j v a b y := by
  unfold item
  refine expect_congr rfl fun f _ ↦ ?_
  have hc : (𝔼 _ : g.Sample, change g f j v a b y) = change g f j v a b y :=
    Fintype.expect_const _
  refine Eq.trans ?_ hc
  refine expect_congr rfl fun d _ ↦ expect_congr rfl fun t _ ↦ expect_congr rfl fun u _ ↦
    expect_congr rfl fun k _ ↦ expect_congr rfl fun w _ ↦ ?_
  dsimp only [firstRead,lastRead]
  erw [terminal_one,lift_one,lift_one,one_mul]
  rfl

theorem value_eq :
    value g = ∑ j : Layer g, ∑ v : Column g, ∑ a : SlotAt g,
      diff2 (fun b y ↦ item (ext g) (terminal g) (lift g a) j v (true,true,b,y)) := by
  simp only [value,external_diff,expect_sum_comm]
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun v _ ↦ sum_congr rfl fun a _ ↦ ?_
  have he : (fun b y ↦ item (ext g) (terminal g) (lift g a) j v (true,true,b,y)) =
      (fun b y ↦ 𝔼 f, change g f j v a b y) := funext fun b ↦ funext fun y ↦ item_mean g a j v b y
  erw [he]
  simp only [diff2,expect_sub_distrib]

#print axioms value_eq
#print axioms time

end Mean
end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Cipher
