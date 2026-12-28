module

public import Proofs.BeeKEMVariants.D1.Simulation.InstantiationStat

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Requirements.Instantiation

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret PPT PPT.Frontier
open scoped NNReal Cslib.Probability.PMF

variable {p n t : ℕ → ℕ} [∀ z, NeZero (p z)]

abbrev Op := ℕ × Word → Word
abbrev Fast := Requirements.Source.Fast
abbrev FastOp (f : Op) := ComputableInPolyTime f (encProd encUnary encBits) encBits

structure Ranked (p n t : ℕ → ℕ) [∀ z, NeZero (p z)] where
  pub : ∀ z, ZMod (p z) → Word
  rank : ∀ z, ZMod (p z) ≃ Fin (p z)
  act : Derive
  number : ℕ × Word → ℕ
  order_time : ComputableInPolyTime p encUnary encNat
  width_time : Fast n
  seed_time : Fast t
  base_time : ComputableInPolyTime (fun z ↦ pub z 1) encUnary encBits
  act_time : ComputableInPolyTime act (encProd encUnary (encProd encBits encBits)) encBits
  number_time : ComputableInPolyTime number (encProd encUnary encBits) encNat
  fits : ∀ z, p z ≤ 2^(n z)
  entropy : ∀ z, 2^(t z) * 2^z ≤ p z
  power : ∀ z (a b : ZMod (p z)),
    act (z,pub z a,BitString.binaryWord (n z) b.val) = pub z (a*b)
  numbering : ∀ z a, number (z,pub z a) = (rank z a).val

structure Stretch (t n : ℕ → ℕ) where
  expand : Op
  time : FastOp expand
  size : ∀ z w, w.length = t z → (expand (z,w)).length = n z

def PRG (e : Stretch t n) : Prop :=
  ComputationallyIndistinguishable (fun z ↦ (toss (t z)).map (fun w ↦ e.expand (z,w)))
    (fun z ↦ toss (n z))

def coins (n : ℕ → ℕ) (z : ℕ) := n z + z

theorem binary_time {A : Type} {a : A ↪ Word} {w v : A → ℕ}
    (hw : ComputableInPolyTime w a encUnary) (hv : ComputableInPolyTime v a encNat) :
    ComputableInPolyTime (fun i ↦ BitString.binaryWord (w i) (v i)) a encBits := by
  have x := natBits.comp hv
  exact bitsAppend ((bitsReplicate false).comp (unary_sub' hw (length_bits_comp x)))
    (bitsReverse.comp x)

namespace Ranked

variable (d : Ranked p n t) (e : Stretch t n)

include d in
theorem coins_time : Fast (coins n) :=
  unary_add' d.width_time (by fun_prop)

def gen : Gen := fun x ↦
  let k := BitString.binaryWord (n x.1) (BitString.binaryValue x.2 % p x.1)
  (d.act (x.1,d.pub x.1 1,k),k)

def extract : Op := fun x ↦
  BitString.binaryWord (t x.1) (d.number x % 2^(t x.1))

def finish : Op := fun x ↦ e.expand (x.1,d.extract x)

def derive : Derive := fun x ↦ d.finish e (x.1,d.act x)

theorem gen_time :
    ComputableInPolyTime d.gen (encProd encUnary encBits) (encProd encBits encBits) := by
  have z := fst encUnary encBits
  have k := binary_time (d.width_time.comp z) (binary_mod'
    (bitsBinaryValue.comp (snd encUnary encBits)) (d.order_time.comp z))
  exact (d.act_time.comp (z.prod ((d.base_time.comp z).prod k))).prod k

theorem extract_time : FastOp d.extract := by
  have sz := d.seed_time.comp (fst encUnary encBits)
  exact binary_time sz (binary_mod' d.number_time (binary_two_pow.comp sz))

theorem finish_time : FastOp (d.finish e) :=
  e.time.comp ((fst encUnary encBits).prod d.extract_time)

theorem derive_time :
    ComputableInPolyTime (d.derive e) (encProd encUnary (encProd encBits encBits)) encBits :=
  (d.finish_time e).comp ((fst encUnary _).prod d.act_time)

theorem gen_eq (z : ℕ) (w : Word) :
    let a : ZMod (p z) := BitString.binaryValue w
    d.gen (z,w) = (d.pub z a, BitString.binaryWord (n z) a.val) := by
  dsimp only [gen]
  rw [← ZMod.val_natCast,d.power,one_mul]

theorem extract_eq (z : ℕ) (a : ZMod (p z)) :
    d.extract (z,d.pub z a) = word (t z) (d.rank z a).val := by
  simp only [extract,d.numbering,word,ZMod.val_natCast]

theorem value (z : ℕ) (x y : Word) :
    d.derive e (z,(d.gen (z,y)).1,(d.gen (z,x)).2) =
      d.finish e (z,d.pub z ((BitString.binaryValue y : ZMod (p z)) * BitString.binaryValue x)) := by
  simp only [derive,d.gen_eq,d.power]

def source : Requirements.Source (coins n) n where
  gen := d.gen
  derive := d.derive e
  length := d.coins_time
  width := d.width_time
  gen_time := d.gen_time
  derive_time := d.derive_time e
  private_length z x := by
    rw [generated,d.gen_eq]
    exact BitString.length_binaryWord ((ZMod.val_lt _).trans_le (d.fits z))
  shared_length z x y := by
    rw [shared,generated,generated,d.value]
    apply e.size
    exact BitString.length_binaryWord (Nat.mod_lt _ (by positivity))
  unique z x y h := by
    simp only [generated,d.gen_eq] at h ⊢
    have same := congrArg (fun u ↦ d.number (z,u)) h
    simp only [d.numbering] at same
    rw [(d.rank z).injective (Fin.ext same)]
  symmetry z x y := by
    simp only [shared,generated,d.value]
    rw [mul_comm]

end Ranked
end BeeKEMVariants.Dynamic.Requirements.Instantiation
end
