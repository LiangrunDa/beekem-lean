import Scratch.BeeKEMPPT.Research.global.CipherSingle

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Cipher

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open scoped BigOperators NNReal ENNReal

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 720000

abbrev Args := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Flags := Bool × Bool × Bool × Bool
abbrev argsCode := encProd encUnary (encProd encUnary (encProd encUnary (encProd encUnary encUnary)))

def readArgs (b n : ℕ) : Args :=
  (n%b,n/b%b,n/b/b%b,n/b/b/b%b,n/b/b/b/b)

def position (b k i a j v : ℕ) : ℕ := k + b*(i + b*(a + b*(j + b*v)))

theorem read_position {b k i a j : ℕ} (hk : k < b) (hi : i < b)
    (ha : a < b) (hj : j < b) (v : ℕ) :
    readArgs b (position b k i a j v) = (k,i,a,j,v) := by
  have hb := Nat.zero_lt_of_lt hk
  simp only [readArgs,position,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ hb,
    Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hj,
    Nat.div_eq_of_lt hk,Nat.div_eq_of_lt hi,Nat.div_eq_of_lt ha,Nat.div_eq_of_lt hj, zero_add]

theorem position_lt {b k i a j v : ℕ} (hk : k < b) (hi : i < b)
    (ha : a < b) (hj : j < b) (hv : v < b) :
    position b k i a j v < b*b*b*b*b := by
  have one {x y l : ℕ} (hx : x < b) (hy : y < l) : x+b*y < b*l := by
    have h := Nat.mul_le_mul_left b hy
    rw [Nat.mul_succ] at h
    omega
  simp only [mul_assoc]
  exact one hk (one hi (one ha (one hj hv)))

theorem readArgs_time {A : Type} {e : A ↪ Word} {b n : A → ℕ}
    (hb : ComputableInPolyTime b e encUnary) (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun a ↦ readArgs (b a) (n a)) e argsCode := by
  have i := unary_div' hn hb
  have a := unary_div' i hb
  have j := unary_div' a hb
  exact (unary_mod' hn hb).prod ((unary_mod' i hb).prod ((unary_mod' a hb).prod
    ((unary_mod' j hb).prod (unary_div' j hb))))

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Cipher
