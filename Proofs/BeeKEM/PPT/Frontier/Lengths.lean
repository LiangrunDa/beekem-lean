module

public import Proofs.BeeKEM.PPT.Frontier.Range
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Max
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryOrder

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Turing.MultiTapeTM
open Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Phase.Learning.Meter (Generator Primitive)
open Oracle.RandomBits
open ComputableInPolyTime

structure Sizes {P : Nat → Suite} {bits : Nat → Nat} (S : Setup P bits)
    (m q r : Nat → Nat) : Prop where
  members : ComputableInPolyTime m encUnary encUnary
  queries : ComputableInPolyTime q encUnary encUnary
  privateBits : ComputableInPolyTime r encUnary encUnary
  secret : ComputableInPolyTime bits encUnary encUnary
  pairs : ComputableInPolyTime (fun z ↦ (S.pairs z).length) encUnary encUnary
  coins : ComputableInPolyTime (fun z ↦ (S.coins z).length) encUnary encUnary

private def Sized {X : Nat → Type} (G : ∀ z, Generator (X z)) : Prop :=
  ComputableInPolyTime (fun z ↦ (G z).width) encUnary encNat

namespace Sized

variable {X Y I : Nat → Type} {G : ∀ z, Generator (X z)} {H : ∀ z, Generator (Y z)}
    {n : Nat → Nat}

private theorem both (g : Sized G) (h : Sized H) : Sized (fun z ↦ (G z).both (H z)) :=
  binary_mul' g h

private theorem first {A : ∀ z, Generator (X z × Y z)} (a : Sized A) :
    Sized (fun z ↦ (A z).first) := a

private theorem array (g : Sized G) (e : ∀ z, I z ≃ Fin (n z))
    (hn : ComputableInPolyTime n encUnary encUnary) :
    Sized (fun z ↦ (G z).array (e z)) :=
  binary_pow' g hn

private theorem vector (g : Sized G) (hn : ComputableInPolyTime n encUnary encUnary) :
    Sized (fun z ↦ (G z).vector (n z)) :=
  binary_pow' g hn

private theorem position (hn : ComputableInPolyTime n encUnary encUnary) :
    Sized (fun z ↦ Oracle.RandomBits.position (n z)) :=
  unary_to_binary.comp (unary_max' hn (.const 1))

private theorem address {Q h : Nat → Nat} (hq : ComputableInPolyTime Q encUnary encNat)
    (hh : ComputableInPolyTime h encUnary encUnary) :
    Sized (fun z ↦ Oracle.RandomBits.address (Q z) (h z)) := by
  have eq : (fun z ↦ (Oracle.RandomBits.address (Q z) (h z)).width) =
      (fun z ↦ max (Q z * (2 * h z)) 1) := by
    funext z
    unfold Oracle.RandomBits.address
    split
    · rename_i hz
      rcases hz with hz | hz <;> simp [hz]
    · rename_i hz
      exact (max_eq_left (Nat.mul_pos (by omega) (by omega))).symm
  unfold Sized
  rw [eq]
  exact binary_max' (binary_mul' hq (binary_mul' (.const 2) (unary_to_binary.comp hh))) (.const 1)

private theorem length (g : Sized G) :
    ComputableInPolyTime (fun a : Nat × Nat ↦ Nat.clog 2 (G a.1).width)
      (encProd encUnary encUnary) encUnary :=
  (binary_clog_two.comp g).comp (ComputableInPolyTime.fst encUnary encUnary)

end Sized

abbrev slots (bits q r : Nat → Nat) :=
  Phase.Private.slots r (Phase.width bits q (fun _ ↦ 1) (fun _ ↦ 1)) q

namespace Sizes

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits}
    {σ : Nat → Type}

theorem height (h : Sizes S m q r) :
    ComputableInPolyTime (Varying.height q) encUnary encUnary :=
  unary_add' ((unary_clog_const 2).comp (unary_add' h.queries (.const 2))) (.const 1)

theorem size (h : Sizes S m q r) :
    ComputableInPolyTime (sizes m q (Varying.height q)) encUnary encUnary := by
  have layer := unary_mul' (unary_add' h.queries (.const 1)) h.height
  exact unary_add' (unary_add' h.members (.const 1)) (unary_add' layer layer)

theorem slotCount (h : Sizes S m q r) :
    ComputableInPolyTime (slots bits q r) encUnary encNat := by
  have n := unary_add' h.queries (.const 1)
  have tapes := binary_two_pow.comp (unary_mul' h.secret n)
  have cols := binary_mul' (binary_mul' (.const 1) tapes) (.const 1)
  exact binary_mul' (binary_mul' (binary_two_pow.comp h.privateBits) cols) (unary_to_binary.comp n)

private theorem pairSource (h : Sizes S m q r) : Sized S.T.pairs :=
  binary_two_pow.comp h.pairs

private theorem keySource (h : Sizes S m q r) : Sized S.T.keys :=
  binary_two_pow.comp h.secret

private theorem coinSource (h : Sizes S m q r) : Sized S.T.coins :=
  binary_two_pow.comp h.coins

private theorem randomBits (h : Sizes S m q r) : Sized (fun z ↦ bitsOf (bits z)) :=
  binary_two_pow.comp h.secret

private theorem extra (h : Sizes S m q r) : Sized (S.T.extra m q (Varying.height q)) :=
  (h.keySource.vector h.size).both (h.coinSource.vector h.size)

private theorem protocol (h : Sizes S m q r) : Sized (S.T.protocol m q (Varying.height q)) := by
  have labels := h.pairSource.array (fun z ↦ Wide.code (m z) (q z) (Varying.height q z)) h.size
  have origin := h.pairSource.first.both h.pairSource
  have row := origin.both (h.extra.vector h.height)
  exact labels.both (row.vector (unary_add' h.queries (.const 1)))

private theorem reserve (h : Sizes S m q r) :
    Sized (Oracle.RandomBits.reserve S.T bits m q (Varying.height q)) := by
  have n := unary_add' h.queries (.const 1)
  have side := h.protocol.both (h.randomBits.array (fun z ↦ number (q z + 1)) n)
  exact (side.both h.randomBits).both ((h.randomBits.vector h.height).vector n)

private theorem pool (h : Sizes S m q r) :
    Sized (Oracle.RandomBits.pool S.T bits m q (Varying.height q)) := by
  have head := (h.pairSource.first.both h.pairSource).both h.randomBits
  exact (head.both h.reserve).both ((h.pairSource.both h.extra).vector h.height)

private theorem original (h : Sizes S m q r) :
    Sized (Oracle.RandomBits.original S.T bits m q (Varying.height q)) :=
  h.pool.both (h.randomBits.vector h.height)

private theorem tagged (h : Sizes S m q r) :
    Sized (Oracle.RandomBits.tagged S.T bits m q (Varying.height q)) :=
  h.pool.both (h.keySource.vector h.height)

private theorem publicSamples (h : Sizes S m q r) :
    Sized (Original.publicSamples S.T bits m q (Varying.height q) (slots bits q r)) := by
  have sample := h.pool.both (h.pairSource.first.vector h.size)
  have side := (sample.both (h.randomBits.vector h.height)).both h.extra
  exact ((Sized.address h.slotCount h.height).both side).both h.pairSource.first

variable {X : Nat → Type} {G : ∀ z, Generator (X z)} {n : Nat → Nat}

private theorem shared (h : Sizes S m q r) (g : Sized G)
    (hn : ComputableInPolyTime n encUnary encUnary) :
    Sized (keySamples S.T G (slots bits q r) (Varying.height q) n) := by
  have pairs := h.pairSource.both (h.pairSource.vector hn)
  have tape := g.both (pairs.both ((h.keySource.vector hn).both (h.coinSource.vector hn)))
  exact (Sized.address h.slotCount h.height).both ((Sized.position hn).both tape)

private theorem encrypted (h : Sizes S m q r) (g : Sized G) :
    Sized (cipherSamples S.T G (slots bits q r) (Varying.height q)
      (sizes m q (Varying.height q))) := by
  have pub := h.pairSource.first.both (h.pairSource.first.vector h.size)
  have tape := (g.both pub).both h.extra
  exact (Sized.address h.slotCount h.height).both ((Sized.position h.size).both tape)

theorem flex_key (h : Sizes S m q r) (T : Phase.Private.Tagged P bits m q σ r) :
    ComputableInPolyTime (coinCount (Tagged.shared S.T (flexDevice S T)))
      (encProd encUnary encUnary) encUnary :=
  (h.shared h.tagged (unary_add' h.size (.const 1))).length

theorem flex_cipher (h : Sizes S m q r) (T : Phase.Private.Tagged P bits m q σ r) :
    ComputableInPolyTime (coinCount (Tagged.encrypted S.T (flexDevice S T)))
      (encProd encUnary encUnary) encUnary :=
  (h.encrypted h.tagged).length

theorem raw_key (h : Sizes S m q r) (A : Phase.Private.Original P bits m σ r) :
    ComputableInPolyTime (coinCount (Original.shared S.T (rawDevice S q A)))
      (encProd encUnary encUnary) encUnary :=
  (h.shared h.original h.size).length

theorem raw_cipher (h : Sizes S m q r) (A : Phase.Private.Original P bits m σ r) :
    ComputableInPolyTime (coinCount (Original.encrypted S.T (rawDevice S q A)))
      (encProd encUnary encUnary) encUnary :=
  (h.encrypted h.original).length

theorem raw_root (h : Sizes S m q r) (A : Phase.Private.Original P bits m σ r) :
    ComputableInPolyTime (coinCount (Original.exposed S.T (rawDevice S q A)))
      (encProd encUnary encUnary) encUnary :=
  h.publicSamples.length

end Sizes

end Proofs.BeeKEM.Security.PPT.Frontier
