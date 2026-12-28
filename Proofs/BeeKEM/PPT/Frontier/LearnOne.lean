module

public import Proofs.BeeKEM.PPT.Frontier.LearnPack
public import Proofs.BeeKEM.PPT.Frontier.LearnDelta

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path
open Phase.Private Phase.Private.Window
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Lottery.AddressSampler (rank)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped)

namespace Training

variable {P : Nat → Suite} {bits m q r N d : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {A : Type} {enc : A ↪ Word} {z : Nat}

local notation "H" => Varying.height q
local notation "pos" => Varying.positive q

open scoped ENNReal
open Classical

variable {flex : Bool} {X : Players P bits m q r} {k : Nat}
    {a : Fin (Phase.Private.count r z)} {i : Wide.Slot (q z)} {bit : Bool} {j : Draws S m q z}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

private theorem miss_fun (S : Setup P bits) (flex : Bool) (X : Players P bits m q r) (z k : Nat)
    (a : Fin (Phase.Private.count r z)) (i : Wide.Slot (q z))
    (E : Transcript (User (m z)) → Prop) :
    Groups.publicMiss (pos z) (S.K z) (S.e z) (mode S flex m q z) k (X z k a) i
      (S.S z) E =
    fun b ↦ mean fun j ↦ let t := actual S flex X z k a i b j
      @_root_.ite ℝ (Screen.Accept k i.val t ∧ ¬ E t) (Classical.propDecidable _) 1 0 := by
  funext b
  rw [miss_mean]
  refine congrArg mean (funext fun _ ↦ ?_)
  dsimp only
  split <;> rfl

theorem one_bound {L : Nat} (n : Nat) (lim : Bounded X)
    (pack : ∀ b, PackedAt S flex X z k a i b L) :
    ENNReal.ofReal |(mean fun v : Fin ((2 ^ width S m q z)^n) ↦
      diff (Groups.publicMiss (pos z) (S.K z) (S.e z) (mode S flex m q z) k (X z k a)
        i (S.S z) (fun x ↦ Every (Q := q z) (pos z) k x ∧ found S flex X z k a i n v x))) -
      diff (Groups.publicMiss (pos z) (S.K z) (S.e z) (mode S flex m q z) k (X z k a)
        i (S.S z) (Every (Q := q z) (pos z) k))| ≤
      ENNReal.ofReal ((L : ℝ) / ((n : ℝ) + 1)) := by
  simp_rw [miss_fun]
  let t := actual S flex X z k a i
  let E := Every (M := m z) (Q := q z) (pos z) k
  let F := found S flex X z k a i n
  refine delta_single (Nat.pow_pos (by decide : 0 < 2)) (Good S flex X z k a i)
    (coveredBy S flex X z k a i)
    (fun b x ↦ Screen.Accept k i.val (t b x) ∧ ¬ E (t b x))
    (fun v b x ↦ Screen.Accept k i.val (t b x) ∧ ¬ (E (t b x) ∧ F v (t b x)))
    (fun _ _ ↦ covers_self lim) (fun b ↦ covers_bound lim (pack b)) ?_ ?_
  · exact fun _ _ _ h ↦ ⟨h.1, fun yes ↦ h.2 yes.1⟩
  intro v b x bad h
  have valid : E (t b x) := Classical.byContradiction fun no ↦ h ⟨bad.1,no⟩
  refine ⟨⟨bad.1,valid⟩,?_⟩
  rintro ⟨j,v',cover⟩
  exact bad.2 ⟨valid,j,b,v',cover⟩

end Training

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
