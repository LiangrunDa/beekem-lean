import Scratch.BeeKEMPPT.CrossView

noncomputable section
namespace JointRows.Bee.CrossView

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Fields (pair left right left_pair right_pair)
open scoped NNReal

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r)

variable (d : Reader) (b : Bool)

def flipped (z : ℕ) : ProbComp Bool := do
  let a ← gen p z
  let f ← gen p z
  let m ← gen p z
  let pad ← gen p z
  let c ← drawCipher S p.program z pad.2
  let y ← gen p z
  let u ← BitString.sampleList (bits z)
  let k := if b then p.program.share (z,m.1,y.2) else u
  d ((z,pair m.1 (pair (pair a.1 f.1) (pair (back p z a f m.1) c))),
     pair (pair y.1 k) (back p z a f y.1))

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

def switch (t : Bool) (z : ℕ) :=
  play (valid S z) (encrypt S w.ciphertext z) (stage4 p d b z) t

omit [∀ z, Countable (P z).PK] [∀ z, MeasurableSingletonClass (P z).PK]
  [∀ z, MeasurableSingletonClass (P z).SK] in
theorem switch_eq (t : Bool) (z : ℕ) :
    switch p d b t z = (ProbComp.eval ((stage4 p d b z).choose [])).bind fun x ↦
      (ProbComp.eval (drawCipher S p.program z (x.1.select t))).bind fun c ↦
        ProbComp.eval ((stage4 p d b z).guess x.2 c) := by
  unfold switch play
  refine PMF.bind_congr_on_support _ _ _ fun x hx ↦ ?_
  have ok := proper p d b z x hx
  have hm : valid S z (x.1.select t) = true := by
    cases t
    · exact (Bool.and_eq_true_iff.mp ok).1
    · exact (Bool.and_eq_true_iff.mp ok).2
  rw [ite_eq_left ok, draw_cipher_law, sample_cipher p.good.encrypt z _ hm]

private theorem asPair (x y : W) : frame (x,y) = pair x y := rfl

omit [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).Coins] in
theorem first_real (z : ℕ) :
    read (S := S) (w := w) true (first4 p d b) z = rate (rows4 p) (visible p) (reveal p) d b z := by
  unfold Bee.read
  rw [← sample_key frame p.good.keys p.good.share]
  simp only [sampleKey, toss_eq, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind,
    PMF.bind_bind, PMF.bind_map, Function.comp_def, ite_true, asPair, left_pair,
    right_pair, first4, rows4, rate, visible, gen, ProbComp.eval_bind, ProbComp.eval_pure,
    BitString.eval_sampleList, PMF.pure_bind, PMF.bind_const]

theorem first_fair (z : ℕ) :
    read (S := S) (w := w) false (first4 p d b) z = switch p d b true z := by
  unfold Bee.read
  rw [← sample_key frame p.good.keys p.good.share, switch_eq]
  simp only [sampleKey, toss_eq, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind,
    PMF.bind_bind, PMF.bind_map, Function.comp_def, Bool.false_eq_true, ite_false,
    asPair, left_pair, right_pair, first4, stage4, gen, drawCipher,
    MessagePair.select_true, ProbComp.eval_bind, ProbComp.eval_pure, BitString.eval_sampleList,
    PMF.pure_bind, PMF.bind_const]
  pmf_swap

omit [∀ z, Countable (P z).PK] [∀ z, MeasurableSingletonClass (P z).PK]
  [∀ z, MeasurableSingletonClass (P z).SK] in
theorem flip_eq (z : ℕ) :
    switch p d b false z = ProbComp.eval (flipped p d b z) := by
  rw [switch_eq]
  simp only [stage4,trial,reveal,flipped,ProbComp.eval_bind,ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, left_pair,right_pair,MessagePair.select_false]
  refine PMF.bind_congr_on_support _ _ _ fun a ha ↦ ?_
  refine PMF.bind_congr_on_support _ _ _ fun f hf ↦ ?_
  refine PMF.bind_congr_on_support _ _ _ fun m hm ↦ ?_
  rw [opposite p z ha hf hm]
  refine PMF.bind_congr_on_support _ _ _ fun _ _ ↦ ?_
  refine PMF.bind_congr_on_support _ _ _ fun _ _ ↦ ?_
  refine PMF.bind_congr_on_support _ _ _ fun y hy ↦ ?_
  rw [opposite p z ha hf hy]

theorem last_eq (z : ℕ) :
    read (S := S) (w := w) b (last4 p d) z = switch p d b false z := by
  unfold Bee.read
  rw [← sample_key frame p.good.keys p.good.share, flip_eq]
  simp only [sampleKey, toss_eq, distinguishingGame_eq_bind, PMF.monad_bind_eq_bind,
    PMF.bind_bind, PMF.bind_map, Function.comp_def, asPair, left_pair, right_pair,
    last4, flipped, gen, drawCipher, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList, PMF.pure_bind]
  pmf_hoist (occ := 10) (BitString.uniformList (S.pairs z).length)
  congr 1 with y : 1
  pmf_hoist (occ := 7) (BitString.uniformList (S.pairs z).length)
  congr 1 with m : 1
  pmf_swap

theorem secure (hk : HKR S w) (se : SingleCPA S w) : Secure (rows4 p) (visible p) (reveal p) := by
  intro t ht
  have side (b : Bool) : Negligible fun z ↦ Game.advantage
      (rate (rows4 p) (visible p) (reveal p) t b z) (switch p t b false z) := by
    have one : Negligible fun z ↦ Game.advantage
        (read (S := S) (w := w) true (first4 p t b) z)
        (read (S := S) (w := w) false (first4 p t b) z) :=
      hk _ (first_fast p t b ht)
    have two : Negligible fun z ↦ Game.advantage (switch p t b true z) (switch p t b false z) :=
      se W encBits _ (stage_fast p t b ht)
    simp_rw [first_real, first_fair] at one
    exact negligible_of_le (one.add two) fun _ ↦ Game.advantage_triangle _ _ _
  have middle : Negligible fun z ↦ Game.advantage
      (read (S := S) (w := w) true (last4 p t) z) (read (S := S) (w := w) false (last4 p t) z) :=
    hk _ (last_fast p t ht)
  simp_rw [last_eq] at middle
  refine negligible_of_le ((side true).add (middle.add (side false))) fun z ↦ ?_
  unfold gap
  apply le_trans (Game.advantage_triangle _ (switch p t true false z) _)
  apply add_le_add le_rfl
  apply le_trans (Game.advantage_triangle _ (switch p t false false z) _)
  exact add_le_add le_rfl (Game.advantage_comm _ _).le

end JointRows.Bee.CrossView
