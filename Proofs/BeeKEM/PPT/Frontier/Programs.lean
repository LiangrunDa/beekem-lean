module

public import Proofs.BeeKEM.PPT.Frontier.Stage
public import Proofs.BeeKEM.PPT.ReadLaw
public import Proofs.BeeKEM.PPT.CipherLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM

open IdealSecret

theorem toss_eq (n : Nat) : toss n = BitString.uniformList n := by
  have h : (IdealSecret.uniform n).toPMF = Cslib.Probability.PMF.uniformOfFintype (Bits n) := by
    ext x
    rw [MeasureTheory.Measure.toPMF_apply, uniform_singleton,
      Cslib.Probability.PMF.uniformOfFintype_apply, card]
    simp [one_div]
  rw [toss, h, BitString.uniformList]

structure ReadTime (n : Nat → Nat) (f : PPT.Reader) : Prop where
  coins : ComputableInPolyTime n encUnary encUnary
  evaluate : ComputableInPolyTime f (encProd (encProd encUnary encBits) encBits) encBool

structure CipherTime (n : Nat → Nat) (f : Prepare) (g : Finish) : Prop where
  coins : ComputableInPolyTime n encUnary encUnary
  request : ComputableInPolyTime f (encProd encUnary encBits)
    (encProd (encProd encBits encBits) encBits)
  resume : ComputableInPolyTime g (encProd encUnary (encProd encBits encBits)) encBool

variable {n : Nat → Nat}

theorem read_time {f : PPT.Reader} (h : ReadTime n f) : IsPPTTest (readTest n f) := by
  have hn : ComputableInPolyTime (fun x ↦ n x.1) (encProd encUnary encBits) encUnary :=
    h.coins.comp (by fun_prop)
  refine ⟨fun z x ↦ (fun w ↦ f ((z,x),w)) <$> BitString.sampleList (n z),
    IsPPTOn.of_seeded hn h.evaluate, ?_⟩
  intro z x
  rw [ProbComp.eval_map, BitString.eval_sampleList, readTest, toss_eq]

def requestState (p : (Word × Word) × Word) : MessagePair Word × Word :=
  (⟨p.1.1,p.1.2⟩, p.2)

theorem prepare_time {α : Type} {input : α ↪ Word}
    {count : α → Nat} {f : α × Word → (Word × Word) × Word}
    (hn : ComputableInPolyTime count input encUnary)
    (hf : ComputableInPolyTime f (encProd input encBits)
      (encProd (encProd encBits encBits) encBits)) :
    IsPPTOn input (encProd (encMessagePair encBits) encBits)
      (fun x ↦ (fun t ↦ requestState (f (x,t))) <$> BitString.sampleList (count x)) :=
  IsPPTOn.of_seeded (f := requestState ∘ f) hn
    (ComputableInPolyTime.of_enc_eq hf (fun _ ↦ rfl))

noncomputable def stage (n : Nat → Nat) (f : Prepare) (g : Finish) (z : Nat) : Stage Word where
  choose _ := (fun t ↦ requestState (f (z,t))) <$> BitString.sampleList (n z)
  guess s c := pure (g (z,s,c))

theorem stage_time {f : Prepare} {g : Finish} (h : CipherTime n f g) :
    TwoStage.IsPPT encBits (encMessagePair encBits) encBits encBool encBits (stage n f g) :=
  ⟨(prepare_time h.coins h.request).preprocess (prepare := Prod.fst) (by fun_prop),
    h.resume.isPPTOn⟩

theorem stage_law (ok : Nat → Word → Bool) (send : Nat → Word → PMF Word)
    (n : Nat → Nat) (f : Prepare) (g : Finish) (b : Bool) (z : Nat) :
    play (ok z) (send z) (stage n f g z) b =
      lrGame ok send (pick n f) (answer g) b z := by
  cases b <;>
    simp only [play, stage, ProbComp.eval_map, BitString.eval_sampleList,
      ProbComp.eval_pure, lrGame, pick, toss_eq, PMF.bind_map, Function.comp_def,
      requestState, MessagePair.select, Bool.cond_true, Bool.cond_false,
      Bool.false_eq_true, ite_false, ite_true] <;> rfl

theorem hkr_or_root {X : Bool → Nat → PMF Word} {f : PPT.Reader}
    (secure : ComputationallyIndistinguishable (X true) (X false)) (h : ReadTime n f) :
    GameSmall (fun b z ↦ (X b z).bind (readTest n f z)) :=
  game_small (g := fun b z ↦ (X b z).bind (readTest n f z))
    (computationallyIndistinguishable_iff_tests.mp secure _ (read_time h))

theorem cpa_game {ok : Nat → Word → Bool} {send : Nat → Word → PMF Word}
    {f : Prepare} {g : Finish} (secure : CPA ok send) (h : CipherTime n f g) :
    GameSmall (lrGame ok send (pick n f) (answer g)) := by
  have small := secure Word encBits (stage n f g) (stage_time h)
  simp only [stage_law] at small
  exact game_small (g := lrGame ok send (pick n f) (answer g)) small

end Proofs.BeeKEM.Security.PPT.Frontier
