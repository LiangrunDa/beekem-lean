import Scratch.BeeKEMPPT.HiddenLabel

noncomputable section
namespace JointRows.Bee.History

open Cslib Cslib.Probability Cslib.Crypto Turing.MultiTapeTM
open Proofs.BeeKEM (Suite)
open Proofs.BeeKEM.Security.PPT Proofs.BeeKEM.Security.PPT.Frontier
open Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Fields (pair left right left_pair right_pair)
open Trained (Train Valid loaded view)
open scoped NNReal

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {w : Wire P}
    (p : Inputs S w m q r)

abbrev Key := W × W
abbrev State := Key × W

def draw (z : ℕ) := ProbComp.eval (gen p z)
def visible (_ : ℕ) (a : Key) := a.1

def records (t : Train) := loaded (draw p) visible t
def field := view (X := fun _ ↦ Key) visible

variable (t : Train)

def along (d : Reader) (z : ℕ) (x : W) : ProbComp Bool := do
  let a := right (left x)
  let h ← t (z,a)
  d ((z,pair a h),pair (left (left x)) (right x))

theorem along_fast (ht : Valid t) (d : Reader) (hd : Fast d) : IsPPT encBool (along t d) := by
  unfold Valid at ht
  unfold Fast at hd
  realize_ppt [along]

private theorem asPair (x y : W) : frame (x,y) = pair x y := rfl

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

theorem along_rate (d : Reader) (b : Bool) (z : ℕ) :
    read (S := S) (w := w) b (along t d) z = rate (records p t) field (labels p) d b z := by
  unfold Bee.read
  rw [← sample_key frame p.good.keys p.good.share]
  simp only [sampleKey,toss_eq,distinguishingGame_eq_bind,PMF.monad_bind_eq_bind,
    PMF.bind_bind,PMF.bind_map,Function.comp_def,asPair,left_pair,right_pair,along,
    records,draw,loaded,visible,field,view,rate,gen,labels,trial,
    ProbComp.eval_bind,ProbComp.eval_pure,BitString.eval_sampleList,PMF.pure_bind]
  pmf_swap

theorem secure (ht : Valid t) (hk : HKR S w) : Secure (records p t) field (labels p) := by
  intro d hd
  have h : Negligible fun z ↦ Game.advantage
      (read (S := S) (w := w) true (along t d) z)
      (read (S := S) (w := w) false (along t d) z) :=
    hk _ (along_fast t ht d hd)
  simp_rw [along_rate p t] at h
  exact h

end JointRows.Bee.History
