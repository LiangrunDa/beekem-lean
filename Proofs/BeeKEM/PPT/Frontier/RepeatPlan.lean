module

public import Proofs.BeeKEM.PPT.Frontier.RepeatPlanBase
public import Proofs.BeeKEM.PPT.Frontier.FairAuditBlock

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records.Digits

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Lottery.AddressSampler (rank)

open Layers

variable {P : Nat → Suite} {bits m q r N : Nat → Nat} {S : Setup P bits} {W : Wire P}

theorem block_value {z : Nat} (a : Fin (Phase.Private.count (tape m q r N) z))
    (j : Fin (N z)) :
    Inspect.fairBlock (bitsFor m q z) (N z) j.val (toss a) =
      List.ofFn ((rank (bitsFor m q z)).symm (pick m q r N z a j)) := by
  let b : Fin (N z * 1) := j.cast (Nat.mul_one (N z)).symm
  have index : (finProdFinEquiv.symm b : Fin (N z) × Fin 1).1 = j := Fin.ext (Nat.div_one _)
  have eq := Inspect.fairBlock_value (r := r) (s := bitsFor m q) (N := N) a b
  rw [Sampler.pick, index] at eq
  exact eq

def randomPlan (m q r N : Nat → Nat) (pos : ∀ z, 0 < N z) :
    Layers.Plans m q (Varying.height q) N (tape m q r N) :=
  fun z _ ↦ {
    groups a i := ⟨fun _ _ ↦ ⟨0,pos z⟩, fun j ↦
      sheet (Varying.height q z) i (pick m q r N z a j)⟩
    classify _ _ := ⟨fun _ _ ↦ ⟨⟨0,pos z⟩,1⟩,fun _ _ ↦ rfl⟩
    deep _ i _ := (Replay.Mixed.deep i _).ge
  }

def randomPrinted (p : Inputs S W m q r) (N : Nat → Nat) (pos : ∀ z, 0 < N z)
    (time : ComputableInPolyTime N encUnary encUnary) :
    Printed (randomPlan m q r N pos) where
  rows := time
  entry x :=
    let z := x.1.1.1.1
    let v := Inspect.fairBlock (bitsFor m q z) (N z) x.2 x.1.1.2
    render (m z) (q z) (Varying.height q z) x.1.2 v
  fast := by
    have c := ComputableInPolyTime.fst cardEncoding encUnary
    have j := ComputableInPolyTime.snd cardEncoding encUnary
    have z := c.fst'.fst'.fst'
    have u := p.size.members.comp z
    have v := p.size.queries.comp z
    have h := p.size.height.comp z
    have block := Inspect.fairBlock_time (width_time u v h) (time.comp z) j c.fst'.snd'
    exact render_time u v h c.snd' block
  correct t j := by
    dsimp only [card]
    rw [block_value t.a j, render_value]
    rfl
  pick _ := 0
  time := .const 0
  value _ _ _ := rfl

theorem random_matches (m q r N : Nat → Nat) (pos : ∀ z, 0 < N z) :
    Matches (randomPlan m q r N pos) (samples m q r N) := by
  intro z k _ _ a i x
  simp only [samples, available, randomPlan, probe_iff]

def randomCatalogue (p : Inputs S W m q r) (N : Nat → Nat) (pos : ∀ z, 0 < N z)
    (time : ComputableInPolyTime N encUnary encUnary) : Catalogue (samples m q r N) :=
  ⟨N, randomPlan m q r N pos, randomPrinted p N pos time, random_matches m q r N pos⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Records.Digits
