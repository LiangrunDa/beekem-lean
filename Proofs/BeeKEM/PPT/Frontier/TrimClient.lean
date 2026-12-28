module

public import Proofs.BeeKEM.PPT.Frontier.TrimClientTrace

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Levels Levels.Family
open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P}
    {B : Nat → Phase.Private.Original P bits m σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r}
    {u : Nat → Disclosure.Policy m}

theorem TrimClient.ignore_time {f : TrimClient.Index → Nat}
    (fast : ComputableInPolyTime f TrimClient.indexEncoding encUnary) :
    TrimClient.Fast (fun t ↦ f t.1) :=
  fast.comp (ComputableInPolyTime.fst TrimClient.indexEncoding encBits)

theorem RawControl.trimView (client : RawControl (channel S W m) q B) (p : Inputs S W m q r)
    (hf : ∃ f : ((Nat × Nat) × (Nat × Nat)) → Nat,
      ComputableInPolyTime f (encProd (encProd encUnary encUnary) (encProd encUnary encUnary))
        encUnary ∧ ∀ z a d (x : User (m z)),
          f ((z,a),(d,x.val)) = ((u (clipped q z a)).plan z d x).value) :
    RawControl (channel S W m) q (fun a ↦ Disclosure.original (u a) (PPT.window q a).win
      (Disclosure.PublicKeys.original S.fill (PPT.window q a) (B a))) := by
  obtain ⟨f,fast,correct⟩ := hf
  obtain ⟨a,b,time,poly,ok⟩ := client
  obtain ⟨room,fit⟩ := ClientView.fit p treeBuilder
  refine ⟨TrimClient.program S m q (fun t ↦ f t.1) a, TrimClient.space room b,
    TrimClient.program_time p (TrimClient.ignore_time fast) time,
    TrimClient.space_poly fit.poly poly, ?_⟩
  intro z k t
  obtain ⟨e,acts⟩ := ok z k t
  have matchAt : TrimClient.Matches (fun w ↦ f w.1) z k (toss t)
      ((u (clipped q z k)).plan z) := correct z k
  exact ⟨TrimClient.memory S W m q z k (toss t) e, TrimClient.acts fit matchAt (tags := []) acts⟩

theorem FlexControl.trimView (client : FlexControl (channel S W m) W U) (p : Inputs S W m q r)
    (hf : ∃ f : ((Nat × Nat) × (Nat × Nat)) → Nat,
      ComputableInPolyTime f (encProd (encProd encUnary encUnary) (encProd encUnary encUnary))
        encUnary ∧ ∀ z a d (x : User (m z)),
          f ((z,a),(d,x.val)) = ((u (clipped q z a)).plan z d x).value) :
    FlexControl (channel S W m) W (fun a ↦ Disclosure.tagged (u a) (PPT.window q a).win
      (Disclosure.PublicKeys.tagged S.fill (PPT.window q a) (U a))) := by
  obtain ⟨f,fast,correct⟩ := hf
  obtain ⟨a,b,time,poly,ok⟩ := client
  obtain ⟨room,fit⟩ := ClientView.fit p treeBuilder
  refine ⟨TrimClient.program S m q (fun t ↦ f t.1) a, TrimClient.space room b,
    TrimClient.program_time p (TrimClient.ignore_time fast) time,
    TrimClient.space_poly fit.poly poly, ?_⟩
  intro z k t tags
  obtain ⟨e,acts⟩ := ok z k t tags
  have matchAt : TrimClient.Matches (fun w ↦ f w.1) z k (toss t)
      ((u (clipped q z k)).plan z) := correct z k
  exact ⟨TrimClient.memory S W m q z k (toss t) e,
    TrimClient.acts fit matchAt (tags := publicCode W z tags) acts⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
