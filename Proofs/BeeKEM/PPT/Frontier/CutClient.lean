module

public import Proofs.BeeKEM.PPT.Frontier.CutPlayer
public import Proofs.BeeKEM.PPT.Frontier.TrimClient

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open Levels Phase.Private Phase.Private.Window
open Residual (magnitude)

variable {p : Inputs S W m q r} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {D : Phase.Private.Original P bits m σ r}
    {L w h : Nat → Nat} {H : Book m q L w} {hh : ∀ z, 0 < h z}

open Levels.Family
open Select.Meter (Actor)
open scoped ENNReal
open Oracle.RandomBits (clipped)
open Phase.Private.Window.Sampler.Bucket (half half_poly)

open FairRows
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input

open Pieces
open Inspect (skipMirror skipMirror_fast)

variable {d : Nat → Nat} {e : Nat} (pos : ∀ z, 0 < d z)
    (time : ComputableInPolyTime d encUnary encUnary)
    {B : Nat → Phase.Private.Original P bits m σ r}
    {U : Nat → Tagged P bits m q σ r}

open Levels.Family.Disclosure
open Oracle.RandomBits (clipped_le clipped_pos)

open Lottery.Retry (mean)
open Phase.Learning
open Levels.Family.Disclosure

namespace CutTape

def active (q : Nat → Nat) (c : Bool) (w : CutInput) :=
  if w.1.2.1 < q w.1.1.1 + 1 then cut q c w else 0

theorem active_time (sz : Sizes S m q r) (c : Bool) : TrimClient.Fast (active q c) := by
  have inp := ComputableInPolyTime.id' (encIn := cutEncoding)
  have lim := unary_add' (sz.queries.comp inp.fst'.fst'.fst') (.const 1)
  exact (unary_lt' inp.fst'.snd'.fst' lim).ite_decide (cut_time sz c) (.const 0)

theorem active_value (m : Nat → Nat) (c : Bool) (k : Nat) (t : Tape q r z) :
    TrimClient.Matches (active q c) z k (toss t)
      ((untilAt m q (clipped q z k) (position t + c.toNat)).plan z) := by
  intro d x
  simp only [active, cut_value, untilAt, Veil.row, lt_min_iff, ite_self]
  split_ifs <;> first | rfl | omega

end CutTape

open CutTape

theorem RawControl.cut (client : RawControl (channel S W m) q B)
    (p : Inputs S W m q r) (c : Bool) :
    RawControl (channel S W m) q (CutTape.raw S q c B) := by
  obtain ⟨a,v,time,poly,ok⟩ := client.expand p (extra_time p.size)
  obtain ⟨room,fit⟩ := ClientView.fit (inputs p) treeBuilder
  refine ⟨TrimClient.program S m q (active q c) a, TrimClient.space room v,
    TrimClient.program_time (inputs p) (active_time p.size c) time,
    TrimClient.space_poly fit.poly poly, ?_⟩
  intro z k t
  obtain ⟨e,acts⟩ := ok z k t
  exact ⟨TrimClient.memory S W m q z k (toss t) e,
    TrimClient.acts fit (active_value m c k t) (tags := []) acts⟩

theorem FlexControl.cut (client : FlexControl (channel S W m) W U)
    (p : Inputs S W m q r) (c : Bool) :
    FlexControl (channel S W m) W (CutTape.flex S c U) := by
  obtain ⟨a,v,time,poly,ok⟩ := client.expand p (extra_time p.size)
  obtain ⟨room,fit⟩ := ClientView.fit (inputs p) treeBuilder
  refine ⟨TrimClient.program S m q (active q c) a, TrimClient.space room v,
    TrimClient.program_time (inputs p) (active_time p.size c) time,
    TrimClient.space_poly fit.poly poly, ?_⟩
  intro z k t tags
  obtain ⟨e,acts⟩ := ok z k t tags
  exact ⟨TrimClient.memory S W m q z k (toss t) e,
    TrimClient.acts fit (active_value m c k t) (tags := publicCode W z tags) acts⟩

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
