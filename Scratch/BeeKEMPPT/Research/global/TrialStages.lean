import Scratch.BeeKEMPPT.Research.global.TrialStable
import Scratch.BeeKEMPPT.Research.fresh_machine.DualSpec

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open TrialTape (fetch fields fetch_time fetch_join join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

abbrev Memory := Word × Word × Word × Word
def memCode : Memory ↪ Word := encProd encBits (encProd encBits (encProd encBits encBits))

def first (S : Setup P bits) (run : Dual.Input → Word) (z k i : ℕ) (ω Q pairs : Word) :=
  run (z,k,i,ω,Q,pairs,Assignment.poolPublic pairs,false,[],message S z (S.fill z))

def allocation (M R H i : ℕ) (pairs hit : Word) : List ℕ :=
  let u := (left (right hit)).length
  let t := right (right hit)
  if hasEvent hit then Assignment.plan M R H i u pairs t else List.replicate (len pairs) 0

def second (run : Dual.Input → Word) (M R H z k i : ℕ)
    (ω Q pairs hit f key ct y : Word) : Bool :=
  let u := (left (right hit)).length
  let t := right (right hit)
  let path := Assignment.patch M R H i u pairs t f key ct
  let table := replace M R H i (treeDepth t) (Assignment.poolPublic pairs) f key
  if hasEvent hit then decide (run (z,k,i,ω,Q,pairs,table,true,path,y) = [true]) else false

def phases (S : Setup P bits) (m q : ℕ → ℕ) (run : Dual.Input → Word) : Indexed.Family Memory :=
  fun k i ↦
    { plan := fun ⟨z,ω,Q,pairs⟩ ↦
        let hit := first S run z k i ω Q pairs
        ((ω,Q,pairs,hit),allocation (m z) (q z) (Varying.height q z) i pairs hit)
      run := fun ⟨z,⟨ω,Q,pairs,hit⟩,f,key,ct,y⟩ ↦
        second run (m z) (q z) (Varying.height q z) z k i ω Q pairs hit f key ct y }

section
variable {run : Dual.Input → Word} (fast : ComputableInPolyTime run Dual.encoding encBits)
    {X : Type} {e : X ↪ Word} {z k i : X → ℕ} {ω Q pairs hit f key ct y : X → Word}
    (hz : ComputableInPolyTime z e encUnary) (hk : ComputableInPolyTime k e encUnary)
    (hi : ComputableInPolyTime i e encUnary) (hw : ComputableInPolyTime ω e encBits)
    (hQ : ComputableInPolyTime Q e encBits) (hr : ComputableInPolyTime pairs e encBits)
    (ht : ComputableInPolyTime hit e encBits)

include p hz hi hr

include fast hk hw hQ in
theorem first_time :
    ComputableInPolyTime (fun a ↦ first S run (z a) (k a) (i a) (ω a) (Q a) (pairs a)) e encBits := by
  have table := Assignment.poolPublic_time hr
  have pad := (pad_time p.size p.good).comp hz
  exact fast.comp (hz.prod (hk.prod (hi.prod (hw.prod (hQ.prod (hr.prod (table.prod
    ((ComputableInPolyTime.const false).prod ((ComputableInPolyTime.const []).prod pad)))))))))

include ht in
theorem allocation_time :
    ComputableInPolyTime (fun a ↦ allocation (m (z a)) (q (z a)) (Varying.height q (z a))
      (i a) (pairs a) (hit a)) e (encList encUnary) := by
  have u := length_bits.comp (left_time (right_time ht))
  have t := right_time (right_time ht)
  have yes := Assignment.plan_time (p.size.members.comp hz) (p.size.queries.comp hz)
    (p.size.height.comp hz) hi u t hr
  exact (hasEvent_time ht).ite yes (ComputableInPolyTime.replicate (len_time hr) (.const 0))

include fast hk hw hQ ht in
theorem second_time (hf : ComputableInPolyTime f e encBits)
    (hp : ComputableInPolyTime key e encBits) (hc : ComputableInPolyTime ct e encBits)
    (hy : ComputableInPolyTime y e encBits) :
    ComputableInPolyTime (fun a ↦ second run (m (z a)) (q (z a)) (Varying.height q (z a))
      (z a) (k a) (i a) (ω a) (Q a) (pairs a) (hit a) (f a) (key a) (ct a) (y a)) e encBool := by
  have u := length_bits.comp (left_time (right_time ht))
  have t := right_time (right_time ht)
  have M := p.size.members.comp hz
  have R := p.size.queries.comp hz
  have H := p.size.height.comp hz
  have path := Assignment.patch_time M R H hi u hr t hf hp hc
  have table := replace_time M R H hi (treeDepth_time t) (Assignment.poolPublic_time hr) hf hp
  have yes := fast.comp (hz.prod (hk.prod (hi.prod (hw.prod (hQ.prod (hr.prod (table.prod
    ((ComputableInPolyTime.const true).prod (path.prod hy)))))))))
  exact (hasEvent_time ht).ite (yes.decide_eq' (.const [true])) (.const false)

end

include p in
theorem phases_time {run : Dual.Input → Word} (fast : ComputableInPolyTime run Dual.encoding encBits) :
    Indexed.Time memCode (phases S m q run) := by
  constructor
  · have x := ComputableInPolyTime.id'
      (encIn:=encProd Indexed.indices (encProd encUnary (encProd encBits (encProd encBits encBits))))
    have idx := x.fst'
    have z := x.snd'.fst'
    have t := x.snd'.snd'
    have hit := first_time p fast z idx.fst' idx.snd' t.fst' t.snd'.fst' t.snd'.snd'
    exact (t.fst'.prod (t.snd'.fst'.prod (t.snd'.snd'.prod hit))).prod
      (allocation_time p z idx.snd' t.snd'.snd' hit)
  · have x := ComputableInPolyTime.id'
      (encIn:=encProd Indexed.indices (encProd encUnary (encProd memCode
        (encProd encBits (encProd encBits (encProd encBits encBits))))))
    have idx := x.fst'
    have z := x.snd'.fst'
    have t := x.snd'.snd'.fst'
    have v := x.snd'.snd'.snd'
    exact second_time p fast z idx.fst' idx.snd' t.fst' t.snd'.fst' t.snd'.snd'.fst'
      t.snd'.snd'.snd' v.fst' v.snd'.fst' v.snd'.snd'.fst' v.snd'.snd'.snd'

#print axioms phases_time
end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun
