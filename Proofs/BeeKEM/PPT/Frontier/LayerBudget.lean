module

public import Proofs.BeeKEM.PPT.Frontier.LayerScene
public import Proofs.BeeKEM.PPT.Frontier.LayerPatchLocal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open IdealSecret (Bits)

namespace Layers

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}

open Host (param param_time names_time rows_time)
variable {S : Setup P bits} {W : Wire P} (p : Inputs S W m q r) (b : Boxes p) (flex : Bool)

def boxes (x : ReplayInput) : Word :=
  let z := param x
  let h := Varying.height q z
  let table := left (cache p b flex x)
  tab (q z+1) fun j ↦ tab h fun l ↦ tab (Wide.count (m z) (q z) h) fun i ↦
    layerLocalBox p.program b.encrypt z (m z) (q z) h j l (Host.names x) (Host.rows x) table i

theorem boxes_time : ComputableInPolyTime (boxes p b flex) replayEncoding encBits := by
  let a := encProd replayEncoding encUnary
  let c := encProd a encUnary
  have x := ComputableInPolyTime.fst replayEncoding encUnary
  have y := ComputableInPolyTime.fst a encUnary
  have u := ComputableInPolyTime.fst c encUnary
  have h := x.comp (y.comp u)
  have z := param_time.comp h
  unfold boxes
  refine tab_time (unary_add' (p.size.queries.comp param_time) (.const 1)) ?_
  refine tab_time (p.size.height.comp (param_time.comp x)) ?_
  refine tab_time (p.size.size.comp (param_time.comp (x.comp y))) ?_
  exact layerLocalBox_time p.good.time b.time z (p.size.members.comp z)
    (p.size.queries.comp z) (p.size.height.comp z)
    ((ComputableInPolyTime.snd replayEncoding encUnary).comp (y.comp u))
    ((ComputableInPolyTime.snd a encUnary).comp u) (names_time.comp h) (rows_time.comp h)
    (left_time ((cache_time p b flex).comp h)) (ComputableInPolyTime.snd c encUnary)

def room (x : ReplayInput) := (cache p b flex x).length + (boxes p b flex x).length

def budget (x : ReplayInput) :=
  Host.capacity (m (param x)) (q (param x)) (Varying.height q (param x)) (room p b flex x)

theorem budget_time : ComputableInPolyTime (budget p b flex) replayEncoding encUnary :=
  Host.capacity_time (p.size.members.comp param_time) (p.size.queries.comp param_time)
    (p.size.height.comp param_time) (unary_add' (length_bits.comp (cache_time p b flex))
      (length_bits.comp (boxes_time p b flex)))

theorem polynomial_space :
    ∃ space : Nat → Nat, PolynomiallyBounded space ∧
      ∀ x, budget p b flex x ≤ space (replaySize x) := by
  obtain ⟨c,d,bound⟩ := (budget_time p b flex).polyBounded_length.exists_le
  refine ⟨fun n ↦ c * (n+1)^d, by fun_prop, fun x ↦ ?_⟩
  simpa only [TreeStack.size_unary, replaySize] using bound x

variable {p flex} {t : Seat m q r} {v : t.Scene P bits}
    {R : Levels.Profile (m t.z) (q t.z)} {w : Word}

private theorem tab_le {n : Nat} (f : Nat → Word) (i : Fin n) :
    (f i.val).length ≤ (tab n f).length :=
  MessageSize.entry (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩)

theorem Scene.boxes_short (ok : Scene p flex t v R w) (b : Boxes p)
    (j : Wide.Slot (q t.z)) (l : Fin (Varying.height q t.z))
    (i : Wide.Index (m t.z) (q t.z) (Varying.height q t.z)) :
    let C := (Levels.Meter.prepare R (S.fill t.z) t.j v.pool v.side.1.1.1 v.frames).value
    (W.ct t.z (Levels.localBox C.book v.side.1.1.1 j l i)).length ≤ room p b flex (replay t R w) := by
  intro C
  refine le_trans ?_ (Nat.le_add_left _ _)
  simp only [boxes, ok.cache_eq b, cacheCode, left_pair, Host.names, Host.rows, ok.draw, right_pair,
    show param (replay t R w) = t.z from rfl]
  refine (le_trans ?_ (tab_le _ j))
  refine (le_trans ?_ (tab_le _ l))
  refine (le_trans ?_ (tab_le _ i))
  exact (congrArg List.length
    (layerLocalBox_value p b t.z C.book v.side.1.1.1 j l i)).symm.le

end Layers

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
