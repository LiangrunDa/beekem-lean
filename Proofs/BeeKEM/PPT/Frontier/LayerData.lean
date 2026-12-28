module

public import Proofs.BeeKEM.PPT.Frontier.LayerService
public import Proofs.BeeKEM.PPT.Frontier.LayerView

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open IdealSecret (Bits)

namespace Layers

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}

open Host (param param_time slot slot_time names names_time draw src src_time reserve
  reserve_time supplied supplied_time rows_time mask_time)

variable {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r) (b : Boxes p) (flex : Bool)

def profile (x : ReplayInput) := unpackProfile x.2

def cache (x : ReplayInput) : Word :=
  let z := param x
  layerCache p.program b.encrypt z (m z) (q z) (Varying.height q z) (profile x) (slot x)
    (names x) (Host.rows x) (left (src x)) (left (supplied flex x)) (message S z (S.fill z))

def wallet (m q : Nat → Nat) (x : ReplayInput) : Word :=
  let z := param x
  loadBook (m z) (q z) (Varying.height q z) (profile x).1 (names x)

def label (x : ReplayInput) : Word :=
  if flex then left (right (right (src x))) else get (tagTable (Host.rows x)) (slot x)

def grid (x : ReplayInput) : Word :=
  let z := param x
  layerGrid p.program flex z (m z) (q z) (Varying.height q z) (profile x) (slot x)
    (names x) (Host.rows x) (right (reserve x)) (label flex x) (right (supplied flex x))

theorem profile_time : ComputableInPolyTime profile replayEncoding profileEncoding :=
  unpackProfile_time.comp mask_time

theorem cache_time : ComputableInPolyTime (cache p b flex) replayEncoding encBits :=
  layerCache_time p.good.time b.time param_time (p.size.members.comp param_time)
    (p.size.queries.comp param_time) (p.size.height.comp param_time) profile_time slot_time
    names_time rows_time (left_time src_time) (left_time (supplied_time flex))
    ((pad_time p.size p.good).comp param_time)

include p in
theorem wallet_time : ComputableInPolyTime (wallet m q) replayEncoding encBits :=
  loadBook_time (p.size.members.comp param_time) (p.size.queries.comp param_time)
    (p.size.height.comp param_time) profile_time.fst' names_time

theorem label_time : ComputableInPolyTime (label flex) replayEncoding encBits := by
  cases flex
  · exact get_time (tagTable_time.comp rows_time) slot_time
  · exact left_time (right_time (right_time src_time))

theorem grid_time : ComputableInPolyTime (grid p flex) replayEncoding encBits :=
  layerGrid_time p.good.time flex param_time (p.size.members.comp param_time)
    (p.size.queries.comp param_time) (p.size.height.comp param_time) profile_time slot_time
    names_time rows_time (right_time reserve_time) (label_time flex)
    (right_time (supplied_time flex))

variable {p flex}
    {t : Seat m q r} {v : t.Scene P bits} {R : Levels.Profile (m t.z) (q t.z)} {w : Word}

structure Scene (p : Inputs S W m q r) (flex : Bool) (t : Seat m q r)
    (v : t.Scene P bits) (R : Levels.Profile (m t.z) (q t.z)) (w : Word) : Prop where
  base : Host.Matches p flex t v R.leaves w
  tag : label flex (replay t R w) = W.pk t.z (v.tags t.j)

theorem Scene.raw (p : Inputs S W m q r) (t : Seat m q r)
    (ps : Wide.Index (m t.z) (q t.z) (Varying.height q t.z) → (P t.z).PK)
    (side : Plain.Tapes P bits m q (Varying.height q) t.z)
    (vs : Fin (Varying.height q t.z) → Version (P t.z))
    (us : Fin (Varying.height q t.z) → Bits (bits t.z)) (R : Levels.Profile (m t.z) (q t.z)) :
    Scene p false t ⟨ps,side,Derived.tags side.1.1.1,vs,us⟩ R
      (rawViewCode W t.z ps (p.reserve.code t.z side) vs us) := by
  refine ⟨Host.Matches.raw p t ps side vs us R.leaves,?_⟩
  simp only [label, replay, Ticket.input, cellInput, rawViewCode, Host.rows, Host.draw,
    reserve, src, Bool.false_eq_true, ite_false, left_pair, right_pair, reserve_value,
    tagTable_value, slot, slotId, publicCode, get_arr]

theorem Scene.flexible (p : Inputs S W m q r) (t : Seat m q r)
    (ps : Wide.Index (m t.z) (q t.z) (Varying.height q t.z) → (P t.z).PK)
    (side : Plain.Tapes P bits m q (Varying.height q) t.z) (aux : (P t.z).PK)
    (vs : Fin (Varying.height q t.z) → Version (P t.z))
    (ks : Fin (Varying.height q t.z) → (P t.z).DK) (R : Levels.Profile (m t.z) (q t.z)) :
    Scene p true t ⟨ps,side,Function.update (Derived.tags side.1.1.1) t.j aux,vs,S.enc t.z ∘ ks⟩ R
      (flexViewCode S W t.z ps (p.reserve.code t.z side) aux vs ks) := by
  refine ⟨Host.Matches.flexible p t ps side aux vs ks R.leaves,?_⟩
  simp only [label, replay, Ticket.input, cellInput, flexViewCode, src, ite_true,
    left_pair, right_pair, Function.update_self]

end Layers

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
