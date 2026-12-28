module

public import Proofs.BeeKEMVariants.D1.Simulation.SensorReady

@[expose] public section

namespace BeeKEMVariants.Dynamic.Embedding.Sensor.Roll

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret Oracle.OneKey.Meter ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier Replay Controller

open Fields (readBit readBit_ofFn bitTab bitTab_value allBelow allBelow_iff)

abbrev State := Word × Word × Bool
def encoding := encProd encBits (encProd encBits encBool)
def size (B : ℕ) := 4 * B + 3

def zero (B : ℕ) := bitTab B fun _ ↦ false
def copy (B : ℕ) (w : Word) := bitTab B (readBit w)
def initial (B : ℕ) : State := (zero B,zero B,false)

def merge (B : ℕ) (w : Word) (addresses : List ℕ) :=
  bitTab B fun i ↦ readBit w i || addresses.any (fun j ↦ decide (j = i))

def advance (B target now : ℕ) (st : State) (live : Bool) (addresses : List ℕ) : State :=
  (copy B (if now = target then st.2.1 else st.1),merge B st.2.1 addresses,
    if now = target then live else st.2.2)

def observation (B slot : ℕ) (es : Edges) (st : State) (accept marked : Bool) : Observation :=
  ((B,slot),es,(st.1,st.2.1),st.2.2,accept,marked)

theorem zero_eq (B : ℕ) : zero B = mask (∅ : Finset (Fin B)) := by
  apply bitTab_value
  intro i
  simp

theorem copy_eq {B : ℕ} (s : Finset (Fin B)) : copy B (mask s) = mask s :=
  bitTab_value (mask_at s)

theorem merge_eq {B : ℕ} (s : Finset (Fin B)) (a : List (Fin B)) :
    merge B (mask s) (a.map Fin.val) = mask (s ∪ a.toFinset) := by
  apply bitTab_value
  intro i
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true,mask_at,decide_eq_true_eq,List.any_eq_true,Finset.mem_union,
    List.mem_toFinset]
  have hit : (∃ j ∈ a.map Fin.val, j = i.val) ↔ i ∈ a := by simp [List.mem_map, Fin.val_inj]
  exact or_congr Iff.rfl hit

theorem initial_length (B : ℕ) : (encoding (initial B)).length = size B := by
  simp only [encoding,initial,zero,bitTab,length_encProd,encBits_apply,List.length_map,
    List.length_range,encBool_apply,List.length_cons,List.length_nil,size]
  omega

theorem advance_length (B target now : ℕ) (st : State) (live : Bool) (addresses : List ℕ) :
    (encoding (advance B target now st live addresses)).length = size B := by
  simp only [encoding,advance,copy,merge,bitTab,length_encProd,encBits_apply,List.length_map,
    List.length_range,encBool_apply,List.length_cons,List.length_nil,size]
  omega

section Timing
variable {X : Type} {e : X ↪ Word} {B target now slot : X → ℕ} {w : X → Word}
    {live accept marked : X → Bool} {addresses : X → List ℕ} {st : X → State} {es : X → Edges}
    (hB : ComputableInPolyTime B e encUnary)
include hB

@[fun_prop] theorem size_time :
    ComputableInPolyTime (fun x ↦ size (B x)) e encUnary :=
  unary_add' (unary_mul' (.const 4) hB) (.const 3)

@[fun_prop] theorem zero_time :
    ComputableInPolyTime (fun x ↦ zero (B x)) e encBits :=
  Fields.bitTab_time hB (.const false)

@[fun_prop] theorem copy_time (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun x ↦ copy (B x) (w x)) e encBits := by
  have base := ComputableInPolyTime.fst e encUnary
  have id := ComputableInPolyTime.snd e encUnary
  exact Fields.bitTab_time hB (Fields.readBit_time.comp ((hw.comp base).prod id))

@[fun_prop] theorem initial_time :
    ComputableInPolyTime (fun x ↦ initial (B x)) e encoding :=
  (zero_time hB).prod ((zero_time hB).prod (.const false))

@[fun_prop] theorem merge_time (hw : ComputableInPolyTime w e encBits)
    (ha : ComputableInPolyTime addresses e (encList encUnary)) :
    ComputableInPolyTime (fun x ↦ merge (B x) (w x) (addresses x)) e encBits := by
  have base := ComputableInPolyTime.fst e encUnary
  have i := ComputableInPolyTime.snd e encUnary
  have idx := ComputableInPolyTime.fst encUnary encUnary
  have addr := ComputableInPolyTime.snd encUnary encUnary
  have hit := anyWith (addr.decide_eq' idx) i (ha.comp base)
  exact Fields.bitTab_time hB (bool_or' (Fields.readBit_time.comp ((hw.comp base).prod i)) hit)

@[fun_prop] theorem advance_time (ht : ComputableInPolyTime target e encUnary)
    (hn : ComputableInPolyTime now e encUnary) (hs : ComputableInPolyTime st e encoding)
    (hl : ComputableInPolyTime live e encBool)
    (ha : ComputableInPolyTime addresses e (encList encUnary)) :
    ComputableInPolyTime (fun x ↦ advance (B x) (target x) (now x) (st x)
      (live x) (addresses x)) e encoding := by
  have here := hn.decide_eq' ht
  exact (copy_time hB (here.ite_decide hs.snd'.fst' hs.fst')).prod
    ((merge_time hB hs.snd'.fst' ha).prod (here.ite_decide hl hs.snd'.snd'))

@[fun_prop] theorem observation_time (hi : ComputableInPolyTime slot e encUnary)
    (he : ComputableInPolyTime es e edgesEncoding)
    (hs : ComputableInPolyTime st e encoding) (ha : ComputableInPolyTime accept e encBool)
    (hm : ComputableInPolyTime marked e encBool) :
    ComputableInPolyTime (fun x ↦ observation (B x) (slot x) (es x) (st x) (accept x)
      (marked x)) e observationEncoding :=
  (hB.prod hi).prod (he.prod ((hs.fst'.prod hs.snd'.fst').prod
    (hs.snd'.snd'.prod (ha.prod hm))))

end Timing

end BeeKEMVariants.Dynamic.Embedding.Sensor.Roll
