module

public import Proofs.BeeKEMVariants.D1.Index.ReadyScheduleWork

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ReadySchedule

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {U ι : Type} {limit c : ℕ} {xs ys : List (Request U)}

def Fits (limit : ℕ) : Request U → Prop
  | .create _ es => es = []
  | .deliver _ n _ => 1 ≤ n ∧ n ≤ limit
  | .add .. | .remove .. | .update .. => True
  | _ => False

def Short (limit : ℕ) (xs : List (Request U)) := ∀ q ∈ xs, Fits limit q

theorem Short.append (a : Short limit xs) (b : Short limit ys) : Short limit (xs ++ ys) := by
  intro q mem
  exact (List.mem_append.mp mem).elim (a q) (b q)

theorem Short.flat {is : List ι} {f : ι → List (Request U)}
    (prices : ∀ i, Short limit (f i)) : Short limit (is.flatMap f) := by
  intro q mem
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp mem
  exact prices i q h

theorem Short.map {is : List ι} {f : ι → Request U}
    (prices : ∀ i, Fits limit (f i)) : Short limit (is.map f) := by
  intro q mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  exact prices i

theorem previous_short (o x : U) (ok : c+1 ≤ limit) : Short limit (previous o x c) := by
  simp [Short,previous,enter,Fits]
  omega

theorem partners_short (o a b : U) (ok : c+1 ≤ limit) (large : 2 ≤ limit) :
    Short limit (partners o a b c) := by
  simp [Short,partners,enter,replay,Fits]
  omega

def maxField (d k : ℕ) := 3 + 4*d + 3*columns d k

theorem user_bound (d k : ℕ) (x : User d k) : x.val ≤ maxField d k := by
  unfold maxField
  have upper : x.val < 1+2*d+2*columns d k := x.isLt
  omega

theorem pre_bound (d k : ℕ) : Short (maxField d k) (preprocess d k) := by
  refine Short.append (Short.append
    (Short.append (Short.append ?_ (Short.flat ?_)) (Short.flat ?_)) (Short.flat ?_))
      (Short.map ?_)
  · simp [Short,Fits]
  · intro i
    exact previous_short _ _ (by unfold maxField; omega)
  · intro i
    exact partners_short _ _ _ (by unfold maxField; omega) (by unfold maxField; omega)
  · intro i
    apply Short.map
    intro j
    exact ⟨by decide,by unfold maxField; omega⟩
  intro i
  trivial

theorem bounded (d k : ℕ) (y : Probe.Bits d) (f : Probe.Row d k) (b : Probe.Bits k) :
    Short (maxField d k) (requests d k y f b) := by
  refine Short.append (Short.append (pre_bound d k) (Short.map ?_)) ?_
  · intro i
    exact ⟨by decide,by unfold maxField; omega⟩
  simp [Short,ask,Fits,maxField]
  omega

end BeeKEMVariants.Dynamic.D1ReadySchedule
