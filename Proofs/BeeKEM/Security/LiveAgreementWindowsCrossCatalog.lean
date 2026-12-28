module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossBook

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross

open IdealSecret SingleChallenge Wide Wide.Select
open Wide.Select.Timing

open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune.Filtered
open Common.Pack

namespace Projection

variable {m q k d W n L : Nat} {i j : Wide.Slot q} {x : User m}
  {t v : Trace m} {xs : Set (Trace m)} {use : Common.Access m}
  {label : Trace m → Fin L} {B : Nat}

open Phase.Traffic

namespace Script

open Phase.Learning.BatchFit

abbrev Catalog (m L : Nat) := Fin L → List (Query (User m))

namespace Catalog

variable (P : Catalog m L)

def clip (i : Wide.Slot q) (xs : List (Query (User m))) :=
  Journal.key ((Journal.key (throughRow i xs)).take (q+1))

def decode (q L d : Nat) (b : Fin (price q L d)) : Fin L × (Fin d → Fin (q+2)) :=
  let v := finProdFinEquiv.symm b
  (v.1,finFunctionFinEquiv.symm v.2)

theorem decode_tag (c : Fin L) (val : Fin d → Fin (q+2)) :
    decode q L d (tag c val) = (c,val) := by
  simp only [decode,tag,Equiv.symm_apply_apply]

def pick (q d : Nat) (b : Fin (price q L d)) (i : Wide.Slot q) : Bool :=
  (List.finRange d).any fun j ↦ decide (finSuccEquiv (q+1) ((decode q L d b).2 j) = some i)

def compile (q d : Nat) : Table m q (price q L d) :=
  table fun b i ↦
    if pick q d b i then some (clip i (P (decode q L d b).1)) else none

theorem small (q d : Nat) : (compile P q d).Small := by
  intro b i xs mem
  simp only [compile,table_at] at mem
  split at mem
  · obtain rfl := Option.some.inj mem
    exact ⟨(List.length_filter_le _ _).trans (List.length_take_le ..),key_twice _⟩
  contradiction

theorem pick_positions (c : Fin L) (few : (maxima q t).card ≤ d) :
    pick q d (tag c (positions q d t)) i = true ↔ i ∈ maxima q t := by
  simp only [pick,List.any_eq_true,List.mem_finRange,true_and,decide_eq_true_eq,
    decode_tag,mem_positions few]

def Follows (q d : Nat) (t : Trace m) : Prop :=
  (maxima q t).card ≤ d ∧ ∃ c, ∀ i ∈ maxima q t,
    Journal.word i t = Journal.key (throughRow i (P c))

theorem of_prefix (few : (maxima q t).card ≤ d) (c : Fin L)
    (sub : Journal.key t.log <+: Journal.key (P c)) : Follows P q d t := by
  refine ⟨few,c,fun i mem ↦ ?_⟩
  exact word_of_prefix (v := entry (P c)) (mem_maxima.mp mem).1 sub

variable {P}

theorem Follows.matches (ok : Follows P q d t) (len : t.log.length ≤ q+1) :
    ∃ b, (compile P q d).Matches b t := by
  obtain ⟨few,c,same⟩ := ok
  let code := tag c (positions q d t)
  have active : (compile P q d).active code = fun i ↦ i ∈ maxima q t := by
    funext i
    apply propext
    simp only [Table.active,compile,table_at,code,pick_positions c few]
    by_cases h : i ∈ maxima q t <;> simp [h]
  refine ⟨code,?_,?_⟩
  · rw [active]
    exact maxima_roots q t
  rw [active]
  intro i mem
  have bound : (Journal.word i t).length ≤ q+1 :=
    (List.length_filter_le _ _).trans ((through_length i t.log).trans len)
  simp only [compile,code,table_at,ite_eq_left ((pick_positions c few).mpr mem),
    decode_tag,clip,← same i mem,List.take_of_length_le bound]
  exact congrArg some (key_twice _)

theorem includes (yes : ∀ t ∈ xs, Follows P q d t)
    (len : ∀ t ∈ xs, t.log.length ≤ q+1) : (compile P q d).Includes xs :=
  fun t ht ↦ (yes t ht).matches (len t ht)

end Catalog
end Script
end Projection
end Observe.Windows.Cross

end Proofs.BeeKEM.Security.Live.Agreement
