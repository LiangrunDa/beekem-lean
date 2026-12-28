module

public import Proofs.BeeKEM.Security.PhaseLearningColorCoord

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

open Neighborhood (Coord value)

variable {α : Type} {m q B k d : Nat} {S : Labeling α m q B}

def coords (m q : Nat) : List (Coord m q) :=
  (List.finRange (m+1)).map Sum.inl ++ (List.finRange (q+1)).map Sum.inr

@[simp] theorem mem_coords (c : Coord m q) : c ∈ coords m q := by
  cases c <;> simp [coords]

@[simp] theorem length_coords (m q : Nat) : (coords m q).length = (m+1)+(q+1) := by
  simp [coords]

def coor : Site m q → Coord m q
  | .inl x => .inl x
  | .inr (j,_) => .inr j

structure Limits (m q : Nat) where
  cut : Slice m q
  use : Access m
  k : Nat
  trace : Transcript (User m)

def limits (S : Labeling α m q B) (k : Nat) (a : α) : Limits m q :=
  ⟨S.cut,S.use,k,S.trace a⟩

namespace Limits

variable (L : Limits m q)

def atSite := siteOf L.cut L.trace

theorem coor_site (c : Coord m q) : coor (L.atSite c) = c := by
  cases c <;> rfl

def low := value (Common.least q L.use L.trace)
def high : Coord m q → Bool := permitted L.k L.trace

def Sound : Prop := ∀ c, L.low c = true → L.high c = true

def Fits (label : Site m q → Bool) : Prop :=
  ∀ c, (L.low c = true → label (L.atSite c) = true) ∧
    (label (L.atSite c) = true → L.high c = true)

theorem Fits.sound {L : Limits m q} {label : Site m q → Bool} (ok : L.Fits label) :
    L.Sound := fun c on ↦ (ok c).2 ((ok c).1 on)

def tests (label : Site m q → Bool) : Bool :=
  (coords m q).all fun c ↦
    let b := label (L.atSite c)
    decide (L.low c = true → b = true) && decide (b = true → L.high c = true)

theorem tests_iff (label : Site m q → Bool) : L.tests label = true ↔ L.Fits label := by
  simp only [tests,List.all_eq_true,mem_coords,true_implies,Bool.and_eq_true,
    decide_eq_true_eq,Fits]

end Limits

theorem limits_sound_iff :
    (∀ a, (S.limits k a).Sound) ↔ S.Individual k := individual_iff.symm

structure Palette (m q B : Nat) where
  group : Limits m q → Fin B
  label : Fin B → Site m q → Bool

namespace Palette

variable (P : Palette m q d) (L : Limits m q)

def Fits := L.Fits (P.label (P.group L))
def check := L.tests (P.label (P.group L))

theorem check_iff : P.check L = true ↔ P.Fits L := L.tests_iff _

def traces (S : Labeling α m q B) (k : Nat) := S.recolor (P.group ∘ S.limits k)

theorem pairs (ok : ∀ a, P.Fits (S.limits k a)) : (P.traces S k).WalletPairs k := by
  have bounds : S.Between k (fun a c ↦ P.label (P.group (S.limits k a)) (S.site a c)) := ok
  exact bounds.recolor _ (fun _ _ eq _ same ↦ congrArg₂ P.label eq same)

theorem clear (cut : S.ConsistentCut) (ok : ∀ a, P.Fits (S.limits k a)) :
    (P.traces S k).Clear k :=
  (P.pairs ok).clear (cut.recolor _)

theorem admitted (cut : S.ConsistentCut) (pos : 0 < d)
    (ok : ∀ a, P.Fits (S.limits k a)) (a : α) :
    (((P.traces S k).smallest.planWith S.cut).earliest pos k S.use).ok (S.trace a) = true :=
  (P.clear cut ok).covers.admitted pos a

end Palette

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
