module

public import Proofs.BeeKEM.Security.LayerPath
public import Proofs.BeeKEM.Security.Reduction
public import Proofs.BeeKEM.Security.SingleChallenge
public import Proofs.BeeKEM.Security.LayerShape

@[expose] public section

namespace Proofs.BeeKEM.Security

open MeasureTheory Averaging

namespace Averaging

variable {B : Type*}

def Slot.Allows (ok : B → Prop) : Slot B → Prop
  | .idle => True
  | .run a _ => ok a

def Sampler.Allows (s : Sampler B) (ok : B → Prop) : Prop :=
  ∀ i < s.challenges, ∀ j < 2*s.layers, ((s.table i).slot s.layers (s.active i) j).Allows ok

theorem Row.allows {r : Row B} {ok : B → Prop} {h : Nat}
    (f : ∀ j < h, (r.forward j).Allows ok)
    (b : ∀ j < h, (r.backward j).Allows ok) (L j : Nat) :
    (r.slot L h j).Allows ok := by
  unfold Row.slot
  split
  · split
    · exact f _ ‹_›
    · trivial
  · split
    · exact b _ ‹_›
    · trivial

end Averaging

namespace Batch

variable {P : Suite} {W : Type} {len : P.SK → Nat} {limit : Nat}

theorem Route.Legal.nike {d : Route P W} (h : d.Legal len limit) (L j : Nat) :
    (d.nike.slot L (d.top+1) j).Allows (fun a ↦ a.count ≤ limit) := by
  apply Row.allows
  · intro i hi
    exact (h.1 i (Nat.le_of_lt_succ hi)).1
  · intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | eq
    · simpa [Route.nike, lt.ne, Slot.Allows, Context.nike] using (h.2 i lt).1
    · subst i
      simpa [Route.nike, Slot.Allows, Context.nike] using (h.1 d.top le_rfl).1

theorem Route.Legal.se {d : Route P W} (h : d.Legal len limit) (L j : Nat) :
    (d.se.slot L (d.top+1) j).Allows (fun a ↦ a.count ≤ limit ∧ a.EqualLength len) := by
  apply Row.allows
  · intro i hi
    exact h.1 i (Nat.le_of_lt_succ hi)
  · intro i hi
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | eq
    · simp only [Route.se, ite_eq_right lt.ne, Slot.Allows]
      exact h.2 i lt
    · subst i
      simp [Route.se, Slot.Allows]

abbrev Rows (P : Suite) (W : Type) := Nat → Option (Route P W)

def height (r : Rows P W) (i : Nat) : Nat :=
  match r i with
  | none => 0
  | some d => d.top + 1

def idle {B : Type*} : Row B := ⟨fun _ ↦ .idle, fun _ ↦ .idle⟩

def left (r : Rows P W) (i : Nat) : Row (HKR P W) :=
  match r i with
  | none => idle
  | some d => d.nike

def right (r : Rows P W) (i : Nat) : Row (CPA P W) :=
  match r i with
  | none => idle
  | some d => d.se

def Legal (r : Rows P W) (c : Nat) (len : P.SK → Nat) (limit : Nat) : Prop :=
  ∀ i < c, ∀ d, r i = some d → d.Legal len limit

theorem Legal.left_ok {r : Rows P W} {c : Nat} (h : Legal r c len limit) (L : Nat) :
    (Sampler.mk c L (height r) (left r)).Allows (fun a ↦ a.count ≤ limit) := by
  intro i hi j _
  change ((left r i).slot L (height r i) j).Allows _
  cases e : r i with
  | none => simp [height, e, Row.slot, Slot.Allows]
  | some d => simpa only [left, height, e] using (h i hi d e).nike L j

theorem Legal.right_ok {r : Rows P W} {c : Nat} (h : Legal r c len limit) (L : Nat) :
    (Sampler.mk c L (height r) (right r)).Allows (fun a ↦ a.count ≤ limit ∧ a.EqualLength len) := by
  intro i hi j _
  change ((right r i).slot L (height r i) j).Allows _
  cases e : r i with
  | none => simp [height, e, Row.slot, Slot.Allows]
  | some d => simpa only [right, height, e] using (h i hi d e).se L j

variable {U Ω S R : Type} {G : Game U Ω S R} {A : Game.Player U R}
  {c n k i : Nat}

def event (G : Game U Ω S R) (A : Game.Player U R) (c k i : Nat) (b : Bool) : Set Ω :=
  {ω | Game.Accept k true (G.run A k (SingleChallenge.world c i b) ω)}

theorem event_eq [MeasurableSpace Ω] (μ : Measure Ω) (b : Bool) :
    μ.real (event G A c k i b) = Hybrid.single (G.cutOutput μ A c k) i b := rfl

theorem unused {K : Type} {D : SingleChallenge.Source U Ω S R K}
    {ω : SingleChallenge.Coins Ω K} (none : (D.run A c k i true ω).forwarded = []) :
    ω ∈ event D.game A c k i true ↔ ω ∈ event D.game A c k i false := by
  have h := D.no_call none false
  rw [D.run_eq, D.run_eq] at h
  simp only [event, Set.mem_ofPred_eq, h]

variable [MeasurableSpace Ω] [MeasurableSpace W] [MeasurableSpace P.PK]
  [MeasurableSpace P.SK] [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
  {μ : Measure Ω} {ν : ∀ r, Measure (Tape P W r)} {r : Rows P W}

def Presents (r : Rows P W) (G : Game U Ω S R) (μ : Measure Ω)
    (ν : ∀ d, Measure (Tape P W d)) (A : Game.Player U R) (c k : Nat) : Prop :=
  ∀ i < c, match r i with
    | none => event G A c k i true =ᵐ[μ] event G A c k i false
    | some d => d.Presents μ ν (event G A c k i true) (event G A c k i false)

theorem Presents.path (h : Presents r G μ ν A c k) (hi : i < c) :
    Path (hkr ν) (cpa ν) (left r i) (right r i) (height r i)
      (Hybrid.single (G.cutOutput μ A c k) i true)
      (Hybrid.single (G.cutOutput μ A c k) i false) := by
  have edge := h i hi
  rw [← event_eq, ← event_eq]
  cases e : r i with
  | none =>
    rw [e] at edge
    have same : μ.real (event G A c k i true) = μ.real (event G A c k i false) :=
      measureReal_congr edge
    rw [same]
    simp only [left, right, height, e]
    exact .zero _
  | some d =>
    rw [e] at edge
    simp only [left, right, height, e]
    exact Route.Presents.path edge

theorem Presents.paths (h : Presents r G μ ν A c k)
    (size : ∀ i < c, height r i ≤ Nat.clog 2 (n+2)) :
    G.AveragedPaths μ A k c n (hkr ν) (cpa ν) (height r) (left r) (right r) :=
  fun _ hi ↦ ⟨size _ hi, h.path hi⟩

theorem Presents.of_challenged [DecidableEq U] (h : Presents r G μ ν A c k)
    (budget : G.Budget A c n) (hk : 1 ≤ k)
    (lengths : ∀ i < c, height r i = 0 ∨
      ∃ (b : Bool) (ω : Ω) (N : Network U P) (K : Keys P), ∃ ops s j patch,
        Challenged (G.run A k (fun _ ↦ b) ω) i N K ops s j patch ∧
          height r i = patch.layers.length) :
    G.AveragedPaths μ A k c n (hkr ν) (cpa ν) (height r) (left r) (right r) :=
  Game.AveragedPaths.of_challenged budget hk (fun _ hi ↦ h.path hi) lengths

end Batch
end Proofs.BeeKEM.Security
