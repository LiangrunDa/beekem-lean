module

public import Proofs.BeeKEM.Security.SelectLevelsShareBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Share

open Attention Concentration
open History (Tables Label region)

variable {d : Target.Selectors m q} {W : Law m} {p r : PublicEvent m}
    {C : References m q} {a b z k : Nat} {R U : Nat → Nat}
    {t : Transcript (User (m z))} {i : Tables m q z}

def backup (d : Target.Selectors m q) : Label m (Tables m q) :=
  fun z k t ↦ History.decode d z k (History.causal d z k t)

theorem valid (d : Target.Selectors m q) (z k t) (yes : Attention.eligible d z k t) :
    serves d z k (backup d z k t) t := History.resolves d z k t yes

noncomputable def owner (W : Law m) (d : Target.Selectors m q) : Label m (Tables m q) :=
  fun z k ↦ (W z k).assign (serves d z k) (Attention.eligible d z k) (backup d z k)

noncomputable def tag (W : Law m) (d : Target.Selectors m q) :
    Label m (fun z ↦ Option (Tables m q z)) := by
  classical
  exact fun z k t ↦ if Attention.eligible d z k t then some (owner W d z k t) else none

def decode (m q : Nat → Nat) : History.Decoder (fun z ↦ Option (Tables m q z)) m q :=
  fun _ _ s ↦ s.getD (Replay.Nearby.blank ..)

theorem owner_valid (yes : Attention.eligible d z k t) : serves d z k (owner W d z k t) t :=
  (W z k).assigned _ _ _ (valid d z k t yes)

theorem resolves (W : Law m) (d : Target.Selectors m q) :
    History.Resolves d (tag W d) (decode m q) := by
  intro z k t yes
  simp only [decode,tag,ite_eq_left yes,Option.getD_some]
  exact owner_valid yes

theorem tag_eq : tag W d z k t = some i ↔
    Attention.eligible d z k t ∧ owner W d z k t = i := by
  by_cases yes : Attention.eligible d z k t <;> simp [tag,yes]

def large (W : Law m) (d : Target.Selectors m q) (b z k : Nat) (i : Tables m q z) :=
  Heavy (W z k) (tag W d z k) (z^b) (some i)

theorem large_iff : large W d b z k i ↔
    (W z k).Popular (serves d z k) (Attention.eligible d z k) (backup d z k) (z^b) i := by
  simp only [large,Heavy,tag_eq,owner,Weights.Popular]
  rfl

def high (W : Law m) (d : Target.Selectors m q) (b : Nat) : PublicEvent m :=
  fun z k t ↦ Attention.eligible d z k t ∧ History.common W (tag W d) b z k t

def low (W : Law m) (d : Target.Selectors m q) (b : Nat) : PublicEvent m :=
  History.omitted (Attention.eligible d) (History.common W (tag W d) b)

theorem common_iff (yes : Attention.eligible d z k t) :
    History.common W (tag W d) b z k t ↔ large W d b z k (owner W d z k t) := by
  unfold History.common
  rw [tag_eq.mpr ⟨yes,rfl⟩]
  rfl

end Share

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
