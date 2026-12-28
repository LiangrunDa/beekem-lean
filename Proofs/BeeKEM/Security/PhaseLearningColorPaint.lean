module

public import Proofs.BeeKEM.Security.PhaseLearningColorJoint
public import Proofs.BeeKEM.Security.PhaseLearningColorPalette

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint

open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling)
open Pack.Labeling (Palette Limits)
open HeldOut (Trace)

variable {m q B W k : Nat} {pool : Set (Trace m)}

def limits (F : Feature m q W) (k : Nat) (v : Trace m) : Limits m q :=
  ⟨F.cut,Common.all m,k,v⟩

def classify (P : Palette m q B) (pos : 0 < B) (F : Feature m q W) (k : Nat) :
    Teach.Plan m q B W :=
  ⟨pos,F,fun _ ↦ true,P.group ∘ limits F k⟩

def Keeps (F : Feature m q W) (pool : Set (Trace m)) : Prop :=
  ∀ a ∈ pool, ∀ b ∈ pool, Preserves F a b

theorem consistent {F : Feature m q W} (ok : Keeps F pool)
    (P : Palette m q B) (pos : 0 < B) :
    (labels (classify P pos F k) pool).Coherent :=
  Labeling.Coherent.of_feature (F := F) rfl
    (fun a b _ ↦ ok a.1 a.2 b.1 b.2)

theorem by_palette {F : Feature m q W} {P : Palette m q B}
    (pos : 0 < B) (keep : Keeps F pool)
    (fit : ∀ v ∈ pool, P.Fits (limits F k v)) :
    Feasible (classify P pos F k) k pool := by
  let S := labels (classify P pos F k) pool
  apply (feasible_iff_wallets (consistent keep P pos)).mpr
  exact P.pairs (S := S) (k := k) (fun a ↦ fit a.1 a.2)

theorem by_check {F : Feature m q W} {P : Palette m q B}
    (pos : 0 < B) (keep : Keeps F pool)
    (pass : ∀ v ∈ pool, P.check (limits F k v) = true) :
    Feasible (classify P pos F k) k pool :=
  by_palette pos keep fun v hv ↦ (P.check_iff _).mp (pass v hv)

theorem Keeps.words (D : Journal.Words m q W) (actual : ∀ v ∈ pool, Replayed v)
    (listed : ∀ v ∈ pool, D.Listed v) : Keeps D.field pool :=
  fun a ha b hb ↦ D.preserves (actual a ha) (actual b hb) (listed b hb)

theorem by_words {P : Palette m q B} (pos : 0 < B)
    (D : Journal.Words m q W) (actual : ∀ v ∈ pool, Replayed v)
    (listed : ∀ v ∈ pool, D.Listed v)
    (fit : ∀ v ∈ pool, P.Fits (limits D.field k v)) :
    Feasible (classify P pos D.field k) k pool :=
  by_palette pos (Keeps.words D actual listed) fit

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint
