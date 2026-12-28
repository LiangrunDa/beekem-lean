module

public import Proofs.BeeKEM.Security.CostRepeat
public import Proofs.BeeKEM.Security.RepeatedOpen

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Repeat.Open

open Live IdealSecret
open _root_.Proofs.BeeKEM.Security.Live.Repeated

variable {P : Suite} {n q : Nat}
    (e : P.SK ↪ Bits n) (fill : P.SK) (A : Game.Player Bool (Pair.Response P n)) (k : Nat)
    (active : Active q) (i : Slot q) (u : Bool)

def viewer : Path.Viewer (permittedPrograms e fill A k active i u).delivery where
  run x _ _ vs z :=
    if active i u then
      let out := dispatch (exposed u i x.1 vs) A k i.val u x.2 (other e i x.1) z
      ⟨out.value, out.steps + 3⟩
    else ⟨false, 2⟩
  correct x pk root vs z := by
    cases enabled : active i u with
    | false => simp [permittedPrograms, enabled, Batch.Path.Replay.delivery]
    | true =>
      let s : Render Bool P n (i.val+1) := ⟨i.val, x.2, exposed u i x.1 vs, other e i x.1⟩
      have eq := render_value s k A u z (e fill) (Nat.lt_succ_self _)
      simp only [permittedPrograms, enabled, ↓reduceIte, Batch.Path.Replay.delivery,
        openReplay, Render.forAuthor, s] at eq ⊢
      rw [eq]
      split <;> rename_i h <;> erw [h]

theorem viewer_bound (queries : Game.QueryBound A (q+1)) :
    Path.Bounded (viewer e fill A k active i u) (viewBound q) := by
  intro x pk root vs z
  simp only [viewer]
  split
  · exact Nat.add_le_add_right (dispatch_steps _ queries _ _ _ _ _ _) 3
  · exact (show 2 ≤ _ from by unfold viewBound; omega)

def runHK (b : Bool) (x : Choice (Branch (q := q) P n)) : Tick Bool :=
  let v := viewer e fill A k active x.1 x.2.1
  prepare x.1 (Path.run (Path.hkrAt v) b x.2.2)

def runSE (b : Bool) (x : Choice (Branch (q := q) P n)) : Tick Bool :=
  let v := viewer e fill A k active x.1 x.2.1
  prepare x.1 (Path.run (Path.cpaAt v) b x.2.2)

def runOutput (x : Choice (Terminal (q := q) P n)) : Tick Bool :=
  let v := viewer e fill A k active x.1 x.2.1
  prepare x.1 (Path.output v x.2.2)

theorem hk_steps (queries : Game.QueryBound A (q+1)) (b : Bool)
    (x : Choice (Branch (q := q) P n)) : (runHK e fill A k active b x).steps ≤ steps q :=
  prepare_steps x.1 <| Path.hkr_steps (viewer_bound e fill A k active x.1 x.2.1 queries)
    (width_le x.1) b x.2.2

theorem se_steps (queries : Game.QueryBound A (q+1)) (b : Bool)
    (x : Choice (Branch (q := q) P n)) : (runSE e fill A k active b x).steps ≤ steps q :=
  prepare_steps x.1 <| Path.cpa_run_steps (viewer_bound e fill A k active x.1 x.2.1 queries)
    (width_le x.1) b x.2.2

theorem output_steps (queries : Game.QueryBound A (q+1))
    (x : Choice (Terminal (q := q) P n)) : (runOutput e fill A k active x).steps ≤ steps q :=
  prepare_steps x.1 <| Path.output_steps (viewer_bound e fill A k active x.1 x.2.1 queries)
    (width_le x.1) x.2.2

structure Within (unit bound : Nat) : Prop where
  hk : ∀ b (x : Choice (Branch (q := q) P n)),
    (runHK e fill A k active b x).steps * unit ≤ bound
  se : ∀ b (x : Choice (Branch (q := q) P n)),
    (runSE e fill A k active b x).steps * unit ≤ bound
  root : ∀ x : Choice (Terminal (q := q) P n),
    (runOutput e fill A k active x).steps * unit ≤ bound

theorem within (queries : Game.QueryBound A (q+1)) (unit : Nat) :
    Within e fill A k active unit (steps q * unit) :=
  ⟨fun _ _ ↦ Nat.mul_le_mul_right _ (hk_steps e fill A k active queries _ _),
   fun _ _ ↦ Nat.mul_le_mul_right _ (se_steps e fill A k active queries _ _),
   fun _ ↦ Nat.mul_le_mul_right _ (output_steps e fill A k active queries _)⟩

theorem uniform_time {q unit : Nat → Nat} (hq : PolyBound q) (hu : PolyBound unit) :
    ∃ bound, PolyBound bound ∧ ∀ z {P : Suite} {n : Nat} (e : P.SK ↪ Bits n) fill
      (A : Game.Player Bool (Pair.Response P n)) k (active : Active (q z)),
        Game.QueryBound A (q z + 1) → Within e fill A k active (unit z) (bound z) :=
  ⟨_, (steps_poly hq).mul hu, fun z _ _ e fill A k active qry ↦
    within e fill A k active qry (unit z)⟩

end Proofs.BeeKEM.Security.Cost.Repeat.Open
