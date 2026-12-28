module

public import Proofs.BeeKEM.Security.SelectLevelsLeafProofBase

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound scanBound scan_poly)
open Neighborhood (Coord value)
open TracePlan (required Contains)
open BoundedProfile (restrict without)
open AncestorCheck (Token Candidate clash linked age)
open Levels.Retention (level)

variable {t : Transcript (User m)} {i j : Slot q} {c : Coord m q}
    {hh : 0 < h} {k d r l v : Nat} {M N : Profile m q} {B : Profile m q}
    {a : Address m q h} {x : User m} {s : View} {u : Option (Slot q)}

open BoundedProfile (exceptInit exceptRow check reads_check check_steps askFee unitFee recoverFee)
variable {F : Grow.Checks m q}

def ask (F : Grow.Checks m q) (a : Address m q h) (B : Profile m q) : Tick Bool :=
  let opt := Grow.fill (BoundedProfile.check F B) h (q+1)
  ⟨opt.value.mark a,opt.steps+3⟩

theorem ask_iff (run : Replay.RealLog q hh k t) (ok : Grow.Reads (Evidence.byLog q h 0 t) F)
    (a : Address m q h) (B : Profile m q) :
    (ask F a B).value = true ↔ Contains B (base t a) := by
  simp only [ask,Grow.fill_value (reads_check ok B)]
  exact restrict_iff run a B

def initial (F : Grow.Checks m q) (a : Address m q h) (x : User m) : Tick Bool :=
  let pass := ask F a (exceptInit q h x)
  ⟨!pass.value,pass.steps + (m+q+8)⟩

def row (F : Grow.Checks m q) (a : Address m q h) (j : Slot q) : Nat → Tick Bool
  | 0 => ⟨true,1⟩
  | d+1 =>
    let pass := ask F a (exceptRow m h j d)
    ⟨!pass.value,pass.steps + (m+q+8)⟩

def recover (F : Grow.Checks m q) (a : Address m q h) : Tick (Profile m q) :=
  let ini := Cost.Path.table (initial F a)
  let rows := Cost.Path.table fun j ↦ Grow.best (row F a j) h
  ⟨⟨ini.value,rows.value⟩,ini.steps + rows.steps + 1⟩

variable (run : Replay.RealLog q hh k t) (ok : Grow.Reads (Evidence.byLog q h 0 t) F)
include run ok

theorem initial_value (a : Address m q h) (x : User m) :
    (initial F a x).value = (base t a).initial x := by
  have eq : (ask F a (exceptInit q h x)).value = true ↔ (base t a).initial x = false :=
    (ask_iff run ok a _).trans (without_iff t a (.inl x))
  apply Bool.eq_iff_iff.mpr
  simp only [initial,Bool.not_eq_true',← Bool.not_eq_true,eq,not_not]

theorem row_iff (a : Address m q h) (j : Slot q) (d : Nat) :
    (row F a j d).value = true ↔ d ≤ (base t a).keep j := by
  cases d with
  | zero => simp [row]
  | succ d =>
    have bound : Contains (exceptRow m h j d) (base t a) ↔ (base t a).keep j ≤ d := by
      constructor
      · intro sub
        simpa only [exceptRow,ite_true] using sub.2 j
      intro le
      refine ⟨fun _ _ ↦ rfl,fun u ↦ ?_⟩
      by_cases eq : u = j
      · subst u
        simpa only [exceptRow,ite_true] using le
      have cap : (base t a).keep u ≤ h := TracePlan.cap _ _
      simpa only [exceptRow,ite_eq_right eq] using cap
    change (!(ask F a (exceptRow m h j d)).value) = true ↔ _
    rw [Bool.not_eq_true',← Bool.not_eq_true,ask_iff run ok,bound,not_le]
    rfl

theorem recover_value (a : Address m q h) : (recover F a).value = base t a := by
  have rows : (fun j ↦ (Grow.best (row F a j) h).value) = (base t a).keep := by
    funext j
    have best := Grow.best_spec (row F a j) rfl h
    have on := row_iff run ok a j
    exact le_antisymm ((on _).mp best.2.1)
      (best.2.2 _ (TracePlan.cap _ j) ((on _).mpr le_rfl))
  simp only [recover,Cost.Path.table_value]
  rw [funext (initial_value run ok a),rows]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof
