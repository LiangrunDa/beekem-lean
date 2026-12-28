module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPositionGoal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Survives

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single

variable {P : Suite} {n m q h : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {t r : Transcript (User m)} {i : Slot q} {hh : 0 < h}

open Cost (ViewBound scanBound scan_poly)
open Wide.Select.Meter (first_steps first_value)
open Storage (rows)
variable {N : Nat}

open Storage.Many (Follows)

namespace Position

open Phase (Weakens windowEntry windowEntry_weakens windowEntry_hit)

variable {p a c : Nat} {x : User m} {qs ys : List (Query (User m))}

theorem location (hit : Query.challenge x c a ∈ slice p j qs) :
    ∃ pre post, qs = pre ++ Query.challenge x c a :: post ∧ j + pre.length = p := by
  induction qs generalizing j with
  | nil => contradiction
  | cons y ys ih =>
    rw [slice,List.mem_cons,windowEntry_hit] at hit
    rcases hit with ⟨rfl,le,lt⟩|later
    · exact ⟨[],ys,rfl,Nat.le_antisymm (Nat.le_of_lt_succ lt) le⟩
    obtain ⟨pre,post,eq,found⟩ := ih later
    refine ⟨y :: pre,post,congrArg (y :: ·) eq,?_⟩
    rw [List.length_cons]
    omega

def norm (t : Transcript (User m)) : Transcript (User m) := ⟨t.dag,t.log,true,false⟩

theorem coordinates {b : Target.Choice m q} (one : Target.At b 0 t.log)
    (hit : Screen.Marked i.val (record p t)) :
    p = b.2.2.2.val ∧ i = b.2.2.1 ∧ record p t = norm t := by
  obtain ⟨x,c,ask⟩ := hit.1
  obtain ⟨pre,post,eq,num⟩ := location ask
  have both := one pre x c (i.val+1) post eq
  have index := num.symm.trans both.2.2.2
  refine ⟨index,Fin.ext (Nat.succ.inj both.2.2.1),?_⟩
  simp only [record,index,unchanged one,norm]

end Position

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Survives
