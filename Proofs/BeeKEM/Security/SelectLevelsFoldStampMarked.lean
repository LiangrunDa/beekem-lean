module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStampAlerts

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace TracePlan

open Neighborhood (Coord)
open Origin

variable {i : Slot q} {t : Transcript (User m)} {v : BeeKEM.Sample (User m) P}
    {hh : 0 < h} {a : Coord m q} {x : Draw P m q h} {u b : User m} {τ : Tape P}
    {p : P.PK} {j : Nat}

def Link (i : Slot q) (t : Transcript (User m)) (j : Slot q) (a : Coord m q) : Prop :=
  ∃ b, Alert i t (j.val+1) b ∧ atSend q t (j.val+1,b) = a

theorem Link.flagged {l : Slot q} (edge : Link i t l a) (miss : a ∉ roster i t) :
    a ∈ flagged i t := by
  obtain ⟨b,check,eq⟩ := edge
  exact mem_flagged.mpr ⟨miss,l.val+1,b,check,eq⟩

theorem reaches_two {z : Version P} (mem : i.val+1 ∈ v.seen)
    (alloc : Allocated hh x v) (inj : Function.Injective (table x))
    (sent : v.ops (i.val+1) = .update u τ)
    (hj : j ∈ v.seen) (hz : z ∈ (v.net.msg j).versions)
    (route : Security.Route (broadcasts v.net v.seen) z.pk
      (τ.key (v.net.materialize (v.net.dag.past (i.val+1))).depth)) :
    1 < (Lineage.plan q hh v (i.val+1)).keep (Repeated.slot q j) := by
  have out : IssuedAt v.net v.ops v.seen
      (τ.key (v.net.materialize (v.net.dag.past (i.val+1))).depth) (.layer (i.val+1) 0) :=
    ⟨mem,(head_layer mem v.honest sent).1⟩
  obtain ⟨s,src,path⟩ := route_lift alloc inj route out
  obtain ⟨d,found⟩ := List.mem_iff_getElem?.mp hz
  have actual : IssuedAt v.net v.ops v.seen z.pk (.layer j d) := ⟨hj,z,found,rfl⟩
  have eq := layer_unique alloc inj actual src
  subst s
  obtain ⟨b,σ,up,lt,_⟩ := actual.2.issuer v.honest hj
  let depth := (v.net.materialize (v.net.dag.past j)).depth
  have cap : depth-d < h := (Nat.sub_le _ _).trans_lt (alloc.row j hj b σ up).1
  have saved : Reserved hh v (i.val+1) (focus (Repeated.slot q j) ⟨depth-d,cap⟩) := by
    refine ⟨_,path,?_⟩
    simp only [place,dite_eq_left cap,depth]
  have high : depth-d < (Lineage.plan q hh v (i.val+1)).keep (Repeated.slot q j) :=
    of_decide_eq_true (Lineage.marks saved)
  exact lt_of_le_of_lt (Nat.sub_pos_of_lt lt) high

end TracePlan

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
