module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSpanKey
public import Proofs.BeeKEM.Security.SelectLevelsFoldStampAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace TracePlan

open Neighborhood (Coord)
open Origin

variable {v : BeeKEM.Sample (User m) P} {t : Transcript (User m)}
    {hh : 0 < h} {x : Draw P m q h} {b u : User m} {τ : Tape P}
    {c j l d e : Nat} {i : Slot q} {p r : P.PK} {a : Coord m q}

theorem stem (hj : j ∈ v.seen) (up : v.ops j = .update b τ)
    (le : d ≤ (v.net.materialize (v.net.dag.past j)).depth) :
    Ancestor v.net v.ops v.seen (.person b (j+1))
      (pathSlot b j (v.net.materialize (v.net.dag.past j)).depth d) := by
  induction d with
  | zero => exact .refl
  | succ d ih =>
    exact (ih (Nat.le_of_succ_le le)).tail ⟨j,hj,b,τ,up,d,le,rfl,.inl rfl⟩

theorem branch (z : IssuedAt v.net v.ops v.seen p (.layer j d)) :
    Ancestor v.net v.ops v.seen (.layer j d) (.layer j 0) := by
  obtain ⟨b,τ,up,lt,_⟩ := z.2.issuer v.honest z.1
  have path := Ancestor.focus v.honest z.1 up
    (Nat.sub_le (v.net.materialize (v.net.dag.past j)).depth d)
  rwa [pathSlot,ite_eq_right (Nat.sub_pos_of_lt lt).ne',Nat.sub_sub_self lt.le] at path

variable (alloc : Allocated hh x v) (inj : Function.Injective (table x))
include alloc inj

theorem version_after (src : IssuedAt v.net v.ops v.seen p (.layer j d))
    (dst : IssuedAt v.net v.ops v.seen r (.layer l e))
    (route : Security.Route (broadcasts v.net v.seen) p r) :
    j ∈ v.net.dag.atEvent l := by
  obtain ⟨_,one,path⟩ := route_lift alloc inj route dst
  obtain rfl := layer_unique alloc inj src one
  obtain ⟨b,τ,up,_⟩ := dst.2.issuer v.honest dst.1
  exact (Ancestor.expand (path.trans (branch dst)) v.closed v.honest dst.1 up).1

theorem begins_version (src : IssuedAt v.net v.ops v.seen p (.layer j d))
    (up : v.ops j = .update b τ) : Begins v.net v.seen b (τ.key 0) p := by
  obtain ⟨b',τ',now,lt,_⟩ := src.2.issuer v.honest src.1
  obtain ⟨rfl,rfl⟩ := Action.update.inj (now.symm.trans up)
  have path := stem src.1 up (Nat.sub_le (v.net.materialize (v.net.dag.past j)).depth d)
  rw [pathSlot,ite_eq_right (Nat.sub_pos_of_lt lt).ne',Nat.sub_sub_self lt.le] at path
  obtain ⟨r,own,route⟩ := path.route v.closed v.honest src
  have base : IssuedAt v.net v.ops v.seen (τ'.key 0) (.person b' (j+1)) :=
    issued_pathSlot v.honest src.1 up (Nat.zero_le _)
  obtain rfl := own.value base
  refine ⟨route,?_⟩
  intro l hl u m ds sent z hz eq
  have mem : z ∈ (v.net.msg l).versions := by rwa [sent,Message.versions]
  obtain ⟨e,atE⟩ := List.mem_iff_getElem?.mp mem
  have other : IssuedAt v.net v.ops v.seen p (.layer l e) := ⟨hl,z,atE,eq⟩
  obtain ⟨rfl,_⟩ := Security.Slot.layer.inj (layer_unique alloc inj src other)
  rw [(v.honest _ src.1).2,up,Action.send] at sent
  obtain ⟨rfl,rfl,_⟩ := Message.update.inj sent
  exact ⟨rfl,(Tree.plan_personal ..).symm⟩

end TracePlan

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
