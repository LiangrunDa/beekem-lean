module

public import Proofs.BeeKEM.Security.SelectLevelsCapacityGather

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Lineage

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Origin Finset

variable {x : Draw P m q h} {v : BeeKEM.Sample (User m) P} {hh : 0 < h}
    {u : User m} {τ : Tape P} {c j d : Nat} {a : Address m q h} {p : P.PK}
    {s t : Security.Slot (User m)}

def altitude : Address m q h → Nat
  | .inr (.inr (_,l)) => l.val
  | _ => 0

theorem altitude_of_place (eq : place q hh v.net s = some a) :
    altitude a = s.height v.net := by
  cases s with
  | person b idx =>
    obtain rfl := Option.some.inj eq
    cases Archive.entry v.net idx <;> rfl
  | spare i l =>
    rw [place] at eq
    split at eq
    · obtain rfl := Option.some.inj eq
      rfl
    contradiction
  | layer i l =>
    simp only [place] at eq
    split at eq
    · obtain rfl := Option.some.inj eq
      rfl
    contradiction

theorem Issued.update (given : Issued v (j+1) p) :
    ∃ c ∈ v.seen, ∃ u τ, v.ops c = .update u τ ∧
      j < (v.net.materialize (v.net.dag.past c)).depth ∧ p = τ.key (j+1) := by
  obtain ⟨s,src,eq⟩ := given
  cases s with
  | layer i d =>
    obtain ⟨u,τ,up,lt,key⟩ := src.2.issuer v.honest src.1
    rw [Security.Slot.height] at eq
    rw [eq] at key
    exact ⟨i,src.1,u,τ,up,by omega,key⟩
  | _ => contradiction

variable (ok : Allocated hh x v) (inj : Function.Injective (table x))

include ok inj

theorem same_place (one : IssuedAt v.net v.ops v.seen p s)
    (two : IssuedAt v.net v.ops v.seen p t) :
    place q hh v.net s = place q hh v.net t := by
  obtain ⟨_,fs,hs⟩ := ok.lookup one
  obtain ⟨_,ft,ht⟩ := ok.lookup two
  rw [fs,ft,inj (hs.trans ht.symm)]

theorem same_height (one : Issued v d p) (two : IssuedAt v.net v.ops v.seen p t) :
    t.height v.net = d := by
  obtain ⟨s,src,rfl⟩ := one
  obtain ⟨a,atS,_⟩ := ok.lookup src
  have atT := (same_place ok inj two src).trans atS
  exact (altitude_of_place atT).symm.trans (altitude_of_place atS)

theorem inputs (mem : c ∈ v.seen) (sent : v.ops c = .update u τ)
    (lt : j < (v.net.materialize (v.net.dag.past c)).depth)
    (dst : IssuedAt v.net v.ops v.seen (τ.key (j+1)) t)
    (edge : Dependency v.net v.ops v.seen s t) :
    IssuedAt v.net v.ops v.seen (τ.key j) s ∨
      ∃ r ∈ layerPeers (v.net.materialize (v.net.dag.past c)) u τ j,
        IssuedAt v.net v.ops v.seen r s := by
  obtain ⟨e,seen,b,σ,other,l,below,rfl,src⟩ := edge
  have eq := same_place ok inj dst (issued_pathSlot v.honest mem sent lt)
  rw [ok.path_place seen other below,ok.path_place mem sent lt] at eq
  obtain ⟨row,col⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Option.some.inj eq)))
  obtain rfl := ok.bound.same seen mem row
  have ix : l+1 = j+1 := congrArg Fin.val col
  obtain rfl := Nat.succ.inj ix
  obtain ⟨rfl,rfl⟩ := Action.update.inj (other.symm.trans sent)
  rcases src with rfl|⟨r,hp,origin,_⟩
  · exact .inl (issued_pathSlot v.honest seen other below.le)
  exact .inr ⟨r,hp,origin.issued v.closed seen other below⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Lineage
