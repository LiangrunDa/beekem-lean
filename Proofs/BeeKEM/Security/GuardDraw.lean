module

public import Proofs.BeeKEM.Security.RepeatedOpen

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated.Guard

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n q : Nat}

variable {i : Slot q}

def pool (u : Bool) (r : Earlier i) (x : Sample P i) : Earlier i → P.PK :=
  Function.update (peers x.1.2 u i) r ((x.2 0).1.2 r)

def adjusted (u : Bool) (r : Earlier i) (x : Sample P i) : Sample P i :=
  (x.1, Function.update x.2 0 (((x.2 0).1.1, pool u r x), (x.2 0).2))

abbrev world (K : Keys P) (u : Bool) (r : Earlier i) (x : Sample P i) :=
  overlay K u i (adjusted u r x)

def peer (r : Earlier i) (z : Book P q × (Earlier i → Batch.Pair P)) : Book P q :=
  (Function.update z.1.1 (early i r) (z.2 r), z.1.2)

def renew (u : Bool) (r : Earlier i) (z : Draw P q × Fresh P i) : Draw P q :=
  swapIf u (refreshSelf i (book z.1 u, z.2.1), peer r (book z.1 (!u), z.2.2))

variable (u : Bool) (r : Earlier i) (x : Sample P i)

theorem first_layer :
    (adjusted u r x).2 0 = (((x.2 0).1.1, pool u r x), (x.2 0).2) :=
  by simp [adjusted]

theorem last_layer : (adjusted u r x).2 1 = x.2 1 :=
  by simp [adjusted]

theorem pool_eq (K : Keys P) :
    peers (world K u r x) u i = pool u r x := by
  rw [world, peer_table, first_layer]

theorem peer_eq {K : Keys P} (v : Valid K x.1.2) :
    peer r (book x.1.2 (!u), fun j ↦ restore K ((x.2 0).1.2 j)) =
      refreshPeer i (book x.1.2 (!u), fun j ↦ restore K (pool u r x j)) := by
  refine Prod.ext (funext fun j ↦ ?_) rfl
  simp only [peer, refreshPeer, Batch.Pool.replaceHead]
  by_cases lt : j.val < i.val+1
  · rw [dite_eq_left lt]
    by_cases eq : j = early i r
    · subst j
      simp [pool, early]
    · have ne : (⟨j.val, lt⟩ : Earlier i) ≠ r := by
        intro h
        exact eq (Fin.ext (congrArg (fun s : Earlier i ↦ s.val) h))
      rw [Function.update_of_ne eq, pool, Function.update_of_ne ne]
      exact Prod.ext rfl ((v (!u)).1 j).symm
  · have ne : j ≠ early i r := fun h ↦ lt (h.symm ▸ r.isLt)
    rw [dite_eq_right lt, Function.update_of_ne ne]

theorem world_eq {K : Keys P} (v : Valid K x.1.2) :
    renew u r (splitAt K i x) = world K u r x := by
  simp only [world, overlay, renew, refresh, splitAt, first_layer, last_layer]
  rw [peer_eq u r x v]
  rfl

end Proofs.BeeKEM.Security.Live.Repeated.Guard
