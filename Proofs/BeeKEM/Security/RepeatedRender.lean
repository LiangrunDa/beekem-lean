module

public import Proofs.BeeKEM.Security.RepeatedOther
public import Proofs.BeeKEM.Security.LiveAuthor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n q : Nat}

def machine (u : Bool) (i : Slot q) (side : Draw P q) (vs : Fin 2 → Version P) :
    Public.Inputs Bool P where
  initial a := readKeys u i side vs a 0
  patch a m t := simulate side u i vs a (slot q m) ((t.key (!a)).getD (vs 0).focus)
  compromise _ _ := []

def other (e : P.SK ↪ Bits n) (i : Slot q) (side : Draw P q)
    (p : Public.Root Bool P) (_ : p.op - 1 ≠ i.val) : Bits n :=
  e ((book side p.author).2 (slot q p.op)).1.2.2

def render (e : P.SK ↪ Bits n) (u : Bool) (i : Slot q) (side : Draw P q)
    (vs : Fin 2 → Version P) (t : Position.Prefix (Bits n) (i.val+1)) :
    Render Bool P n (i.val+1) :=
  ⟨i.val, t, machine u i side vs, other e i side⟩

def replay (e : P.SK ↪ Bits n) (u : Bool) (i : Slot q) (fill : P.SK)
    (A : Game.Player Bool (Pair.Response P n)) (k : Nat) :
    Replay P (Side (Draw P q) n (i.val+1)) (Transcript Bool) n 2 where
  encode := e
  fill := fill
  recover z _ _ vs :=
    let s := render e u i z.1 vs z.2
    let p := (s.machine.tree A k).locate i.val (other e i z.1) (Position.extend z.2 (e fill))
    if p.map Public.Root.author = some u then s.resume k A (e fill) else none
  check := verdict k

variable {K : Keys P} {u : Bool} {i : Slot q} {x : Sample P i}
    {e : P.SK ↪ Bits n} {A : Game.Player Bool (Pair.Response P n)} {k : Nat}

theorem machine_initial (K : Keys P) (e : P.SK ↪ Bits n) (u : Bool) (x : Sample P i) :
    ((generate q K e).publicInputs (overlay K u i x)).initial =
      (machine u i x.1.2 (shown i x)).initial :=
  funext fun a ↦ (congrFun (read_eq K u x a) 0).symm

theorem machine_patch (v : Valid K (overlay K u i x)) (e : P.SK ↪ Bits n)
    (p : Public.Root Bool P) (ok : Root (overlay K u i x) p) :
    ((generate q K e).publicInputs (overlay K u i x)).patch p.author p.op p.tree =
      (machine u i x.1.2 (shown i x)).patch p.author p.op p.tree := by
  obtain ⟨_, _, shape, peer, eq, mem⟩ := ok
  rw [actual_packet v shape eq]
  simp only [machine, eq, Option.getD_some]
  exact (simulate_eq v mem).symm

theorem other_eq (v : Valid K (overlay K u i x)) (e : P.SK ↪ Bits n)
    (p : Public.Root Bool P) (ok : Root (overlay K u i x) p) (ne : p.op - 1 ≠ i.val) :
    (generate q K e).rootOutput (overlay K u i x) p = other e i x.1.2 p ne := by
  have away : ¬ (p.author = u ∧ slot q p.op = i) :=
    fun h ↦ ne ((slot_val ok.2.1).symm.trans (congrArg Fin.val h.2))
  exact (actual_key v ok.2.2.1 e p.author p.op).trans
    (congrArg (fun r : Row P (slot q p.op) ↦ e r.1.2.2) (other_row K u x away))

theorem selected_key (v : Valid K (overlay K u i x)) (e : P.SK ↪ Bits n)
    (p : Public.Root Bool P) (ok : Root (overlay K u i x) p) (a : p.author = u)
    (m : p.op - 1 = i.val) :
    (generate q K e).rootOutput (overlay K u i x) p = e x.1.1.2.2 := by
  have same : slot q p.op = i := Fin.ext ((slot_val ok.2.1).trans m)
  refine (actual_key v ok.2.2.1 e p.author p.op).trans ?_
  generalize slot q p.op = j at same ⊢
  subst j
  simp only [a, self_book, refreshSelf, Function.update_self]

end Proofs.BeeKEM.Security.Live.Repeated
