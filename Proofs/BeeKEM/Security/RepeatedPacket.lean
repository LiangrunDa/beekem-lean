module

public import Proofs.BeeKEM.Security.RepeatedView

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n q : Nat}

variable {i : Slot q}

def upper (r : Row P i) : Trial P :=
  ⟨P.share (r.2.2.1.2 0) r.2.2.1.1.2, r.1.2.2, r.2.2.2 0⟩

def lower (r : Row P i) (pool : Earlier i → P.PK) (pk : P.PK) (dk : P.DK) : Trial P :=
  ⟨dk, r.2.2.1.1.2, Batch.Pool.byKey pool r.2.1 (r.2.2.2 0) pk⟩

def topBox (r : Row P i) : Version P :=
  ⟨r.1.2.1, r.2.2.1.1.1, [(r.2.2.1.2 0, P.enc (upper r).key (upper r).msg (upper r).coins)]⟩

def packet (leaf : P.PK) (r : Row P i) (pool : Earlier i → P.PK)
    (pk : P.PK) (dk : P.DK) : Patch P :=
  let c := lower r pool pk dk
  ⟨leaf, [topBox r, ⟨r.2.2.1.1.1, leaf, [(pk, P.enc c.key c.msg c.coins)]⟩]⟩

def generated (x : Draw P q) (u : Bool) (i : Slot q) (pk : P.PK) : Plan P :=
  let a := (book x u).1 i.succ
  let r := (book x u).2 i
  let pool := peers x u i
  let d := P.share pk a.2
  ⟨packet a.1 r pool pk d, [upper r, lower r pool pk d]⟩

variable {K : Keys P} {x : Draw P q} {u : Bool} {pk : P.PK} {t : Tree Bool P}

theorem plan_eq (v : Valid K x) (shape : Series.Shape t)
    (member : t.key (!u) = some pk) :
    t.plan K u (tape x u i) = generated x u i pk := by
  rw [Series.direct_plan shape member]
  have a := (v u).1 i.succ
  have r := (v u).2 i
  simp only [Series.freshPair, tape, key, a, r.1, r.2, Nat.one_ne_zero, Nat.reduceEqDiff,
    OfNat.ofNat_ne_zero, ↓reduceIte]
  rfl

theorem actual_packet (v : Valid K x) (shape : Series.Shape t)
    (member : t.key (!u) = some pk) (e : P.SK ↪ Bits n) (m : Nat) :
    ((generate q K e).publicInputs x).patch u m t = (generated x u (slot q m) pk).path :=
  congrArg Plan.path (plan_eq v shape member)

theorem actual_key (v : Valid K x) (shape : Series.Shape t)
    (e : P.SK ↪ Bits n) (u : Bool) (m : Nat) :
    (generate q K e).rootOutput x ⟨u, m, t⟩ = e ((book x u).2 (slot q m)).1.2.2 := by
  simp only [Data.rootOutput, generate, shape.depth]
  exact congrArg e ((v u).2 (slot q m)).1

end Proofs.BeeKEM.Security.Live.Repeated
