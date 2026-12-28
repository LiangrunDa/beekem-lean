module

public import Proofs.BeeKEM.Security.LiveFlexEndLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.FlexEnd

open MeasureTheory IdealSecret

variable {U T : Type} {P : Suite} {n q h : Nat}

def toIndex (hh : 0 < h) (enc : P.DK → Bits n) (i : Slot q)
    (other : Public.Root U P → Bits n) (a : Cells P q h) (p : Public.Root U P) : Bits n :=
  if Repeated.slot q p.op ≤ i then value hh enc a p else other p

namespace At

variable (hh : 0 < h) (pad : Bits n) (enc : P.DK → Bits n)
    (i : Slot q) (other : Public.Root U P → Bits n)

def cut (b : Bool) := if b then i.val else i.val + 1

def play (b : Bool) (s : Public.Program U P n T) (w : World P n q h) : T :=
  (s.fill (toIndex hh enc i other w.1)).eval
    (ReadTree.cut (cut i b) (Position.extend w.2 pad))

def key (b : Bool) (p : Public.Root U P) (w : World P n q h) : Bits n :=
  if p.op - 1 < cut i b then w.2 (coord (Repeated.slot q p.op))
  else toIndex hh enc i other w.1 p

theorem ask (b : Bool) (p : Public.Root U P) (j : Nat)
    (go : Bits n → Public.Program U P n T) (w : World P n q h) (le : p.op ≤ q+1) :
    play hh pad enc i other b (.ask p j go) w =
      play hh pad enc i other b (go (key hh enc i other b p w)) w := by
  have lt : p.op - 1 ∈ Finset.range (q+1) := Finset.mem_range.mpr (by omega)
  have eq : coord (Repeated.slot q p.op) = ⟨p.op - 1, lt⟩ :=
    Subtype.ext (Repeated.slot_val le)
  simp only [play, Public.Program.fill, ReadTree.eval, ReadTree.cut, key,
    Position.extend, eq, dite_eq_left lt]

theorem reveal (b : Bool) (p : Public.Root U P)
    (go : Bits n → Public.Program U P n T) (w : World P n q h) :
    play hh pad enc i other b (.reveal p go) w =
      play hh pad enc i other b (go (toIndex hh enc i other w.1 p)) w := rfl

variable (w : World P n q h) (r : Row P n h) {p : Public.Root U P}

theorem value_off (le : p.op ≤ q+1) (ne : p.op - 1 ≠ i.val) :
    toIndex hh enc i other (replace i w r).1 p = toIndex hh enc i other w.1 p := by
  rw [toIndex, toIndex, (off hh enc w i r p le ne).1]

theorem key_off (b : Bool) (le : p.op ≤ q+1) (ne : p.op - 1 ≠ i.val) :
    key hh enc i other b p (replace i w r) = key hh enc i other true p w := by
  have eq : p.op - 1 < cut i b ↔ p.op - 1 < cut i true := by
    cases b <;> simp only [cut, Bool.false_eq_true, ↓reduceIte]
    omega
  simp only [key, eq, (off hh enc w i r p le ne).2, value_off hh enc i other w r le ne]

theorem value_on (le : p.op ≤ q+1) (hit : p.op - 1 = i.val) :
    toIndex hh enc i other (replace i w r).1 p = enc (r.1 (level hh p)) := by
  have eq : Repeated.slot q p.op = i := Fin.ext ((Repeated.slot_val le).trans hit)
  simp [toIndex, value, replace, eq]

theorem key_on (b : Bool) (le : p.op ≤ q+1) (hit : p.op - 1 = i.val) :
    key hh enc i other b p (replace i w r) =
      if b then enc (r.1 (level hh p)) else r.2 := by
  have eq : Repeated.slot q p.op = i := Fin.ext ((Repeated.slot_val le).trans hit)
  rw [key, value_on hh enc i other w r le hit]
  cases b <;> simp [hit, cut, replace, eq]

variable {s : Public.Program U P n T} {free : Nat → Prop}

theorem spent (b : Bool) (once : (s.fill (fun _ ↦ pad)).Once free)
    (limit : s.All (fun p ↦ p.op ≤ q+1)) (used : ¬free i.val) :
    play hh pad enc i other b s (replace i w r) = play hh pad enc i other true s w := by
  induction s generalizing free with
  | stop => rfl
  | reveal p go ih =>
    have ne : p.op - 1 ≠ i.val := fun e ↦ used (e ▸ once.1)
    rw [reveal, reveal, value_off hh enc i other w r limit.1 ne]
    exact ih _ (once.2 _) (limit.2 _) (fun a ↦ used a.1)
  | ask p j go ih =>
    have ne : p.op - 1 ≠ i.val := fun e ↦ used (e ▸ once.1)
    rw [ask hh pad enc i other b p j go _ limit.1, ask hh pad enc i other true p j go w limit.1,
      key_off hh enc i other w r b limit.1 ne]
    exact ih _ (once.2 _) (limit.2 _) (fun a ↦ used a.1)

end At

variable [MeasurableSpace P.DK] (S : Measure P.DK) [IsProbabilityMeasure S]
    (hh : 0 < h) (pad : Bits n) (enc : P.DK → Bits n)
    (preserve : MeasurePreserving enc S (uniform n)) (test : T → Prop)
    (i : Slot q) (other : Public.Root U P → Bits n)

namespace At

variable (w : World P n q h) {s : Public.Program U P n T} {free : Nat → Prop}

include preserve

theorem ask_here {p : Public.Root U P} {j : Nat} {go : Bits n → Public.Program U P n T}
    (once : ((Public.Program.ask p j go).fill (fun _ ↦ pad)).Once free)
    (limit : (Public.Program.ask p j go).All (fun p ↦ p.op ≤ q+1))
    (hit : p.op - 1 = i.val) (b : Bool) :
    rowLaw S n h {r | test (play hh pad enc i other b (.ask p j go) (replace i w r))} =
      uniform n {z | test (play hh pad enc i other true (go z) w)} := by
  rw [← (read_preserving S hh enc preserve b p).measure_preimage
    (Set.to_countable _).measurableSet.nullMeasurableSet]
  apply congrArg _
  ext r
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  rw [ask hh pad enc i other b p j go _ limit.1, key_on hh enc i other w r b limit.1 hit]
  exact iff_of_eq (congrArg test (spent hh pad enc i other w r b (once.2 _) (limit.2 _)
    (fun h ↦ h.2 hit.symm)))

theorem conditional (once : (s.fill (fun _ ↦ pad)).Once free)
    (limit : s.All (fun p ↦ p.op ≤ q+1)) :
    rowLaw S n h {r | test (play hh pad enc i other true s (replace i w r))} =
      rowLaw S n h {r | test (play hh pad enc i other false s (replace i w r))} := by
  induction s generalizing free with
  | stop => rfl
  | reveal p go ih =>
    by_cases hit : p.op - 1 = i.val
    · apply congrArg _
      ext r
      have used : ¬ (free i.val ∧ i.val ≠ p.op - 1) := fun a ↦ a.2 hit.symm
      simp only [Set.mem_ofPred_eq, reveal]
      rw [spent hh pad enc i other w r true (once.2 _) (limit.2 _) used,
        spent hh pad enc i other w r false (once.2 _) (limit.2 _) used]
    · simp only [reveal, value_off hh enc i other w _ limit.1 hit]
      exact ih _ (once.2 _) (limit.2 _)
  | ask p j go ih =>
    by_cases hit : p.op - 1 = i.val
    · rw [ask_here S hh pad enc preserve test i other w once limit hit true,
        ask_here S hh pad enc preserve test i other w once limit hit false]
    · simp only [ask hh pad enc i other _ p j go _ limit.1,
        key_off hh enc i other w _ _ limit.1 hit]
      exact ih _ (once.2 _) (limit.2 _)

end At

variable [Countable P.DK] [MeasurableSingletonClass P.DK]
    {s : Public.Program U P n T} {free : Nat → Prop}

include preserve

theorem position_measure (once : (s.fill (fun _ ↦ pad)).Once free)
    (limit : s.All (fun p ↦ p.op ≤ q+1)) :
    worlds S n q h {w | test (At.play hh pad enc i other true s w)} =
      worlds S n q h {w | test (At.play hh pad enc i other false s w)} := by
  have move := replace_preserving S n h i
  rw [← move.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet,
    ← move.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet,
    Measure.prod_apply (Set.to_countable _).measurableSet,
    Measure.prod_apply (Set.to_countable _).measurableSet]
  exact lintegral_congr_ae (ae_of_all _ fun w ↦
    At.conditional S hh pad enc preserve test i other w once limit)

theorem position (once : (s.fill (fun _ ↦ pad)).Once free)
    (limit : s.All (fun p ↦ p.op ≤ q+1)) :
    ((cells (P := P) S q h).prod (Position.block (uniform n) (q+1))).real
      {w | test ((s.fill (toIndex hh enc i other w.1)).eval
        (ReadTree.cut i.val (Position.extend w.2 pad)))} =
    ((cells (P := P) S q h).prod (Position.block (uniform n) (q+1))).real
      {w | test ((s.fill (toIndex hh enc i other w.1)).eval
        (ReadTree.cut (i.val+1) (Position.extend w.2 pad)))} :=
  congrArg ENNReal.toReal (position_measure S hh pad enc preserve test i other once limit)

end Proofs.BeeKEM.Security.Live.Wide.FlexEnd
