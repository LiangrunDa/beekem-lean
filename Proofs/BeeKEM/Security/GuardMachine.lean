module

public import Proofs.BeeKEM.Security.GuardPacket
public import Proofs.BeeKEM.Security.LiveGuardChoiceFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated.Guard

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n q : Nat}

variable {i j : Slot q}

def pick (u : Bool) (r : Earlier i) (side : Draw P q) (vs : Fin 2 → Version P)
    (p : Public.Root Bool P) : Bool :=
  let ps := prefixOf (P := P) (read u r side vs (!u)) i
  decide (p.author = u) &&
    match p.tree.key (!u) with
    | none => false
    | some pk =>
      if mem : pk ∈ List.ofFn ps then decide (Batch.Pool.first ps pk mem = r) else false

def simulate (side : Draw P q) (u : Bool) (r : Earlier i) (vs : Fin 2 → Version P)
    (a : Bool) (j : Slot q) (pk : P.PK) : Patch P :=
  let keys := read u r side vs
  let ps := prefixOf (P := P) (keys (!a)) j
  if a = u ∧ j = i then packetAt r vs
  else packet (keys a j.succ) ((book side a).2 j) ps pk
    (sessionKey side u i a j ps pk (keys a j.succ))

def machine (u : Bool) (r : Earlier i) (side : Draw P q) (vs : Fin 2 → Version P) :
    Public.Inputs Bool P where
  initial a := read u r side vs a 0
  patch a m t := simulate side u r vs a (slot q m) ((t.key (!a)).getD (vs 0).focus)
  compromise a ps := ps.map fun p ↦ (p, lookup side a p)

variable {K : Keys P} {u : Bool} {r : Earlier i} {x : Sample P i}

theorem pick_eq (v : Valid K x.1.2) :
    pick u r x.1.2 (shown i x) = choose (world K u r x) u i r := by
  funext p
  simp only [pick, at_pool u r x v, choose]
  rfl

theorem machine_initial (v : Valid K x.1.2) (e : P.SK ↪ Bits n) :
    ((generate q K e).publicInputs (world K u r x)).initial =
      (machine u r x.1.2 (shown i x)).initial :=
  funext fun a ↦ (congrFun (read_eq u r x v a) 0).symm

theorem machine_held (v : Valid K x.1.2) (e : P.SK ↪ Bits n) :
    ((generate q K e).publicInputs (world K u r x)).Agrees
      (machine u r x.1.2 (shown i x)) (fun a p ↦ give x.1.2 a p = true) := by
  intro a ps ok
  apply List.map_congr_left
  intro p mem
  exact congrArg (Prod.mk p) (lookup_eq v a (of_decide_eq_true (ok p mem))).symm

theorem simulate_other {a : Bool} {pk : P.PK} (v : Valid K (world K u r x))
    (side : Valid K x.1.2) (away : ¬ (a = u ∧ j = i))
    (mem : pk ∈ List.ofFn (peers (world K u r x) a j)) :
    simulate x.1.2 u r (shown i x) a j pk = (generated (world K u r x) a j pk).path := by
  simp only [simulate, read_eq u r x side, ite_eq_right away, ← show peers (world K u r x) a j =
    prefixOf (P := P) (key (world K u r x) (!a)) j from rfl]
  have sess := session_eq (x := adjusted u r x) v away mem
  have row := other_row K u (adjusted u r x) away
  change sessionKey x.1.2 _ _ _ _ (peers (world K u r x) a j) _ (key (world K u r x) a j.succ)
    = _ at sess
  change (book (world K u r x) a).2 j = (book x.1.2 a).2 j at row
  rw [sess, ← row]
  rfl

theorem machine_patch (v : Valid K (world K u r x)) (side : Valid K x.1.2) (e : P.SK ↪ Bits n)
    (p : Public.Root Bool P) (ok : Root (world K u r x) p)
    (sel : p.op = i.val + 1 → choose (world K u r x) u i r p = true) :
    ((generate q K e).publicInputs (world K u r x)).patch p.author p.op p.tree =
      (machine u r x.1.2 (shown i x)).patch p.author p.op p.tree := by
  obtain ⟨pos, lim, shape, pk, hp, mem⟩ := ok
  rw [actual_packet v shape hp]
  simp only [machine, hp, Option.getD_some]
  by_cases h : p.author = u ∧ slot q p.op = i
  · have n : p.op - 1 = i.val := (slot_val lim).symm.trans (congrArg Fin.val h.2)
    obtain ⟨auth, a, ha, member, eq⟩ := choose_iff.mp (sel (by omega))
    rw [auth] at hp
    obtain rfl := Option.some.inj (hp.symm.trans ha)
    rw [auth, h.2]
    simp only [simulate, and_self, ↓reduceIte]
    exact (packet_eq u r x K member eq).symm
  · exact (simulate_other v side h mem).symm

end Proofs.BeeKEM.Security.Live.Repeated.Guard
