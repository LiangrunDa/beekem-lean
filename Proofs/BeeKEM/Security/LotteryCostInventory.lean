module

public import Proofs.BeeKEM.Security.LotteryCostProtocol

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit.Honest

open IdealSecret
open Live.Wave (Authentic Verified Issued)

variable {U : Type} {P : Suite} {m n q h k : Nat}

theorem archived [DecidableEq U] {N : Network U P} {all s : View}
    {issued : Nat → P.PK → Prop} (log : LevelLog N all issued) (sub : s ⊆ all)
    (u : U) {p : P.PK} (mem : p ∈ N.archive s u (.last k)) :
    issued 0 p := by
  obtain ⟨j, kept, id⟩ := List.mem_filterMap.mp mem
  have ok : j ∈ N.issued s u := (Finset.mem_sort _).mp (List.mem_of_mem_take kept)
  cases j with
  | zero =>
    rw [Network.personal] at id
    split at id
    · exact Option.some.inj id ▸ log.initial
    · contradiction
  | succ j =>
    have hj : j ∈ all := sub (issued_succ_iff.mp ok).1
    cases msg : N.msg j with
    | remove =>
      simp [Network.personal, msg, Message.fresh] at id
    | add a z =>
      simp [Network.personal, msg, Message.fresh] at id
      exact id.2 ▸ log.add j hj a z msg
    | update a t ds =>
      simp [Network.personal, msg, Message.fresh] at id
      exact id.2 ▸ (log.update j hj a t ds msg).1.1

def unmasked (m q : Nat) : Mask m q := ⟨fun _ ↦ false, fun _ ↦ false⟩

def inventory (x : Draw P m q h) : Book P := book (unmasked m q) x

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (x : Draw P m q h)

theorem listed {s : View} {p : P.PK}
    (src : Issued (generate m q h hh K e) x s 0 p) :
    known (inventory x) p = true := by
  apply recognizes
  rcases src with ⟨u, rfl⟩ | ⟨u,j,_,_,rfl⟩
  · exact ⟨init u, rfl, rfl⟩
  · refine ⟨focus (Repeated.slot q j) ⟨0,hh⟩, rfl, ?_⟩
    simp only [generate, tape, dite_eq_left hh]

theorem retained {s : Option (Public.Group (User m) P)}
    (ok : Verified ((generate m q h hh K e).publicInputs x) s) (u : User m)
    (p : P.PK) (mem : p ∈ ((generate m q h hh K e).publicInputs x).retained s k u) :
    known (inventory x) p = true := by
  let D := generate m q h hh K e
  have pending (ha : p ∈ [D.initial x u].take k) : known (inventory x) p = true := by
    exact listed hh K e x (s := ∅) (.inl ⟨u, List.mem_singleton.mp (List.mem_of_mem_take ha)⟩)
  cases s with
  | none => exact pending mem
  | some g =>
    rw [Public.Inputs.retained] at mem
    dsimp only at mem
    split at mem
    · exact pending mem
    · exact listed hh K e x (archived (ok g rfl).levels (g.sub u) u mem)

theorem follows {s : Public.State (User m) P} {a : Strategy (User m) (Archive.Response (User m) P n)}
    {roots : Public.Root (User m) P → Prop}
    (ok : Verified ((generate m q h hh K e).publicInputs x) s.1)
    (prior : ((generate m q h hh K e).publicInputs x).FollowsOpen k roots (fun _ _ ↦ True) s a) :
    ((generate m q h hh K e).publicInputs x).FollowsOpen k roots
      (fun _ p ↦ known (inventory x) p = true) s a := by
  induction a generalizing s with
  | stop => trivial
  | ask req next ih =>
    refine ⟨?_, fun y ↦ ih y (ok.step k req) (prior.2 y)⟩
    cases req with
    | compromise u => exact retained hh K e x ok u
    | _ => exact prior.1

theorem available {A : Player P n m} {roots : Public.Root (User m) P → Prop}
    (prior : ((generate m q h hh K e).publicInputs x).OpenMulti k A roots (fun _ _ ↦ True)) :
    ((generate m q h hh K e).publicInputs x).OpenMulti k A roots
      (fun _ p ↦ known (inventory x) p = true) :=
  follows hh K e x (s := (none, ∅)) (fun _ eq ↦ nomatch eq) prior

def inputs (hh : 0 < h) (fill : P.SK) (x : Draw P m q h) : Public.Inputs (User m) P :=
  expose fill (inventory x) (Plain.clip q h (Wide.stage hh fill x 0))

variable (fill : P.SK) (k : Nat) (A : Player P n m) (v : Valid K x)
    (queries : Game.QueryBound A (q+1)) (room : Nat.clog 2 (q+2) < h)

include v queries room in
theorem tree_eq :
    ((generate m q h hh K e).publicInputs x).tree A k = (inputs hh fill x).tree A k := by
  have all := available hh K e x (Plain.positive (open_range hh K e x k queries room))
  refine all.tree_eq rfl ?_ (agrees (unmasked m q) hh fill v e _)
  intro p ok
  have good : 0 < p.op ∧ p.op ≤ q+1 ∧ p.tree.depth < h :=
    ⟨ok.2, ok.1.2.2.1, ok.1.2.1⟩
  have eq := (Varying.patch_eq hh fill p.author p.op p.tree v ok.1.1 ok.1.2.1.le ok.1.2.2.2).symm
  simp only [inputs, expose, Plain.clip, Plain.width, ite_eq_left good]
  exact eq

include v queries room in
theorem view_eq (g : MapKey P n) (pad : Bits n) {f : Transform (Draw P m q h) n}
    (go : Matches g e f) :
    (generate m q h hh K e).derivedView f (fun _ ↦ A) k x =
      ((inputs hh fill x).tree A k).fill (Plain.read hh pad (Select.raw g x)) := by
  have all := Plain.positive (open_range hh K e x k queries room)
  rw [← tree_eq hh K e x fill k A v queries room]
  apply all.tree_roots.fill_eq
  intro p ok
  have good : 0 < p.op ∧ p.op ≤ q+1 := ⟨ok.2, ok.1.2.2.1⟩
  rw [Plain.root_eq hh e pad v p ok.1.2.1 good, Plain.read, ite_eq_left good, Plain.read,
    ite_eq_left good, Plain.raw, go]
  rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit.Honest
