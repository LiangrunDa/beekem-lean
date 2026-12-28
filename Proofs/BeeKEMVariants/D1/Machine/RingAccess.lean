module

public import Proofs.BeeKEMVariants.D1.Machine.RingStore

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Ring

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Stage Birth

variable {Q M n k i j : ℕ} {q : Fin Q} {α β γ A : Type}
    (tr : Trace Q M α β γ A) {x : Fin M}

open IdealSecret PPT
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

def request (d : DAG) (event : ℕ → Variants.C1.Event (Fin M)) (s : View)
    (i : ℕ) (x : Fin M) (pos : ℕ → Option ℕ) : Option (ℕ × ℕ) :=
  if i ∈ s ∧ (event i).row.isSome then do
    let j ← latest event (s ∩ d.atEvent i) x
    let v ← pos j
    pure (j,v)
  else none

def Store.finish (k : ℕ) (s : Store M β) (x : Fin M) (encode : β → Word)
    (C : Local) (z : ℕ) (p : Open.Slice) (pick : Option (ℕ × ℕ)) :
    Option (Word × ℕ) × ℕ :=
  match pick with
  | none => (none,0)
  | some (j,v) =>
    let r := s.probe k x j
    (r.1.map (fun sk ↦ Open.receive C z p v ((sk.map encode).getD [])),r.2)

theorem Store.finish_cost (k : ℕ) (s : Store M β) (x : Fin M) (encode : β → Word)
    (C : Local) (z : ℕ) (p : Open.Slice) (pick : Option (ℕ × ℕ)) :
    (s.finish k x encode C z p pick).2 ≤ 3 := by
  cases pick with
  | none => exact Nat.zero_le _
  | some e => exact (s.probe_spec k x e.1).2

theorem Store.finish_eq (k : ℕ) (s : Store M β) (x : Fin M) (encode : β → Word)
    (C : Local) (z : ℕ) (d : DAG) (event : ℕ → Variants.C1.Event (Fin M))
    (seen : View) (i : ℕ) (pos : ℕ → Option ℕ) (p : Open.Slice) :
    (s.finish k x encode C z p (request d event seen i x pos)).1 =
    readWith C z d event seen i x pos p (encoded encode k (s.project x)) := by
  rw [request,readWith]
  split
  · cases hit : latest event (seen ∩ d.atEvent i) x with
    | none => rfl
    | some j =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      cases pos j with
      | none => rfl
      | some v =>
        simp only [Option.bind_some,Option.pure_def,finish,(s.probe_spec k x j).1,encoded]
        cases lookup k (s.project x) j <;> rfl
  rfl

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
    {m t r : ℕ → ℕ} (p : Frontier.Inputs S W m t r) {z : ℕ}

def Store.localRead (z k : ℕ) (s : Store M (P z).SK)
    (snap : Stage.Snapshot M (P z).PK (P z).SK (Bits (bits z))) (x : Fin M)
    (valid : Recover.Coherent snap x) (i : ℕ) :=
  let g := Recover.localHistory valid
  let pick := request g.dag g.event snap.seen i x (Recover.position g i)
  let slice := Recover.slice W z M
    (Recover.latestPacket (Recover.atMessages snap) (g.dag.atEvent i))
  s.finish k x (message S z) p.program z slice pick

theorem Store.localRead_eq (k : ℕ) (s : Store M (P z).SK)
    (w : Stage.Public Q M (P z).PK (Bits (bits z))) (i : ℕ) (x : Fin M) :
    let r := s.localRead p z k (w.snapshot x []) x (Recover.snapshot_coherent w x []) i
    r.1 = actual p z k (s.project x) w i x ∧ r.2 ≤ 3 := by
  dsimp only [localRead]
  exact ⟨s.finish_eq ..,s.finish_cost ..⟩

variable (run : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)

theorem machine_read (k : ℕ) (le : n ≤ Q) (i : ℕ) (x : Fin M) :
    let w := (run.step n).value.app.data
    let r := (machine run k n).localRead p z k (w.snapshot x []) x
      (Recover.snapshot_coherent w x []) i
    r.1 = Recover.actual p z k run.lane w i x ∧ r.2 ≤ 3 := by
  have spec := (machine run k n).localRead_eq p k (run.step n).value.app.data i x
  dsimp only at spec
  rw [projected run k le x,actual_eq p run k le] at spec
  exact spec

theorem machine_clamped (k : ℕ) (le : n ≤ Q) (i : ℕ) (x : Fin M) :
    let w := (run.step n).value.app.data
    let r := (machine run (min k Q) n).localRead p z (min k Q) (w.snapshot x []) x
      (Recover.snapshot_coherent w x []) i
    r.1 = Recover.actual p z k run.lane w i x ∧ r.2 ≤ 3 := by
  have spec :=
    (machine run (min k Q) n).localRead_eq p (min k Q) (run.step n).value.app.data i x
  dsimp only at spec
  rw [projected run _ le x,actual_clamp p run k le] at spec
  exact spec

theorem machine_windows (k : ℕ) (le : n ≤ Q)
    (mem : i ∈ (run.base n).state.hist.seen) (x : Fin M) :
    let w := (run.step n).value.app.data
    let r := (machine run (min k Q) n).localRead p z (min k Q) (w.snapshot x []) x
      (Recover.snapshot_coherent w x []) i
    r.1.isSome ↔ Recover.qualifies k (run.base n).state.hist i x := by
  dsimp only
  rw [(machine_clamped p run k le i x).1]
  exact D1Correct.actual_iff p run le mem x k

theorem machine_expose (expose : (tr.idx q).plan (tr.cmd q) = .expose x) :
    let k := min tr.k Q
    let s := (machine tr k q.val).privateState x
    let xs := contents tr.k (tr.idx q) q (tr.cmd q) (tr.keys q)
    snapshot k s = xs ∧ Exported k s 0 xs (2*xs.length) := by
  let k := min tr.k Q
  have eq : (machine tr k q.val).privateState x = (stream tr k x q.val).ring :=
    congrArg Book.ring (projected tr k q.isLt.le x)
  have out := (stream_ok tr k q.isLt.le x).valid.snapshot_cost
  have expose' := (stream_expose tr expose).1
  have same := (clamp tr tr.k q.isLt.le x).1.trans expose'
  rw [same] at out
  dsimp only
  rw [eq]
  exact ⟨same,out⟩

end BeeKEMVariants.Dynamic.D1Ring
