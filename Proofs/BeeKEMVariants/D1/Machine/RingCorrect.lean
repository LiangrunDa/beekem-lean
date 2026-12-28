module

public import Proofs.BeeKEMVariants.D1.Machine.RingPosition

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Ring

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Stage Birth

variable {Q M n k i j : ℕ} {q : Fin Q} {α β γ A : Type}
    (tr : Trace Q M α β γ A) {x : Fin M}

open IdealSecret PPT
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

def encoded (encode : β → Word) (k : ℕ) (s : Book (Option β)) (j : ℕ) :=
  (lookup k s j).map fun v ↦ (v.map encode).getD []

theorem encoded_eq (encode : β → Word) (k : ℕ) (le : n ≤ Q) (x : Fin M) :
    encoded encode k (stream tr k x n) =
      fun j ↦ (Recover.encodeHeld encode
        (D1Correct.hold tr.lane (tr.step n).value.app.data x (.last k))).lookup j := by
  funext j
  have ok := stream_ok tr k le x
  rw [encoded,ok.encoded,←stream_snapshot tr k le,ok.valid.snapshot_eq]
  rfl

theorem encoded_clamp (encode : β → Word) (k : ℕ) (le : n ≤ Q) (x : Fin M) :
    encoded encode (min k Q) (stream tr (min k Q) x n) =
      encoded encode k (stream tr k x n) := by
  funext j
  rw [encoded,(clamp tr k le x).2]
  rfl

def readWith (C : Local) (z : ℕ) (d : DAG) (event : ℕ → Variants.C1.Event (Fin M))
    (s : View) (i : ℕ) (x : Fin M) (pos : ℕ → Option ℕ) (p : Open.Slice)
    (get : ℕ → Option Word) : Option (Word × ℕ) :=
  if i ∈ s ∧ (event i).row.isSome then do
    let j ← latest event (s ∩ d.atEvent i) x
    let v ← pos j
    let sk ← get j
    pure (Open.receive C z p v sk)
  else none

theorem readWith_list (C : Local) (z : ℕ) (d : DAG) (event : ℕ → Variants.C1.Event (Fin M))
    (s : View) (i : ℕ) (x : Fin M) (pos : ℕ → Option ℕ) (p : Open.Slice)
    (keys : List (ℕ × Word)) :
    readWith C z d event s i x pos p (fun j ↦ keys.lookup j) =
      D1Recovery.read C z d event s i x pos p keys := rfl

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
    {m t r : ℕ → ℕ} (p : Frontier.Inputs S W m t r) {z : ℕ}

def resume (C : Local) (W : Wire P) (z : ℕ)
    (snap : Stage.Snapshot M (P z).PK β (Bits (bits z))) (x : Fin M)
    (valid : Recover.Coherent snap x) (i : ℕ) (get : ℕ → Option Word) :=
  let g := Recover.localHistory valid
  readWith C z g.dag g.event snap.seen i x (Recover.position g i)
    (Recover.slice W z M
      (Recover.latestPacket (Recover.atMessages snap) (g.dag.atEvent i))) get

theorem resume_empty (C : Local) (W : Wire P) (z : ℕ) (encode : β → Word)
    (d : Stage.Public Q M (P z).PK (Bits (bits z))) (x : Fin M)
    (held : Stage.Held β) (i : ℕ) :
    resume C W z (d.snapshot x ([] : Held β)) x (Recover.snapshot_coherent d x []) i
        (fun j ↦ (Recover.encodeHeld encode held).lookup j) =
    Recover.resume C W z encode (d.snapshot x held) x (Recover.snapshot_coherent d x held) i :=
  rfl

def actual (z k : ℕ) (s : Book (Option (P z).SK))
    (w : Stage.Public Q M (P z).PK (Bits (bits z))) (i : ℕ) (x : Fin M) :=
  resume p.program W z (w.snapshot x ([] : Held (P z).SK)) x
    (Recover.snapshot_coherent w x []) i (encoded (message S z) k s)

variable (run : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)

theorem actual_eq (k : ℕ) (le : n ≤ Q) (i : ℕ) (x : Fin M) :
    actual p z k (stream run k x n) (run.step n).value.app.data i x =
      Recover.actual p z k run.lane (run.step n).value.app.data i x := by
  rw [actual,encoded_eq run _ k le x,resume_empty]
  exact D1Correct.delivered_last p k

theorem actual_clamp (k : ℕ) (le : n ≤ Q) (i : ℕ) (x : Fin M) :
    actual p z (min k Q) (stream run (min k Q) x n) (run.step n).value.app.data i x =
      Recover.actual p z k run.lane (run.step n).value.app.data i x := by
  rw [←actual_eq p run k le,actual,actual,encoded_clamp run _ k le]

theorem windows (le : n ≤ Q) (mem : i ∈ (run.base n).state.hist.seen) (x : Fin M) (k : ℕ) :
    (actual p z k (stream run k x n) (run.step n).value.app.data i x).isSome ↔
      Recover.qualifies k (run.base n).state.hist i x := by
  rw [actual_eq p run k le]
  exact D1Correct.actual_iff p run le mem x k

theorem encoded_at (k : ℕ) (le : n ≤ Q) (mem : i ∈ (run.base n).state.hist.seen)
    (key : (D1Correct.historical (run.base n).state.hist i).key x = some j) :
    ∃ b : Fin Q, b.val < n ∧ Birth.lookup (run.base n).sent j = some b ∧
      encoded (message S z) k (stream run k x n) j =
        if D1Recovery.age (run.base n).state.hist i x < k
        then some (message S z (run.lane (member M b)).1.pair.2) else none := by
  have kept := D1Correct.full_keeps mem key
  rw [Retention.keep,Finset.mem_sort] at kept
  obtain ⟨b,lt,_,hit⟩ := (run.sound n le).old
    ((run.base n).state.hist.sub x (Finset.mem_filter.mp kept).1)
  refine ⟨b,lt,hit,?_⟩
  rw [encoded_eq run _ k le x]
  dsimp only
  rw [D1Correct.hold_lookup (w := (run.step n).value.app.data)
    (S := S) (z := z) hit x]
  change (if j ∈ (Retention.last k).keep (personal run n x)
    then some _ else none) = _
  simp only [personal,D1Correct.last_keeps mem key k]

theorem actual_clamp_windows (le : n ≤ Q) (mem : i ∈ (run.base n).state.hist.seen)
    (x : Fin M) (k : ℕ) :
    (actual p z (min k Q) (stream run (min k Q) x n) (run.step n).value.app.data i x).isSome ↔
      Recover.qualifies k (run.base n).state.hist i x := by
  rw [actual_clamp p run k le]
  exact D1Correct.actual_iff p run le mem x k

end BeeKEMVariants.Dynamic.D1Ring
