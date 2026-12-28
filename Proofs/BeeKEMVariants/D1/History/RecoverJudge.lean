module

public import Proofs.BeeKEMVariants.D1.History.RecoverState

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Recover

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Stage Birth

variable {Q M i z k : ℕ} {A α β γ : Type} {x u : Fin M} {q : Fin Q}
    {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
    {m t r : ℕ → ℕ} (p : Frontier.Inputs S W m t r)

def savedKeys (k : ℕ) (d : Controller.Lane (Q*(M+1)) α β γ)
    (s : Stage.Public Q M α γ) (x : Fin M) : Stage.Held β :=
  let c := s.idx
  (D1Recovery.ids c.state.hist x k).map fun j ↦
    (j,(lookup c.sent j).map fun b ↦ (d (member M b)).1.pair.2)

def actual (z k : ℕ) (d : Controller.Lane (Q*(M+1)) (P z).PK (P z).SK (Bits (bits z)))
    (s : Stage.Public Q M (P z).PK (Bits (bits z))) (i : ℕ) (x : Fin M) :=
  let held := savedKeys k d s x
  resume p.program W z (message S z) (s.snapshot x held) x (snapshot_coherent s x held) i

def qualifies (k : ℕ) (h : Variants.C1.History (Fin M)) (i : ℕ) (x : Fin M) : Prop :=
  i ∈ h.inbox x ∧ (h.event i).row.isSome ∧
    Active h.dag h.event (h.dag.atEvent i) x ∧ D1Recovery.age h i x < k

def original (d : Controller.Lane (Q*(M+1)) α β γ)
    (s : Stage.Public Q M α γ) (i : ℕ) : Option γ :=
  (lookup s.idx.sent i).map fun q ↦ (d (session M q)).1.word

open Classical in
def expected (k : ℕ) (d : Controller.Lane (Q*(M+1)) α β γ)
    (s : Stage.Public Q M α γ) (i : ℕ) (x : Fin M) : Option γ :=
  if qualifies k s.idx.state.hist i x then original d s i else none

structure Judge (z k : ℕ)
    (d : Controller.Lane (Q*(M+1)) (P z).PK (P z).SK (Bits (bits z)))
    (s : Stage.Public Q M (P z).PK (Bits (bits z))) : Prop where
  received : ∀ i ∈ s.idx.state.hist.seen, ∀ x,
    (actual p z k d s i x).isSome = true ↔ qualifies k s.idx.state.hist i x
  value : ∀ i ∈ s.idx.state.hist.seen, ∀ x w c, actual p z k d s i x = some (w,c) →
    ∃ q, lookup s.idx.sent i = some q ∧ w = List.ofFn (d (session M q)).1.word ∧
      0 < c ∧ c ≤ Nat.clog 2 (s.idx.book i).n + 1
  sender : ∀ i ∈ s.idx.state.hist.seen, ∀ u, (s.idx.state.hist.event i).row = some u →
    0 < k → D1Recovery.age s.idx.state.hist i u = 0 →
    (actual p z k d s i u).isSome = true

open Classical in
def bad (z k : ℕ)
    (d : Controller.Lane (Q*(M+1)) (P z).PK (P z).SK (Bits (bits z)))
    (s : Stage.Public Q M (P z).PK (Bits (bits z))) : Bool :=
  if Judge p z k d s then false else true

section Specification

variable {p} {d : Controller.Lane (Q*(M+1)) (P z).PK (P z).SK (Bits (bits z))}
    {s : Stage.Public Q M (P z).PK (Bits (bits z))}

theorem bad_iff : bad p z k d s = true ↔ ¬ Judge p z k d s := by
  classical
  simp [bad]

theorem Judge.agree (ok : Judge p z k d s) (mem : i ∈ s.idx.state.hist.seen) (x : Fin M) :
    (actual p z k d s i x).map Prod.fst = (expected k d s i x).map List.ofFn := by
  have iff := ok.received i mem x
  cases eq : actual p z k d s i x with
  | none =>
    have no : ¬qualifies k s.idx.state.hist i x := by
      intro eligible
      have h := iff.mpr eligible
      rw [eq] at h
      contradiction
    rw [expected,ite_eq_right no]
    rfl
  | some pair =>
    obtain ⟨w,c⟩ := pair
    have yes := iff.mp (by rw [eq];rfl)
    obtain ⟨q,hit,rfl,_⟩ := ok.value i mem x w c eq
    rw [expected,ite_eq_left yes,original,hit]
    rfl

theorem Judge.empty (ok : Judge p z k d s) (mem : i ∈ s.idx.state.hist.seen)
    (no : ¬qualifies k s.idx.state.hist i x) : actual p z k d s i x = none := by
  cases eq : actual p z k d s i x with
  | none => rfl
  | some w => exact False.elim (no ((ok.received _ mem x).mp (by rw [eq];rfl)))

theorem Judge.immediate (ok : Judge p z k d s) (mem : i ∈ s.idx.state.hist.seen)
    (row : (s.idx.state.hist.event i).row = some u) (hk : 0 < k)
    (now : s.idx.state.hist.inbox u = s.idx.state.hist.dag.atEvent i) :
    ∃ q c, lookup s.idx.sent i = some q ∧ actual p z k d s i u =
      some (List.ofFn (d (session M q)).1.word,c) ∧
      0 < c ∧ c ≤ Nat.clog 2 (s.idx.book i).n + 1 := by
  have fresh : D1Recovery.age s.idx.state.hist i u = 0 := by simp [D1Recovery.age,now]
  obtain ⟨⟨w,c⟩,eq⟩ := Option.isSome_iff_exists.mp (ok.sender i mem u row hk fresh)
  obtain ⟨q,hit,rfl,cost⟩ := ok.value _ mem _ _ _ eq
  exact ⟨q,c,hit,eq,cost⟩

end Specification

section Origin

variable (run : Trace Q M α β γ A) {n : ℕ}

private theorem origin (le : n ≤ Q) (mem : i ∈ (run.base n).state.hist.seen) :
    let c := run.base n
    ∃ b : Fin Q, b.val < n ∧ run.Posted b (c.state.hist.event i) ∧
      (run.idx b).state.hist.rank = i ∧ c.book i = run.frame b ∧ lookup c.sent i = some b := by
  obtain ⟨q,lt,born,now⟩ := (run.sound n le).old mem
  obtain ⟨b,_,pub,rank,book,_⟩ := from_history run q n le i mem
  have hit := run.birth pub
  rw [rank,born] at hit
  obtain rfl := Option.some.inj hit
  exact ⟨_,lt,pub,rank,book,now⟩

theorem sender_active (le : n ≤ Q) (mem : i ∈ (run.base n).state.hist.seen)
    (row : ((run.base n).state.hist.event i).row = some u) :
    let h := (run.base n).state.hist
    i ∈ h.inbox u ∧ Active h.dag h.event (h.dag.atEvent i) u := by
  intro h
  obtain ⟨b,lt,pub,rank,_,_⟩ := origin run le mem
  obtain ⟨_,_,_,permit⟩ := Stage.Index.origin pub
  have ext := later_history run pub lt le
  have author : (h.event i).author = u := Event.author_of_row row
  rw [← author]
  refine ⟨h.mine _ mem,?_⟩
  have before := Roster.author_active permit
  unfold Roster.post at before
  have act := (ext.active_event (Finset.mem_insert_self ..)).mpr before
  rw [rank] at act
  exact act

end Origin

variable (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))}

theorem actual_eq (n i : ℕ) (x : Fin M) :
    actual p z tr.k tr.lane (tr.step n).value.app.data i x = readAt p tr n x i := rfl

theorem judge (ordinary : tr.π = Embedding.primitive S z) (honest : tr.lane = lane S z X)
    (n : ℕ) (le : n ≤ Q) :
    Judge p z tr.k tr.lane (tr.step n).value.app.data := by
  constructor
  · intro i mem x
    exact read_iff p tr honest le mem x
  · intro i mem x w c eq
    rw [actual_eq] at eq
    obtain ⟨b,lt,pub,rank,book,hit⟩ := origin tr le mem
    have live := ((read_iff p tr honest le mem x).mp (by rw [eq];rfl)).2.1
    obtain ⟨u,row⟩ := Option.isSome_iff_exists.mp live
    obtain ⟨_,_,value⟩ := read_posted p tr ordinary honest pub row lt le x
    rw [rank] at value
    obtain ⟨hw,lo,hi⟩ := value w c eq
    refine ⟨b,hit,?_,lo,?_⟩
    · rw [honest]
      exact hw
    change c ≤ Nat.clog 2 ((tr.base n).book i).n + 1
    rwa [book]
  intro i mem u row hk age
  obtain ⟨got,active⟩ := sender_active tr le mem row
  apply (read_iff p tr honest le mem u).mpr
  exact ⟨got,Option.isSome_iff_exists.mpr ⟨u,row⟩,active,age.symm ▸ hk⟩

theorem bad_false (ordinary : tr.π = Embedding.primitive S z) (honest : tr.lane = lane S z X)
    (n : ℕ) (le : n ≤ Q) :
    bad p z tr.k tr.lane (tr.step n).value.app.data = false := by
  rw [bad,ite_eq_left (judge p tr ordinary honest n le)]

theorem bad_next (ordinary : tr.π = Embedding.primitive S z) (honest : tr.lane = lane S z X)
    (q : Fin Q) :
    bad p z tr.k tr.lane ((tr.app q).data.next q (tr.cmd q) (tr.patch q)) = false := by
  have h := bad_false p tr ordinary honest (q.val+1) q.isLt
  rw [tr.last] at h
  exact h

theorem bad_init (k : ℕ)
    (d : Controller.Lane (Q*(M+1)) (P z).PK (P z).SK (Bits (bits z))) (anchor : Fin M) :
    bad p z k d (Stage.Public.init anchor) = false := by
  have ok : Judge p z k d (Stage.Public.init anchor) := by
    constructor <;> intro i mem <;> exact False.elim (Finset.notMem_empty _ mem)
  rw [bad,ite_eq_left ok]

theorem bad_of_mismatch
    {d : Controller.Lane (Q*(M+1)) (P z).PK (P z).SK (Bits (bits z))}
    {s : Stage.Public Q M (P z).PK (Bits (bits z))}
    (mem : i ∈ s.idx.state.hist.seen) (x : Fin M)
    (different : (actual p z k d s i x).map Prod.fst ≠ (expected k d s i x).map List.ofFn) :
    bad p z k d s = true :=
  bad_iff.mpr fun ok ↦ different (ok.agree mem x)

end BeeKEMVariants.Dynamic.Recover
end
