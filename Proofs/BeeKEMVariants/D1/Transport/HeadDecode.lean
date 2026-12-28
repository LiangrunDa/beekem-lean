module

public import Proofs.BeeKEMVariants.D1.Transport.HeadTrace

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.Decode

open Proofs.BeeKEM.Variants.C1.Head.Trace Security

abbrev Index := ℕ → View

def unpack (real aux : Index) : List Link → View
  | [] => ∅
  | .real j :: rs => real j ∪ unpack real aux rs
  | .note k :: rs => aux k ∪ unpack real aux rs

variable {U Sig : Type} {s : View} {sign : Sign U Sig} {y : U} {log : Archive U Sig}
  {rs : List Link} {n : ℕ} {d : DAG} {real aux prior : Index}

def bank (real : Index) : Archive U Sig → Index
  | [] => fun _ ↦ ∅
  | p :: ps => Function.update (bank real ps) ps.length (unpack real (bank real ps) p.body)

theorem bank_older (later : Archive U Sig) (real : Index) (old : n < log.length) :
    bank real (later ++ log) n = bank real log n := by
  induction later with
  | nil => rfl
  | cons p ps ih =>
    have lt : n < (ps ++ log).length := by simp only [List.length_append]; omega
    rw [List.cons_append, bank, Function.update_of_ne lt.ne, ih]

theorem unpack_correct (safe : ∀ r ∈ rs, InScope s n r)
    (known : ∀ j ∈ s, real j = d.atEvent j) (before : ∀ k < n, aux k = prior k) :
    unpack real aux rs = expand d prior rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have tail := ih (fun k hk ↦ safe k (List.mem_cons_of_mem r hk))
    have hd := safe r (List.mem_cons_self ..)
    cases r with
    | real j => rw [unpack, expand, read, tail, known j hd]
    | note k => rw [unpack, expand, read, tail, before k hd]

theorem bank_correct (ok : Signed sign y s log) (known : ∀ j ∈ s, real j = d.atEvent j) :
    bank real log = archive d log := by
  induction ok with
  | nil => rfl
  | cons tail many safe ih =>
    rw [bank, archive, ih]
    congr 1
    exact unpack_correct safe known fun _ _ ↦ rfl

variable [LinearOrder U] {g : History U} {q : Head.State U Sig}

theorem wire_safe (ok : Head.State.Valid sign y g s q) :
    ∀ r ∈ q.top.wire, InScope s q.files.length r := by
  intro r hr
  cases r with
  | real j =>
    change j ∈ s
    rw [← ok.exactView]
    exact mem_expand.mpr ⟨.real j, hr, Finset.mem_insert_self ..⟩
  | note k =>
    apply ok.earlier k
    rcases List.mem_append.mp hr with row | note
    · simp [Frame.rows] at row
    · exact note

theorem unpack_later (ok : Head.State.Valid sign y g s q)
    (known : ∀ j ∈ s, real j = g.dag.atEvent j) (later : Archive U Sig) :
    unpack real (bank real (later ++ q.files)) q.top.wire = s := by
  refine Eq.trans (unpack_correct (wire_safe ok) known ?_) ok.exactView
  intro k hk
  rw [bank_older later real hk, bank_correct ok.papers known]

structure Header (U : Type) where
  author : U
  number : ℕ
  refs : List Link

def accept (cert : U → Archive U Sig) (db : Index) (h : Header U) : Index :=
  let past := unpack db (bank db (cert h.author)) h.refs
  Function.update db h.number (insert h.number past)

def rebuild (cert : U → Archive U Sig) (db : Index) (hs : List (Header U)) : Index :=
  hs.foldl (accept cert) db

def Complete (g : History U) (db : Index) : Prop :=
  ∀ j ∈ g.seen, db j = g.dag.atEvent j

variable {db : Index} {cert : U → Archive U Sig}

theorem Complete.publish {a : Event U} (old : Complete g db)
    (ok : Head.State.Valid sign a.author g (g.inbox a.author) q)
    (later : ∃ ps, cert a.author = ps ++ q.files) :
    Complete (g.publish a) (accept cert db ⟨a.author, g.rank, q.top.wire⟩) := by
  obtain ⟨ps, eq⟩ := later
  have decoded := unpack_later ok (fun j hj ↦ old j (g.sub _ hj)) ps
  intro j hj
  rw [History.publish_seen] at hj
  rcases Finset.mem_insert.mp hj with rfl | mem
  · simp only [accept, eq, decoded, Function.update_self, DAG.atEvent, History.publish_past]
  · have ne := (g.before mem).ne
    simp only [accept, Function.update_of_ne ne, old j mem, (g.publish_extends a).atEvent mem]

abbrev Stations (U Sig : Type) := U → Head.State U Sig

def emit (s : Ledger.State U) (qs : Stations U Sig) (r : Request U) : List (Header U) :=
  match Ledger.plan s r with
  | .publish a => [⟨a.author, s.hist.rank, (qs a.author).top.wire⟩]
  | _ => []

def stations (sign : Sign U Sig) (s : Ledger.State U) (qs : Stations U Sig) (r : Request U) :
    Stations U Sig :=
  fun y ↦ advance sign y s r (qs y)

def headers (sign : Sign U Sig) (s : Ledger.State U) (qs : Stations U Sig) :
    List (Request U) → List (Header U)
  | [] => []
  | r :: rs => emit s qs r ++ headers sign (Ledger.step s r) (stations sign s qs r) rs

def certificates (sign : Sign U Sig) (s : Ledger.State U) (qs : Stations U Sig)
    (rs : List (Request U)) : U → Archive U Sig :=
  fun y ↦ (drive sign y s (qs y) rs).files

def Mirrors (sign : Sign U Sig) (s : Ledger.State U) (qs : Stations U Sig) : Prop :=
  ∀ y, ∃ c, Tracked sign y s (qs y) c

variable {st : Ledger.State U} {qs : Stations U Sig}

theorem Mirrors.step (m : Mirrors sign st qs) (r : Request U) :
    Mirrors sign (Ledger.step st r) (stations sign st qs r) := by
  intro x
  obtain ⟨_, ok⟩ := m x
  exact ⟨_, ok.step r⟩

theorem Complete.one (old : Complete st.hist db) (m : Mirrors sign st qs)
    (later : ∀ x, ∃ ps, cert x = ps ++ (qs x).files) (r : Request U) :
    Complete (Ledger.step st r).hist (rebuild cert db (emit st qs r)) := by
  rw [Head.Trace.history]
  unfold emit
  cases Ledger.plan st r with
  | publish a =>
    obtain ⟨_, ok⟩ := m a.author
    exact old.publish ok.valid (later a.author)
  | _ => exact old

theorem Complete.run (old : Complete st.hist db) (m : Mirrors sign st qs)
    (rs : List (Request U)) :
    Complete (Ledger.run st rs).hist
      (rebuild (certificates sign st qs rs) db (headers sign st qs rs)) := by
  induction rs generalizing st qs db with
  | nil => exact old
  | cons r rs ih =>
    let all := certificates sign st qs (r :: rs)
    have app (x : U) : ∃ ps, all x = ps ++ (qs x).files := drive_append sign x st (qs x) _
    have current := old.one m app r
    rw [Ledger.run_cons, headers, rebuild, List.foldl_append]
    exact ih current (m.step r)

theorem decode (sign : Sign U Sig) (anchor : U) (rs : List (Request U)) :
    let hs := headers sign (Ledger.init anchor) (fun _ ↦ Head.State.empty) rs
    let cert := fun y ↦ (endpoint sign y anchor rs).files
    let out := rebuild cert (fun _ ↦ ∅) hs
    let g := (Ledger.run (Ledger.init anchor) rs).hist
    ∀ i ∈ g.seen, out i = g.dag.atEvent i ∧ (out i).erase i = g.dag.past i := by
  have old : Complete (Ledger.init anchor).hist (fun _ ↦ ∅) := by
    simp [Complete, Ledger.init, History.empty]
  have m : Mirrors sign (Ledger.init anchor) (fun _ ↦ Head.State.empty) :=
    fun y ↦ ⟨0, start sign y anchor⟩
  have full := old.run m rs
  dsimp only
  intro i hi
  have h := full i hi
  refine ⟨h, ?_⟩
  exact h ▸ (show ((Ledger.run (Ledger.init anchor) rs).hist.dag.atEvent i).erase i =
      (Ledger.run (Ledger.init anchor) rs).hist.dag.past i from
        Finset.erase_insert ((Ledger.run (Ledger.init anchor) rs).hist.dag.not_past i))

end Proofs.BeeKEM.Variants.C1.Head.Decode
