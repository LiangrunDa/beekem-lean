module

public import Proofs.BeeKEMVariants.D1.Transport.Head
public import Proofs.BeeKEMVariants.D1.Protocol.Ledger
public import Proofs.BeeKEMVariants.D1.Stage.Interface

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.Trace

open Security Roster

variable {U Sig : Type} [LinearOrder U] {y : U} {sign : Sign U Sig}
  {s : Ledger.State U} {g h : History U} {r : Request U} {i : ℕ}

def Issued (g : History U) : Prop :=
  ∀ i ∈ g.seen, Active g.dag g.event (g.dag.atEvent i) (g.event i).author

omit [LinearOrder U] in
theorem Issued.start (x : U) : Issued (History.empty x) := by
  simp [Issued, History.empty]

omit [LinearOrder U] in
theorem Issued.old (ok : Issued g) (ext : g.Extends h) (hit : i ∈ g.seen) :
    Active h.dag h.event (h.dag.atEvent i) (h.event i).author := by
  rw [ext.event i hit]
  exact (ext.active_event hit).mpr (ok i hit)

theorem history (s : Ledger.State U) (r : Request U) :
    (Ledger.step s r).hist = Ledger.nextHist s (Ledger.plan s r) := rfl

theorem Issued.step (ok : Issued s.hist) (r : Request U) : Issued (Ledger.step s r).hist := by
  rw [history]
  cases eq : Ledger.plan s r with
  | publish a =>
    obtain ⟨_, _, permit⟩ := Ledger.publish_origin eq
    intro j hj
    change j ∈ (s.hist.publish a).seen at hj
    rw [History.publish_seen] at hj
    rcases Finset.mem_insert.mp hj with rfl | old
    · simp only [Ledger.nextHist, History.publish_event]
      exact Roster.author_active permit
    · exact ok.old (s.hist.publish_extends a) old
  | receive x j => exact fun k hk ↦ ok.old (s.hist.receive_extends x j) hk
  | _ => exact ok

def touch (s : Ledger.State U) (r : Request U) (y : U) : Option ℕ :=
  match Ledger.plan s r with
  | .publish a => if y = a.author then some s.hist.rank else none
  | .receive x j => if y = x then some j else none
  | _ => none

def charge (s : Ledger.State U) (r : Request U) (y : U) : ℕ :=
  match Ledger.plan s r with
  | .receive x j => if y = x then concurrent s.hist (s.hist.inbox y) j else 0
  | _ => 0

theorem untouched (miss : touch s r y = none) :
    (Ledger.step s r).hist.inbox y = s.hist.inbox y ∧ charge s r y = 0 := by
  rw [history]
  unfold touch at miss
  unfold charge
  cases eq : Ledger.plan s r with
  | publish a =>
    simp [eq] at miss
    exact ⟨s.hist.publish_other a miss, rfl⟩
  | receive x j =>
    simp [eq] at miss
    exact ⟨s.hist.receive_other x j miss, ite_eq_right miss⟩
  | _ => exact ⟨rfl, rfl⟩

theorem touched (hit : touch s r y = some i) :
    let h := (Ledger.step s r).hist
    i ∈ h.seen ∧ i ∉ s.hist.inbox y ∧ h.inbox y = joined h (s.hist.inbox y) i ∧
      charge s r y = concurrent h (s.hist.inbox y) i := by
  dsimp only
  rw [history]
  unfold touch at hit
  unfold charge
  cases eq : Ledger.plan s r with
  | publish a =>
    simp [eq] at hit
    obtain ⟨rfl, rfl⟩ := hit
    simp only [Ledger.nextHist, History.publish_seen, History.publish_inbox]
    refine ⟨Finset.mem_insert_self .., fun old ↦ s.hist.fresh (s.hist.sub _ old), ?_, ?_⟩
    · rw [joined, DAG.atEvent, History.publish_past]
      exact (Finset.union_eq_right.mpr (Finset.subset_insert ..)).symm
    · simp [concurrent]
  | receive x j =>
    simp [eq] at hit
    obtain ⟨rfl, rfl⟩ := hit
    obtain ⟨_, _, known, fresh, _, _⟩ := Ledger.receive_origin eq
    exact ⟨known, fresh, s.hist.receive_inbox _ _ known, ite_eq_left rfl⟩
  | _ => simp [eq] at hit

def advance (sign : Sign U Sig) (y : U) (s : Ledger.State U) (r : Request U)
    (q : Head.State U Sig) : Head.State U Sig :=
  match touch s r y with
  | none => q
  | some j => q.next sign y (Ledger.step s r).hist (s.hist.inbox y) j

structure Tracked (sign : Sign U Sig) (y : U) (s : Ledger.State U)
    (q : Head.State U Sig) (c : ℕ) : Prop where
  issued : Issued s.hist
  valid : Head.State.Valid sign y s.hist (s.hist.inbox y) q
  single : Head.State.Canonical s.hist (s.hist.inbox y) q
  account : Head.State.Account q c
  clean : Clean s.hist (s.hist.inbox y) → q.top.z = [] ∧ q.files = []

variable {q : Head.State U Sig} {c : ℕ}

theorem start (sign : Sign U Sig) (y anchor : U) :
    Tracked sign y (Ledger.init anchor) Head.State.empty 0 where
  issued := Issued.start _
  valid := Head.State.initial ..
  single := Head.State.initial_canonical _
  account := Head.State.Account.zero
  clean := fun _ ↦ ⟨rfl, rfl⟩

omit [LinearOrder U] in
theorem clean_back (ext : g.Extends h) (clear : Clean h (h.inbox y)) : Clean g (g.inbox y) := by
  intro j hj
  rw [← ext.event j (g.sub y hj)]
  exact clear j (ext.inbox y hj)

theorem Tracked.step (ok : Tracked sign y s q c) (r : Request U) :
    Tracked sign y (Ledger.step s r) (advance sign y s r q) (c + charge s r y) := by
  have ext := Ledger.step_extends s r
  have valid := ok.valid.extend ext
  have live := ok.issued.step r
  unfold advance
  cases hit : touch s r y with
  | none =>
    obtain ⟨same, free⟩ := untouched hit
    refine ⟨live, ?_, ?_, ?_, fun clear ↦ ok.clean (clean_back ext clear)⟩
    · rw [same]
      exact valid
    · rw [same]
      exact ok.single.extend ext (s.hist.sub y)
    · rw [free, Nat.add_zero]
      exact ok.account
  | some j =>
    obtain ⟨known, fresh, eq, cost⟩ := touched hit
    refine ⟨live, ?_, ?_, ?_, ?_⟩
    · rw [eq]
      exact valid.toSound.next known fresh
    · rw [eq]
      exact Head.State.canonical_next _ _ _ valid.closed fresh
    · rw [cost]
      exact ok.account.next ..
    · intro clear
      obtain ⟨oldZ, oldLog⟩ := ok.clean (clean_back ext clear)
      rw [eq] at clear
      obtain ⟨newZ, keep⟩ := Head.State.clean_step sign y oldZ clear (live j known)
      exact ⟨newZ, keep.trans oldLog⟩

theorem published {a : Event U} (pub : Ledger.plan s r = .publish a)
    (sign : Sign U Sig) (y : U) (q : Head.State U Sig) :
    (advance sign y s r q).files = q.files ∧
      (y = a.author → (advance sign y s r q).top.wire = [.real s.hist.rank]) := by
  by_cases au : y = a.author
  · subst y
    have single : s.hist.inbox a.author ⊆ (Ledger.step s r).hist.dag.past s.hist.rank := by
      rw [history, pub, Ledger.nextHist, History.publish_past]
    obtain ⟨keep, one⟩ := Head.State.anchor sign a.author q single
    simp only [advance, touch, pub]
    exact ⟨keep, fun _ ↦ one⟩
  · simp [advance, touch, pub, au]

theorem Tracked.received (ok : Tracked sign y s q c)
    (got : Ledger.plan s r = .receive y i) :
    let ps := (advance sign y s r q).files
    ps = q.files ∨
    ∃ rs, 3 ≤ rs.length ∧ rs.length ≤ debt s.hist (s.hist.inbox y) i + 4 ∧
      ps = signBody sign y q.files rs :: q.files := by
  have ext := Ledger.step_extends s r
  have known := (Ledger.receive_origin got).2.2.1
  have d : debt (Ledger.step s r).hist (s.hist.inbox y) i = debt s.hist (s.hist.inbox y) i := by
    rw [debt, ext.past i known, debt]
  simp only [advance, touch, got]
  rcases (ok.valid.extend ext).issue i with same | ⟨rs, _, le, bound, msg⟩
  · exact .inl same
  · rw [d] at bound
    exact .inr ⟨rs, le, bound, msg⟩

theorem Tracked.ordinary (ok : Tracked sign y s q c)
    (got : Ledger.plan s r = .receive y i) (ready : s.hist.dag.past i ⊆ s.hist.inbox y) :
    let ps := (advance sign y s r q).files
    ps.length ≤ q.files.length + 1 ∧ digits ps ≤ digits q.files + 4 ∧
    (ps = q.files ∨ ∃ rs, 3 ≤ rs.length ∧ rs.length ≤ 4 ∧
      ps = signBody sign y q.files rs :: q.files) := by
  have ext := Ledger.step_extends s r
  have known := (Ledger.receive_origin got).2.2.1
  have inc : (Ledger.step s r).hist.dag.past i ⊆ s.hist.inbox y := by
    rw [ext.past i known]
    exact ready
  simp only [advance, touch, got]
  exact (ok.valid.extend ext).ordinary inc

def drive (sign : Sign U Sig) (y : U) (s : Ledger.State U) (q : Head.State U Sig) :
    List (Request U) → Head.State U Sig
  | [] => q
  | r :: rs => drive sign y (Ledger.step s r) (advance sign y s r q) rs

def charges (s : Ledger.State U) (y : U) : List (Request U) → ℕ
  | [] => 0
  | r :: rs => charge s r y + charges (Ledger.step s r) y rs

theorem Tracked.drive (ok : Tracked sign y s q c) (rs : List (Request U)) :
    Tracked sign y (Ledger.run s rs) (drive sign y s q rs) (c + charges s y rs) := by
  induction rs generalizing s q c with
  | nil => exact ok
  | cons r rs ih =>
    rw [Trace.drive, charges, ← Nat.add_assoc]
    exact ih (ok.step r)

def endpoint (sign : Sign U Sig) (y anchor : U) (rs : List (Request U)) :=
  drive sign y (Ledger.init anchor) Head.State.empty rs

theorem tracked (sign : Sign U Sig) (y anchor : U) (rs : List (Request U)) :
    Tracked sign y (Ledger.run (Ledger.init anchor) rs)
      (endpoint sign y anchor rs) (charges (Ledger.init anchor) y rs) := by
  simpa only [Nat.zero_add, endpoint] using (start sign y anchor).drive rs

theorem per_station (sign : Sign U Sig) (y anchor : U) (rs : List (Request U)) :
    let g := (Ledger.run (Ledger.init anchor) rs).hist
    let q := endpoint sign y anchor rs
    let c := charges (Ledger.init anchor) y rs
    q.view g = g.inbox y ∧ q.top.wire.length ≤ (members g (g.inbox y)).card + 2 ∧
    2 * q.files.length ≤ c ∧ digits q.files ≤ c + q.files.length ∧
    (Clean g (g.inbox y) → q.files = [] ∧ q.top.z = []) := by
  have ok := tracked sign y anchor rs
  obtain ⟨count, volume, _⟩ := ok.valid.totals ok.account
  exact ⟨ok.valid.exactView, ok.valid.budget, count, volume, fun clear ↦ (ok.clean clear).symm⟩

def actual (s : Ledger.State U) (r : Request U) : ℕ :=
  match Ledger.plan s r with
  | .receive x j => concurrent s.hist (s.hist.inbox x) j
  | _ => 0

def actuals (s : Ledger.State U) : List (Request U) → ℕ
  | [] => 0
  | r :: rs => actual s r + actuals (Ledger.step s r) rs

def total (ys : List U) (f : U → ℕ) : ℕ := (ys.map f).sum

omit [LinearOrder U] in
theorem total_zero (ys : List U) : total ys (fun _ ↦ 0) = 0 := by
  induction ys with
  | nil => rfl
  | cons x xs ih => simp [total] at *

omit [LinearOrder U] in
theorem total_add (ys : List U) (f k : U → ℕ) :
    total ys (fun x ↦ f x + k x) = total ys f + total ys k := by
  induction ys with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    omega

theorem total_hit (ys : List U) (once : ys.Nodup) (x : U) (f : U → ℕ) :
    total ys (fun y ↦ if y = x then f y else 0) = if x ∈ ys then f x else 0 := by
  induction ys with
  | nil => simp [total]
  | cons a as ih =>
    obtain ⟨out, nd⟩ := List.nodup_cons.mp once
    have tail := ih nd
    unfold total at tail ⊢
    by_cases eq : a = x
    · subst a
      simp [tail, out]
    · simp [tail, eq, Ne.symm eq]

theorem total_charge (ys : List U) (once : ys.Nodup) (all : ∀ y, y ∈ ys)
    (s : Ledger.State U) (r : Request U) :
    total ys (charge s r) = actual s r := by
  unfold charge actual
  cases Ledger.plan s r with
  | receive x j =>
    rw [total_hit ys once x (fun y ↦ concurrent s.hist (s.hist.inbox y) j), ite_eq_left (all x)]
  | _ => exact total_zero ys

theorem total_charges (ys : List U) (once : ys.Nodup) (all : ∀ y, y ∈ ys)
    (s : Ledger.State U) (rs : List (Request U)) :
    total ys (fun y ↦ charges s y rs) = actuals s rs := by
  induction rs generalizing s with
  | nil => exact total_zero ys
  | cons r rs ih =>
    simp only [charges, actuals]
    rw [total_add ys (charge s r) (fun y ↦ charges (Ledger.step s r) y rs),
      total_charge ys once all, ih]

theorem group (sign : Sign U Sig) (anchor : U) (rs : List (Request U)) (ys : List U) :
    let f := total ys fun y ↦ (endpoint sign y anchor rs).files.length
    let d := total ys fun y ↦ digits (endpoint sign y anchor rs).files
    let c := total ys fun y ↦ charges (Ledger.init anchor) y rs
    3 * f ≤ d ∧ 2 * f ≤ c ∧ d ≤ c + f := by
  induction ys with
  | nil => simp [total]
  | cons x xs ih =>
    have ok := tracked sign x anchor rs
    have lower := ok.valid.papers.triples
    have upper := ok.account.volume
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

theorem all_stations [Fintype U] (sign : Sign U Sig) (anchor : U) (rs : List (Request U)) :
    let ys := (Finset.univ : Finset U).sort (· ≤ ·)
    let f := total ys fun y ↦ (endpoint sign y anchor rs).files.length
    let d := total ys fun y ↦ digits (endpoint sign y anchor rs).files
    let c := actuals (Ledger.init anchor) rs
    3 * f ≤ d ∧ 2 * f ≤ c ∧ d ≤ c + f := by
  let ys := (Finset.univ : Finset U).sort (· ≤ ·)
  have all (y : U) : y ∈ ys := by simp [ys]
  have bounds := group sign anchor rs ys
  dsimp only at bounds
  rw [total_charges ys (Finset.sort_nodup ..) all] at bounds
  exact bounds

open BeeKEMVariants.Dynamic

theorem publication {Q M : ℕ} {s : Ledger.State (Fin M)} {q : Head.State (Fin M) Sig}
    {sign : Sign (Fin M) Sig} {r : Request (Fin M)} {a : Event (Fin M)}
    {db : Stage.Book Q M} (slot : Fin Q)
    (ok : Tracked sign a.author s q c) (sent : Ledger.plan s r = .publish a)
    (cat : Stage.Catalog s.hist db) :
    let n := (members s.hist (s.hist.inbox a.author)).card
    let w := Stage.publish db slot s.hist a
    let hdr := q.top.wire.length
    q.view s.hist = s.hist.inbox a.author ∧ hdr ≤ n + 2 ∧
    match Stage.sourceVersion db s.hist a.author with
    | some u => hdr = 1 ∧ hdr + w.dirty.card ≤ 1 + 2 * Nat.clog 2 (max u.n w.n)
    | none => w.dirty.card = w.n - 1 ∧ hdr + w.n + w.dirty.card ≤ 3 * max n w.n + 1 := by
  obtain ⟨_, _, permit⟩ := Ledger.publish_origin sent
  have pos := Stage.Version.pos (Stage.publish_ok slot cat permit) permit
  have bounds := (Stage.publish_cost cat permit slot).2.2
  have header := ok.valid.budget
  dsimp only
  refine ⟨ok.valid.exactView, header, ?_⟩
  cases old : Stage.sourceVersion db s.hist a.author with
  | some u =>
    obtain ⟨j, _, single, _⟩ := Stage.sourced old
    rw [old] at bounds
    simp only [ok.single.2 j single, List.length_cons, List.length_nil]
    exact ⟨trivial, Nat.add_le_add_left bounds _⟩
  | none =>
    rw [old] at bounds
    dsimp only at bounds
    exact ⟨bounds, by omega⟩

theorem sequential {Q M : ℕ} {s : Ledger.State (Fin M)} {q : Head.State (Fin M) Sig}
    {sign : Sign (Fin M) Sig} {x : Fin M} {db : Stage.Book Q M} {v : Stage.Version Q M}
    (slot : Fin Q) (ok : Tracked sign x s q c)
    (sent : Ledger.plan s (.update x) = .publish (.update x))
    (cat : Stage.Catalog s.hist db) (src : Stage.sourceVersion db s.hist x = some v) :
    let w := Stage.publish db slot s.hist (.update x)
    w.n = v.n ∧ (∃ j, q.top.wire = [.real j]) ∧
      q.top.wire.length + w.dirty.card ≤ 1 + Nat.clog 2 w.n := by
  obtain ⟨_, _, permit⟩ := Ledger.publish_origin sent
  obtain ⟨eq, _, _, _, _, le⟩ := Stage.sequential_update slot permit cat src
  obtain ⟨j, _, single, _⟩ := Stage.sourced src
  have one := ok.single.2 j single
  refine ⟨eq, ⟨j, one⟩, ?_⟩
  rw [one]
  exact Nat.add_le_add_left le 1

theorem response {Q M : ℕ} {P S W : Type} {d : Stage.Public Q M P W}
    {r : Request (Fin M)} {a : Event (Fin M)} {sign : Sign (Fin M) Sig}
    {q : Head.State (Fin M) Sig} (ok : Tracked sign a.author d.idx.state q c)
    (sent : Ledger.plan d.idx.state r = .publish a) (batch : Stage.Patch P W)
    (held : Stage.Held S) (word : Option W) :
    Stage.response d (.inr r) batch held word =
      .published (d.idx.state.count a.author + 1)
        ⟨d.idx.state.hist.rank, a, q.view d.idx.state.hist, batch⟩ := by
  simp [Stage.response, Stage.Index.plan, sent, ok.valid.exactView]

theorem charge_iff (got : Ledger.plan s r = .receive y i) :
    charge s r y = 1 ↔ (Ledger.step s r).hist.dag.Fork ((Ledger.step s r).hist.inbox y) := by
  obtain ⟨_, _, _, fresh, step, inbox⟩ := Ledger.receive_origin got
  rw [inbox, step, History.receive_dag]
  simp only [charge, got]
  exact concurrent_iff (s.hist.localClosed y) fresh

theorem charged (diff : (advance sign y s r q).files ≠ q.files) :
    ∃ i, Ledger.plan s r = .receive y i ∧ charge s r y = 1 := by
  cases eq : Ledger.plan s r with
  | publish a => exact (diff (published eq sign y q).1).elim
  | receive x j =>
    by_cases loc : y = x
    · subst x
      refine ⟨j, rfl, ?_⟩
      have known := (Ledger.receive_origin eq).2.2.1
      have prior := (Ledger.step_extends s r).past j known
      by_cases sub : s.hist.inbox y ⊆ s.hist.dag.past j
      · apply (diff _).elim
        simp only [advance, touch, eq]
        rw [← prior] at sub
        exact (Head.State.anchor sign y q sub).1
      · simp [charge, eq, concurrent, sub]
    · exact (diff (by simp [advance, touch, eq, loc])).elim
  | _ => exact (diff (by simp [advance, touch, eq])).elim

theorem append_one (sign : Sign U Sig) (y : U) (s : Ledger.State U) (r : Request U)
    (q : Head.State U Sig) :
    ∃ ps : Archive U Sig, ps.length ≤ 1 ∧ (advance sign y s r q).files = ps ++ q.files := by
  unfold advance
  cases touch s r y with
  | none => exact ⟨[], by simp, rfl⟩
  | some i =>
    simp only [Head.State.next, Head.State.compact]
    split
    · exact ⟨[], by simp, rfl⟩
    · exact ⟨[_], by simp, rfl⟩

theorem drive_append (sign : Sign U Sig) (y : U) (s : Ledger.State U)
    (q : Head.State U Sig) (rs : List (Request U)) :
    ∃ ps : Archive U Sig, (drive sign y s q rs).files = ps ++ q.files := by
  induction rs generalizing s q with
  | nil => exact ⟨[], rfl⟩
  | cons r rs ih =>
    obtain ⟨one, _, first⟩ := append_one sign y s r q
    obtain ⟨later, eq⟩ := ih (Ledger.step s r) (advance sign y s r q)
    exact ⟨later ++ one, by rw [drive, eq, first, List.append_assoc]⟩

end Proofs.BeeKEM.Variants.C1.Head.Trace

namespace Proofs.BeeKEM.Variants.C1.Head.Trace

open Roster BeeKEMVariants.Dynamic

variable {U : Type} [LinearOrder U] {M : ℕ}

def gather (b : Frame U) : List U → List Link × ℕ
  | [] => (b.z, 0)
  | x :: xs =>
    let (tail, cost) := gather b xs
    match b.pick x with
    | some j => (Link.real j :: tail, cost + 1)
    | none => (tail, cost + 1)

theorem gather_eq (b : Frame U) (xs : List U) :
    gather b xs =
      (((xs.filter (fun x ↦ decide (x ∈ b.keys))).map fun x ↦ Link.real (b.slot x)) ++ b.z,
       xs.length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : x ∈ b.keys <;> simp [gather, ih, Frame.pick, hx]

theorem ordered_pairs (g : History (Fin M)) (s : View) :
    (Stage.ordered g s).Pairwise (fun x y ↦ Stage.key g s x ≤ Stage.key g s y) := by
  unfold Stage.ordered
  rw [List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ (Finset.pairwise_sort _ _)
  intro a b ha hb le
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp ha)
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_sort _).mp hb)
  exact le

theorem ordered_length (g : History (Fin M)) (s : View) :
    (Stage.ordered g s).length = (members g s).card := by
  rw [← List.toFinset_card_of_nodup (Stage.ordered_distinct (g := g) s)]
  congr 1
  ext x
  rw [List.mem_toFinset, Stage.ordered_mem, mem_members]

theorem selected {g : History (Fin M)} {s : View} {b : Frame (Fin M)} (ok : b.Good g s) :
    (Stage.ordered g s).filter (fun x ↦ decide (x ∈ b.keys)) = b.keys.sort (· ≤ ·) := by
  let f := fun x ↦ decide (x ∈ b.keys)
  let xs := (Stage.ordered g s).filter f
  have key {x : Fin M} (hx : x ∈ xs) : x ∈ b.keys :=
    of_decide_eq_true (List.mem_filter.mp hx).2
  have set : xs.toFinset = b.keys := by
    ext x
    rw [List.mem_toFinset]
    exact ⟨key, fun hx ↦ List.mem_filter.mpr
      ⟨(Stage.ordered_mem s x).mpr (mem_members.mp (ok x hx).2.1), decide_eq_true hx⟩⟩
  have nd := (Stage.ordered_distinct (g := g) s).filter f
  have sorted : xs.Pairwise (· ≤ ·) := by
    apply List.Pairwise.imp_of_mem _ ((ordered_pairs g s).filter f)
    intro x y hx hy le
    have zeroX := (ok x (key hx)).2.2
    have zeroY := (ok y (key hy)).2.2
    simpa [Stage.key, Prod.Lex.toLex_le_toLex, zeroX, zeroY] using le
  have eq : xs.toFinset.sort (· ≤ ·) = xs := (List.toFinset_sort _ nd).mpr sorted
  rw [set] at eq
  exact eq.symm

theorem linear_wire {g : History (Fin M)} {s : View} {b : Frame (Fin M)} (ok : b.Good g s) :
    gather b (Stage.ordered g s) = (b.wire, (members g s).card) := by
  rw [gather_eq, selected ok, ordered_length]
  rfl

end Proofs.BeeKEM.Variants.C1.Head.Trace
