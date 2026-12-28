module

public import Proofs.BeeKEMVariants.D1.Transport.NameHot

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.LocalName.Hot

open Security

variable {U Sig : Type} [LinearOrder U] {st ft : Ledger.State U} {r : Request U}
  {a : Event U} {x y : U} {c i : ℕ} {f : ℕ → Name U}

structure Device (U Sig : Type) where
  cache : Local U
  outbox : List (Note U Sig)

def initial : Device U Sig := ⟨start, []⟩

def feed (sign : Authorize U Sig) (y : U) (d : Device U Sig) :
    Option (Signal U) → Device U Sig
  | none => d
  | some m =>
    let result := advance sign y d.cache m
    ⟨result.1, result.2.toList ++ d.outbox⟩

def operate (sign : Authorize U Sig) (y : U) (d : Device U Sig)
    (xs : List (Option (Signal U))) : Device U Sig :=
  xs.foldl (feed sign y) d

def input (st : Ledger.State U) (r : Request U) (y : U) : Option (Signal U) :=
  let post := Ledger.step st r
  (Head.Trace.touch st r y).map fun j ↦
    signal (address post) post.hist (st.hist.inbox y) j

def inputs (st : Ledger.State U) (y : U) : List (Request U) → List (Option (Signal U))
  | [] => []
  | r :: rs => input st r y :: inputs (Ledger.step st r) y rs

def device (f : ℕ → Name U) (q : Head.State U Sig) : Device U Sig :=
  ⟨project f q, q.files.map (note f)⟩

theorem published_input (sent : Ledger.plan st r = .publish a) :
    let s := st.hist.inbox a.author
    input st r a.author = some (ordinary (a.author, st.count a.author + 1) a s.card s.card
      (decide (a.author ∈ Roster.members st.hist s))
      (Threshold.removals st.hist.event s a.author).card) := by
  let h := (Ledger.step st r).hist
  have ext := Ledger.step_extends st r
  have past : h.dag.past st.hist.rank = st.hist.inbox a.author := by
    rw [show h = _ from Ledger.history_publish sent, History.publish_past]
  have event : h.event st.hist.rank = a := by
    rw [show h = _ from Ledger.history_publish sent, History.publish_event]
  have fresh : st.hist.rank ∉ st.hist.inbox a.author :=
    fun mem ↦ st.hist.fresh (st.hist.sub _ mem)
  have before : Roster.members h (st.hist.inbox a.author) =
      Roster.members st.hist (st.hist.inbox a.author) := by
    ext x
    rw [Roster.mem_members, Roster.mem_members, ext.active (st.hist.sub _)]
  have id := published_address sent (Ledger.Progress.refl _)
  have algo := ordinary_eq (address (Ledger.step st r)) fresh past.subset
  dsimp only at algo
  rw [id, event, past, before, Threshold.removals_stable ext (st.hist.sub _)] at algo
  simp only [input, Head.Trace.touch, sent]
  exact congrArg some algo.symm

theorem delivery_name (ok : Ledger.Valid st)
    (got : Ledger.plan st (.deliver x c y) = .receive y i) :
    address (Ledger.step st (.deliver x c y)) i = (x, c) := by
  obtain ⟨⟨u, j, eq, found⟩, _, _, _, _, _⟩ := Ledger.receive_origin got
  obtain ⟨rfl, rfl, _⟩ := Request.deliver.inj eq
  exact ((address_iff (ok.step _)).mp (Ledger.index_mono _ found)).2

theorem ordinary_input (ok : Ledger.Valid st)
    (got : Ledger.plan st (.deliver x c y) = .receive y i)
    (ready : st.hist.dag.past i ⊆ st.hist.inbox y) :
    let s := st.hist.inbox y
    let e := st.hist.event i
    input st (.deliver x c y) y = some
      (ordinary (x, c) e s.card (st.hist.dag.past i).card
        (decide (e.author ∈ Roster.members st.hist s))
        (Threshold.removals st.hist.event s e.author).card) := by
  obtain ⟨_, _, _, fresh, post, _⟩ := Ledger.receive_origin got
  have algo := ordinary_eq (address (Ledger.step st (.deliver x c y))) fresh ready
  rw [delivery_name ok got] at algo
  simp only [input, Head.Trace.touch, got, post]
  exact congrArg some algo.symm

theorem imported_input (ok : Ledger.Valid st)
    (got : Ledger.plan st (.deliver x c y) = .receive y i) {ids : List ℕ}
    (batch : ids.toFinset = joined st.hist (st.hist.inbox y) i \ st.hist.inbox y) :
    let t := joined st.hist (st.hist.inbox y) i
    let u := (st.hist.event i).author
    input st (.deliver x c y) y = some
      (imported (x, c) (ids.map st.hist.event) t.card (st.hist.dag.past i).card
        (decide (u ∈ Roster.members st.hist t)) (Threshold.removals st.hist.event t u).card) := by
  obtain ⟨_, _, _, fresh, post, _⟩ := Ledger.receive_origin got
  have algo := imported_eq (address (Ledger.step st (.deliver x c y))) fresh batch
  rw [delivery_name ok got] at algo
  simp only [input, Head.Trace.touch, got, post]
  exact congrArg some algo.symm

theorem feed_eq (sign : Authorize U Sig) (y : U) (q : Head.State U Sig)
    (ok : Ledger.Valid st) (later : Ledger.Progress (Ledger.step st r) ft) :
    let f := address ft
    feed sign y (device f q) (input st r y) =
      device f (Head.Trace.advance (adapted sign f) y st r q) := by
  dsimp only
  unfold input Head.Trace.advance
  cases hit : Head.Trace.touch st r y with
  | none => rfl
  | some j =>
    obtain ⟨known, _, _, _⟩ := Head.Trace.touched hit
    have eq := address_stable (ok.step r) later known
    have who : (address ft j).1 = ((Ledger.step st r).hist.event j).author := by
      rw [eq, address_author]
    obtain ⟨cache, archive⟩ := step_eq sign y q who (st.hist.inbox y)
    have same : signal (address (Ledger.step st r)) (Ledger.step st r).hist (st.hist.inbox y) j =
        signal (address ft) (Ledger.step st r).hist (st.hist.inbox y) j := by
      unfold signal
      rw [eq]
    simp only [Option.map_some, same, feed, device]
    exact congrArg₂ Device.mk cache archive.symm

theorem operate_eq (sign : Authorize U Sig) (y : U) (q : Head.State U Sig)
    (ok : Ledger.Valid st) (rs : List (Request U)) :
    let f := address (Ledger.run st rs)
    operate sign y (device f q) (inputs st y rs) =
      device f (Head.Trace.drive (adapted sign f) y st q rs) := by
  induction rs generalizing q st with
  | nil => rfl
  | cons r rs ih =>
    have one := feed_eq sign y q ok (Ledger.run_progress (Ledger.step st r) rs)
    dsimp only at one ⊢
    rw [Ledger.run_cons, operate, inputs, List.foldl_cons, one, Head.Trace.drive]
    exact ih _ (ok.step r)

theorem endpoint_eq (sign : Authorize U Sig) (y anchor : U) (rs : List (Request U)) :
    let f := address (final anchor rs)
    operate sign y initial (inputs (Ledger.init anchor) y rs) =
      device f (Head.Trace.endpoint (adapted sign f) y anchor rs) := by
  have eq := operate_eq sign y Head.State.empty (Ledger.valid_init anchor) rs
  dsimp only at eq
  have startEq : device (address (final anchor rs)) (Head.State.empty : Head.State U Sig) =
      initial := by rw [device, project_empty]; rfl
  exact (congrArg (fun d ↦ operate sign y d (inputs (Ledger.init anchor) y rs))
    startEq.symm).trans eq

end Proofs.BeeKEM.Variants.C1.Head.LocalName.Hot
