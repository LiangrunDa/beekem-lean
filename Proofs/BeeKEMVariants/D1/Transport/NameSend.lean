module

public import Proofs.BeeKEMVariants.D1.Transport.NameTip

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.LocalName.Hot

open Security BeeKEMVariants.Dynamic

inductive Mode (U : Type) where
  | skip
  | create
  | issue (roster : Unit → List U)

variable {U Sig : Type}

def Mode.count (n : ℕ) : Mode U → ℕ
  | .skip => n
  | .create => 1
  | .issue _ => n + 1

def write (y : U) (count : ℕ) (d : Local U) (tip : Option (Name U))
    (roster : Unit → List U) : Header U × ℕ :=
  match tip with
  | some id => (sendSingle y count id, 0)
  | none => sendMany y count d (roster ())

def produce (y : U) (count : ℕ) (d : Local U) (tip : Option (Name U)) :
    Mode U → List (Header U)
  | .issue roster => [(write y count d tip roster).1]
  | _ => []

abbrev Tick (U : Type) := Mode U × Option (Signal U)

variable [LinearOrder U]

def broadcasts (sign : Authorize U Sig) (y : U) (count : ℕ)
    (d : Device U Sig) (tip : Option (Name U)) : List (Tick U) → List (Header U)
  | [] => []
  | (mode, msg) :: xs =>
      produce y count d.cache tip mode ++
        broadcasts sign y (mode.count count) (feed sign y d msg) (changeTop tip msg) xs

omit [LinearOrder U] in
theorem scans (y : U) (count : ℕ) (d : Local U) (tip : Option (Name U))
    (roster : Unit → List U) :
    (write y count d tip roster).2 = if tip.isSome then 0 else (roster ()).length := by
  cases tip with
  | some id => rfl
  | none =>
    change (scanNames d (roster ())).2 = (roster ()).length
    generalize roster () = xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases eq : d.table x <;> simp [scanNames, eq, ih]

variable {M : ℕ} {st ft : Ledger.State (Fin M)} {r : Request (Fin M)}
  {a : Event (Fin M)} {y : Fin M} {sign : Authorize (Fin M) Sig}
  {tip : Option (Name (Fin M))} {c : ℕ} {q : Head.State (Fin M) Sig}

def mode (st : Ledger.State (Fin M)) (r : Request (Fin M)) (y : Fin M) : Mode (Fin M) :=
  match Ledger.plan st r with
  | .create x => if y = x then .create else .skip
  | .publish e => if y = e.author then
      .issue (fun _ ↦ Stage.ordered st.hist (st.hist.inbox y)) else .skip
  | _ => .skip

def ticks (st : Ledger.State (Fin M)) (y : Fin M) :
    List (Request (Fin M)) → List (Tick (Fin M))
  | [] => []
  | r :: rs => (mode st r y, input st r y) :: ticks (Ledger.step st r) y rs

theorem count_eq (ok : Ledger.Valid st) (r : Request (Fin M)) (y : Fin M) :
    (mode st r y).count (st.count y) = (Ledger.step st r).count y := by
  rw [counter ok]
  unfold mode
  cases Ledger.plan st r <;> simp [bump, Mode.count] <;> split_ifs <;> rfl

theorem write_eq (ok : Head.Trace.Tracked (adapted sign (address ft)) a.author st q c)
    (top : Top (address ft) st.hist (st.hist.inbox a.author) tip)
    (sent : Ledger.plan st r = .publish a)
    (later : Ledger.Progress (Ledger.step st r) ft) :
    let roster := fun _ : Unit ↦ Stage.ordered st.hist (st.hist.inbox a.author)
    (write a.author (st.count a.author) (project (address ft) q) tip roster).1 =
      header (address ft) ⟨a.author, st.hist.rank, q.top.wire⟩ := by
  cases tip with
  | some id =>
    obtain ⟨j, eq, rfl⟩ := (top id).mp rfl
    exact single ok sent later eq
  | none => exact congrArg Prod.fst (many ok sent later)

variable {qs : Decode.Stations (Fin M) Sig}

theorem produce_eq (mirror : Decode.Mirrors (adapted sign (address ft)) st qs)
    (top : Top (address ft) st.hist (st.hist.inbox y) tip)
    (later : Ledger.Progress (Ledger.step st r) ft) :
    produce y (st.count y) (project (address ft) (qs y)) tip (mode st r y) =
      ((Decode.emit st qs r).filter fun h ↦ h.author = y).map (header (address ft)) := by
  unfold mode Decode.emit
  cases sent : Ledger.plan st r with
  | publish e =>
    by_cases same : y = e.author
    · subst y
      obtain ⟨_, ok⟩ := mirror e.author
      simp [produce, write_eq ok top sent later]
    · simp [same, Ne.symm same, produce]
  | create x => by_cases same : y = x <;> simp [same, produce]
  | _ => rfl

theorem broadcasts_eq (mirror : Decode.Mirrors (adapted sign (address ft)) st qs)
    (valid : Ledger.Valid st) (top : Top (address ft) st.hist (st.hist.inbox y) tip)
    (rs : List (Request (Fin M))) (later : Ledger.Progress (Ledger.run st rs) ft) :
    broadcasts sign y (st.count y) (device (address ft) (qs y)) tip (ticks st y rs) =
      ((Decode.headers (adapted sign (address ft)) st qs rs).filter
        fun h ↦ h.author = y).map (header (address ft)) := by
  induction rs generalizing st qs tip with
  | nil => rfl
  | cons r rs ih =>
    have after := (Ledger.run_progress (Ledger.step st r) rs).trans later
    have here := produce_eq mirror top after
    have one := feed_eq sign y (qs y) valid after
    have rest := ih (mirror.step r) (valid.step r) (top.step valid after) later
    dsimp only at one
    rw [ticks, broadcasts, count_eq valid, one, Decode.headers, List.filter_append,
      List.map_append]
    exact congrArg₂ List.append here rest

def issued (sign : Authorize (Fin M) Sig) (anchor : Fin M) (rs : List (Request (Fin M)))
    (y : Fin M) :=
  broadcasts sign y 0 initial none (ticks (Ledger.init anchor) y rs)

theorem issued_eq (sign : Authorize (Fin M) Sig) (anchor : Fin M)
    (rs : List (Request (Fin M))) (y : Fin M) :
    let f := address (final anchor rs)
    issued sign anchor rs y =
      ((publicHeaders (adapted sign f) anchor rs).filter fun h ↦ h.author = y).map (header f) := by
  let f := address (final anchor rs)
  let qs := fun _ : Fin M ↦ (Head.State.empty : Head.State (Fin M) Sig)
  have mirror : Decode.Mirrors (adapted sign f) (Ledger.init anchor) qs :=
    fun u ↦ ⟨_, Head.Trace.start _ u anchor⟩
  have eq := broadcasts_eq (y := y) mirror (Ledger.valid_init anchor)
    (top_empty _ f) rs (Ledger.Progress.refl _)
  have z : device f (qs y) = initial := by rw [device, project_empty]; rfl
  rw [z] at eq
  exact eq

end Proofs.BeeKEM.Variants.C1.Head.LocalName.Hot
