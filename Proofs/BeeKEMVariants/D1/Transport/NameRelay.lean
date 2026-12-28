module

public import Proofs.BeeKEMVariants.D1.Transport.NameSend

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.LocalName.Hot

open Security Boundary

variable {U Sig : Type} [LinearOrder U]

def quiet : Tick U → Bool
  | (.skip, none) => true
  | _ => false

def active (xs : List (Tick U)) := xs.filter fun t ↦ !(quiet t)

omit [LinearOrder U] in
theorem active_cons (t : Tick U) (xs : List (Tick U)) :
    active (t :: xs) = if quiet t then active xs else t :: active xs := by
  cases eq : quiet t <;> simp [active, eq]

theorem broadcasts_active (sign : Authorize U Sig) (y : U) (count : ℕ)
    (d : Device U Sig) (top : Option (Name U)) (xs : List (Tick U)) :
    broadcasts sign y count d top (active xs) = broadcasts sign y count d top xs := by
  induction xs generalizing count d top with
  | nil => rfl
  | cons t xs ih =>
    obtain ⟨m, r⟩ := t
    rw [active_cons]
    cases m <;> cases r <;> simp [quiet, broadcasts, ih, feed, changeTop, Mode.count, produce]

theorem operate_active (sign : Authorize U Sig) (y : U) (d : Device U Sig)
    (xs : List (Tick U)) :
    operate sign y d ((active xs).map Prod.snd) = operate sign y d (xs.map Prod.snd) := by
  induction xs generalizing d with
  | nil => rfl
  | cons t xs ih =>
    obtain ⟨m, r⟩ := t
    rw [active_cons]
    unfold operate at ih ⊢
    cases m <;> cases r <;> simp [quiet, ih, feed]

variable {M : ℕ} {st : Ledger.State (Fin M)} {sign : Authorize (Fin M) Sig}
  {anchor y : Fin M} {rs : List (Request (Fin M))} {p : Packet (Fin M) Sig}

theorem ticks_snd (st : Ledger.State (Fin M)) (y : Fin M)
    (rs : List (Request (Fin M))) : (ticks st y rs).map Prod.snd = inputs st y rs := by
  induction rs generalizing st with
  | nil => rfl
  | cons r rs ih => rw [ticks, List.map_cons, inputs, ih]

def stream (anchor : Fin M) (rs : List (Request (Fin M))) (y : Fin M) :=
  active (ticks (Ledger.init anchor) y rs)

def mainOut (sign : Authorize (Fin M) Sig) (anchor : Fin M) (rs : List (Request (Fin M)))
    (y : Fin M) := broadcasts sign y 0 initial none (stream anchor rs y)

def notesOut (sign : Authorize (Fin M) Sig) (anchor : Fin M) (rs : List (Request (Fin M)))
    (y : Fin M) := (operate sign y initial ((stream anchor rs y).map Prod.snd)).outbox

def labels (sign : Authorize (Fin M) Sig) (anchor : Fin M) (rs : List (Request (Fin M))) :=
  adapted sign (address (final anchor rs))

theorem main_eq (sign : Authorize (Fin M) Sig) (anchor : Fin M)
    (rs : List (Request (Fin M))) (y : Fin M) :
    mainOut sign anchor rs y =
      ((publicHeaders (labels sign anchor rs) anchor rs).filter fun h ↦ h.author = y).map
        (header (address (final anchor rs))) := by
  rw [mainOut, stream, broadcasts_active]
  exact issued_eq sign anchor rs y

theorem notes_eq (sign : Authorize (Fin M) Sig) (anchor : Fin M)
    (rs : List (Request (Fin M))) (y : Fin M) :
    notesOut sign anchor rs y =
      (publicFiles (labels sign anchor rs) anchor rs y).map (note (address (final anchor rs))) := by
  rw [notesOut, stream, operate_active, ticks_snd]
  exact congrArg Device.outbox (endpoint_eq sign y anchor rs)

theorem notes_signed {n : Note (Fin M) Sig} (mem : n ∈ notesOut sign anchor rs y) :
    n.signer = y ∧ n.tag = sign y n.seq n.body := by
  rw [notes_eq] at mem
  exact signature ((actual (labels sign anchor rs) anchor rs).notes y) n mem

def OnWire (sign : Authorize (Fin M) Sig) (anchor : Fin M) (rs : List (Request (Fin M))) :
    Packet (Fin M) Sig → Prop
  | .real h => h ∈ mainOut sign anchor rs h.name.1
  | .aux n => n ∈ notesOut sign anchor rs n.signer ∧ n.tag = sign n.signer n.seq n.body

theorem source (sign : Authorize (Fin M) Sig) (anchor : Fin M) (rs : List (Request (Fin M))) :
    OnWire sign anchor rs =
    Pool (final anchor rs) (publicHeaders (labels sign anchor rs) anchor rs)
      (publicFiles (labels sign anchor rs) anchor rs) := by
  funext p
  apply propext
  constructor
  · cases p with
    | real h =>
      rw [OnWire, main_eq]
      intro hit
      obtain ⟨raw, mem, rfl⟩ := List.mem_map.mp hit
      exact .main (List.mem_filter.mp mem).1
    | aux n =>
      rw [OnWire, notes_eq]
      rintro ⟨hit, _⟩
      obtain ⟨raw, mem, eq⟩ := List.mem_map.mp hit
      rw [← eq]
      exact .aux mem
  · intro pub
    cases pub with
    | @main h mem =>
      have orig := (actual (labels sign anchor rs) anchor rs).origins h mem
      rw [OnWire, main_eq]
      apply List.mem_map.mpr
      exact ⟨h, List.mem_filter.mpr ⟨mem, by simp [header, address_author, orig.author]⟩, rfl⟩
    | @aux y n mem =>
      have hit : note (address (final anchor rs)) n ∈ notesOut sign anchor rs y := by
        rw [notes_eq]
        exact List.mem_map_of_mem mem
      obtain ⟨who, tag⟩ := notes_signed hit
      rw [OnWire, who]
      exact ⟨hit, tag⟩

theorem named_run (sign : Authorize (Fin M) Sig) (anchor : Fin M)
    (rs : List (Request (Fin M))) {s : View} {ids : List ℕ}
    (sub : s ⊆ (final anchor rs).hist.seen)
    (closed : (final anchor rs).hist.dag.Closed s)
    (top : Topo (final anchor rs).hist.dag s ids) :
    let st := final anchor rs
    let f := address st
    ∃ xs out, Path (OnWire sign anchor rs) (fun _ ↦ none) xs out ∧
      visible xs = ids.map f ∧
      ∀ i ∈ s, let got := replay xs (.inl (f i))
               got = (st.hist.dag.atEvent i).image f ∧
               got.erase (f i) = (st.hist.dag.past i).image f := by
  dsimp only
  rw [source]
  exact local_order (labels sign anchor rs) anchor rs sub closed top

theorem named_delivery {xs : List (Packet (Fin M) Sig)} {out : Cache (Fin M)} {i : ℕ}
    (path : Path (OnWire sign anchor rs) (fun _ ↦ none) xs out)
    (known : i ∈ (final anchor rs).hist.seen)
    (here : Known out (.inl (address (final anchor rs) i))) :
    let st := final anchor rs
    (replay xs (.inl (address st i))).erase (address st i) =
      (st.hist.dag.past i).image (address st) := by
  rw [source] at path
  exact any_delivery (labels sign anchor rs) anchor rs path known here

end Proofs.BeeKEM.Variants.C1.Head.LocalName.Hot
