module

public import Proofs.BeeKEMVariants.D1.Transport.NameSource

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.LocalName

variable {U Sig : Type}

abbrev Ptr (U : Type) := Sum (Name U) (Name U)

def ptr (u : U) : Ref U → Ptr U
  | .inl id => .inl id
  | .inr n => .inr (u, n)

inductive Packet (U Sig : Type) where
  | real (h : Header U)
  | aux (p : Note U Sig)

def Packet.id : Packet U Sig → Ptr U
  | .real h => .inl h.name
  | .aux p => .inr (p.signer, p.seq)

def Packet.refs : Packet U Sig → List (Ptr U)
  | .real h => h.refs.map (ptr h.name.1)
  | .aux p => p.body.map (ptr p.signer)

abbrev Cache (U : Type) := Ptr U → Option (List (Ptr U))
abbrev Values (U : Type) := Ptr U → Finset (Name U)

def Known (db : Cache U) (k : Ptr U) : Prop := ∃ rs, db k = some rs

def Earlier (db next : Cache U) : Prop :=
  ∀ k rs, db k = some rs → next k = some rs

variable {db next out : Cache U} {k : Ptr U} {p : Packet U Sig} {v w : Values U}

theorem Earlier.self (db : Cache U) : Earlier db db := fun _ _ e ↦ e

theorem Earlier.trans (a : Earlier db next) (b : Earlier next out) : Earlier db out :=
  fun k rs h ↦ b k rs (a k rs h)

theorem Earlier.known (le : Earlier db next) (old : Known db k) : Known next k := by
  obtain ⟨rs, h⟩ := old
  exact ⟨rs, le k rs h⟩

def check (db : Cache U) : List (Ptr U) → Bool × ℕ
  | [] => (true, 0)
  | k :: ks =>
    match db k with
    | none => (false, 1)
    | some _ =>
      let r := check db ks
      (r.1, r.2 + 1)

theorem check_iff (db : Cache U) (xs : List (Ptr U)) :
    (check db xs).1 = true ↔ ∀ k ∈ xs, Known db k := by
  induction xs with
  | nil => simp [check]
  | cons a xs ih =>
    cases eq : db a with
    | none =>
      have miss : ¬ Known db a := by simp [Known, eq]
      simp [check, eq, miss]
    | some rs =>
      have hit : Known db a := ⟨rs, eq⟩
      simp [check, eq, hit, ih]

theorem check_cost (db : Cache U) (xs : List (Ptr U)) :
    (check db xs).2 ≤ xs.length ∧ ((check db xs).1 = true → (check db xs).2 = xs.length) := by
  induction xs with
  | nil => simp [check]
  | cons a xs ih =>
    cases eq : db a <;> simp [check, eq, ih.1]
    exact ih.2

def Ready (db : Cache U) (p : Packet U Sig) : Prop := ∀ k ∈ p.refs, Known db k

variable [DecidableEq U]

def store (db : Cache U) (p : Packet U Sig) : Cache U :=
  if (db p.id).isSome then db else Function.update db p.id (some p.refs)

def receive (db : Cache U) (p : Packet U Sig) : Option (Cache U) :=
  if (check db p.refs).1 then some (store db p) else none

theorem receive_iff : receive db p = some out ↔ Ready db p ∧ store db p = out := by
  simp [receive, check_iff, Ready]

theorem store_le (db : Cache U) (p : Packet U Sig) : Earlier db (store db p) := by
  intro k rs old
  unfold store
  split
  · exact old
  · rename_i h
    have ne : k ≠ p.id := by
      rintro rfl
      simp [old] at h
    rw [Function.update_of_ne ne, old]

theorem store_known (db : Cache U) (p : Packet U Sig) : Known (store db p) p.id := by
  cases eq : db p.id with
  | none => exact ⟨p.refs, by simp [store, eq]⟩
  | some xs => exact ⟨xs, by simp [store, eq]⟩

def gather (v : Values U) : List (Ptr U) → Finset (Name U)
  | [] => ∅
  | k :: ks => v k ∪ gather v ks

def close (v : Values U) (k : Ptr U) (rs : List (Ptr U)) : Finset (Name U) :=
  match k with
  | .inl a => insert a (gather v rs)
  | .inr _ => gather v rs

def Fits (db : Cache U) (v : Values U) : Prop :=
  ∀ k rs, db k = some rs → v k = close v k rs

structure Sound (db : Cache U) (v : Values U) : Prop where
  fits : Fits db v
  unique : ∀ w, Fits db w → ∀ k, Known db k → w k = v k

def Correct (v : Values U) (p : Packet U Sig) : Prop := v p.id = close v p.id p.refs

theorem sound_empty (v : Values U) : Sound (fun _ ↦ none) v := by
  constructor
  · simp [Fits]
  · simp [Known]

theorem gather_eq {rs : List (Ptr U)} (eq : ∀ k ∈ rs, w k = v k) :
    gather w rs = gather v rs := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    rw [gather, gather, eq a (List.mem_cons_self ..),
      ih (fun k hk ↦ eq k (List.mem_cons_of_mem a hk))]

theorem Sound.store (ok : Sound db v) (ready : Ready db p) (good : Correct v p) :
    Sound (LocalName.store db p) v := by
  unfold LocalName.store
  split
  · exact ok
  · let r := Function.update db p.id (some p.refs)
    have le : Earlier db r := by
      intro k rs old
      by_cases eq : k = p.id
      · subst k
        rename_i h
        simp [old] at h
      · exact (Function.update_of_ne eq _ _).trans old
    constructor
    · intro k rs hit
      by_cases eq : k = p.id
      · subst k
        rw [Function.update_self, Option.some.injEq] at hit
        exact hit ▸ good
      · rw [Function.update_of_ne eq] at hit
        exact ok.fits k rs hit
    · intro w fits k known
      have prior := ok.unique w (fun a ys h ↦ fits a ys (le a ys h))
      by_cases eq : k = p.id
      · subst k
        have eq := gather_eq (w := w) (v := v) (rs := p.refs)
          (fun a ha ↦ prior a (ready a ha))
        rw [fits p.id p.refs (Function.update_self ..), show v p.id = _ from good]
        unfold close
        rw [eq]
      · obtain ⟨rs, hit⟩ := known
        rw [Function.update_of_ne eq] at hit
        exact prior k ⟨rs, hit⟩

inductive Path (pool : Packet U Sig → Prop) :
    Cache U → List (Packet U Sig) → Cache U → Prop
  | nil (db : Cache U) : Path pool db [] db
  | cons {db mid out : Cache U} {p : Packet U Sig} {ps : List (Packet U Sig)}
      (source : pool p) (step : receive db p = some mid) (rest : Path pool mid ps out) :
      Path pool db (p :: ps) out

variable {pool : Packet U Sig → Prop} {ps qs : List (Packet U Sig)}

theorem Path.append (a : Path pool db ps next) (b : Path pool next qs out) :
    Path pool db (ps ++ qs) out := by
  induction a with
  | nil => exact b
  | cons src step _ ih => exact .cons src step (ih b)

theorem Path.le (a : Path pool db ps out) : Earlier db out := by
  induction a with
  | nil => exact Earlier.self _
  | cons src step rest ih =>
    obtain ⟨_, rfl⟩ := receive_iff.mp step
    exact (store_le _ _).trans ih

theorem Path.known (a : Path pool db ps out) (mem : p ∈ ps) : Known out p.id := by
  induction a with
  | nil => simp at mem
  | cons src step rest ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · obtain ⟨_, rfl⟩ := receive_iff.mp step
      exact rest.le.known (store_known ..)
    · exact ih tail

theorem Path.sound (a : Path pool db ps out) (old : Sound db v)
    (good : ∀ p, pool p → Correct v p) : Sound out v := by
  induction a with
  | nil => exact old
  | cons src step _ ih =>
    obtain ⟨ready, rfl⟩ := receive_iff.mp step
    exact ih (old.store ready (good _ src))

end Proofs.BeeKEM.Variants.C1.Head.LocalName
