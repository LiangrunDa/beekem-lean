module

public import Proofs.BeeKEMVariants.D1.Transport.NameOrder

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.LocalName.Hot

open Security

variable {U Sig : Type} [LinearOrder U]

theorem broadcasts_more (sign : Authorize U Sig) (y : U) (count : ℕ)
    (d : Device U Sig) (tip : Option (Name U)) (xs ys : List (Tick U)) :
    ∃ tail, broadcasts sign y count d tip (xs ++ ys) =
      broadcasts sign y count d tip xs ++ tail := by
  induction xs generalizing count d tip with
  | nil => exact ⟨_, rfl⟩
  | cons t xs ih =>
    obtain ⟨m, r⟩ := t
    obtain ⟨tail, eq⟩ := ih (m.count count) (feed sign y d r) (changeTop tip r)
    exact ⟨tail, by rw [List.cons_append, broadcasts, broadcasts, eq, List.append_assoc]⟩

theorem operates_more (sign : Authorize U Sig) (y : U) (d : Device U Sig)
    (xs : List (Option (Signal U))) :
    ∃ news, (operate sign y d xs).outbox = news ++ d.outbox := by
  induction xs generalizing d with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨news, eq⟩ := ih (feed sign y d x)
    change ∃ _, (operate sign y (feed sign y d x) xs).outbox = _
    cases x with
    | none => exact ⟨news, eq⟩
    | some m =>
      exact ⟨news ++ (advance sign y d.cache m).2.toList,
        by rw [eq, List.append_assoc]; rfl⟩

variable {M : ℕ} {anchor y : Fin M} {sign : Authorize (Fin M) Sig}
  {rs : List (Request (Fin M))} {p q : Packet (Fin M) Sig}

theorem ticks_append (st : Ledger.State (Fin M)) (y : Fin M)
    (rs tail : List (Request (Fin M))) :
    ticks st y (rs ++ tail) = ticks st y rs ++ ticks (Ledger.run st rs) y tail := by
  induction rs generalizing st with
  | nil => rfl
  | cons r rs ih => rw [List.cons_append, ticks, ticks, ih, List.cons_append, Ledger.run_cons]

theorem stream_append (anchor y : Fin M) (rs tail : List (Request (Fin M))) :
    stream anchor (rs ++ tail) y =
      stream anchor rs y ++ active (ticks (final anchor rs) y tail) := by
  rw [stream, ticks_append, active, List.filter_append]
  rfl

theorem OnWire.more (old : OnWire sign anchor rs p) (tail : List (Request (Fin M))) :
    OnWire sign anchor (rs ++ tail) p := by
  cases p with
  | real h =>
    rw [OnWire, mainOut, stream_append]
    obtain ⟨_, eq⟩ := broadcasts_more sign h.name.1 0 initial none
      (stream anchor rs h.name.1) (active (ticks (final anchor rs) h.name.1 tail))
    rw [eq]
    exact List.mem_append_left _ old
  | aux n =>
    obtain ⟨mem, tag⟩ := old
    refine ⟨?_, tag⟩
    rw [notesOut, stream_append, List.map_append, operate, List.foldl_append]
    obtain ⟨_, eq⟩ := operates_more sign n.signer
      (operate sign n.signer initial ((stream anchor rs n.signer).map Prod.snd))
      ((active (ticks (final anchor rs) n.signer tail)).map Prod.snd)
    unfold operate at eq
    rw [eq]
    exact List.mem_append_right _ mem

theorem notes_nodup (sign : Authorize (Fin M) Sig) (anchor y : Fin M)
    (rs : List (Request (Fin M))) :
    ((notesOut sign anchor rs y).map Note.seq).Nodup := by
  rw [notes_eq, List.map_map]
  change ((publicFiles (labels sign anchor rs) anchor rs y).map Head.Note.seq).Nodup
  rw [((actual (labels sign anchor rs) anchor rs).notes y).sequence]
  simp [List.nodup_range]

theorem OnWire.unique (a : OnWire sign anchor rs p) (b : OnWire sign anchor rs q)
    (same : p.id = q.id) : p = q := by
  cases p with
  | real h =>
    cases q with
    | aux n => cases same
    | real k =>
      rw [OnWire, main_eq] at a b
      obtain ⟨x, mx, rfl⟩ := List.mem_map.mp a
      obtain ⟨z, mz, rfl⟩ := List.mem_map.mp b
      have hx := (List.mem_filter.mp mx).1
      have hz := (List.mem_filter.mp mz).1
      have orig := actual (labels sign anchor rs) anchor rs
      have num := address_injective orig.valid (orig.origins _ hx).known
        (orig.origins _ hz).known (Sum.inl.inj same)
      have nd := (number_set (labels sign anchor rs) (Ledger.init anchor)
        (fun _ ↦ Head.State.empty) rs).1
      rw [List.inj_on_of_nodup_map nd hx hz num]
  | aux n =>
    cases q with
    | real h => cases same
    | aux m =>
      obtain ⟨who, seq⟩ := Prod.mk.inj (Sum.inr.inj same)
      have first := a.1
      rw [who] at first
      exact congrArg Packet.aux
        (List.inj_on_of_nodup_map (notes_nodup sign anchor m.signer rs) first b.1 seq)

theorem stable (a : OnWire sign anchor rs p) {tail : List (Request (Fin M))}
    (b : OnWire sign anchor (rs ++ tail) q) (same : p.id = q.id) : p = q :=
  (a.more tail).unique b same

end Proofs.BeeKEM.Variants.C1.Head.LocalName.Hot
