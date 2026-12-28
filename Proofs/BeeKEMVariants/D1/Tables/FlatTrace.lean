module

public import Proofs.BeeKEMVariants.D1.Tables.FlatBound
public import Proofs.BeeKEMVariants.D1.Stage.Run

@[expose] public section

namespace BeeKEMVariants.Dynamic.Flat
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Security.PPT (Word)

variable {A : Type} {Q M n i j : Nat} {q : Fin Q}

theorem room {idx : Stage.Index Q M} {f : Fin Q → Bool} {k : Nat}
    (ok : idx.Sound f k) : idx.state.hist.rank < Q+2 := by
  rw [ok.rank]
  have h : (Birth.issued f k).length ≤ Q := by
    apply (List.length_filter_le _ _).trans
    simp
  omega

section Prefix

variable {P S W : Type} (tr : Stage.Trace Q M P S W A)

theorem sized_base (j : Nat) (le : j ≤ Q) : Sized Q (tr.base j).book := by
  induction j with
  | zero =>
    rw [Stage.Trace.base, tr.start]
    exact sized_initial _ _ _
  | succ j ih =>
    let q : Fin Q := ⟨j,le⟩
    have before : Sized Q (tr.idx q).book := by
      rw [tr.old]
      exact ih (by omega)
    rw [show j+1 = q.val+1 by rfl, tr.ending]
    exact before.next q (tr.cmd q) (tr.certified q).cat (room (tr.certified q))

theorem sized_idx (q : Fin Q) : Sized Q (tr.idx q).book := by
  rw [tr.old]
  exact sized_base tr q.val q.isLt.le

theorem sized_frame (q : Fin Q) : Fits Q (tr.frame q) :=
  (sized_idx tr q).work q (tr.cmd q) (tr.certified q).cat (room (tr.certified q))

theorem frame_length (q : Fin Q) : (encode (tr.frame q)).length ≤ versionBound M Q Q :=
  (sized_frame tr q).bound

theorem sized_prefix (i : Nat) (le : i ≤ Q*(M+1)) :
    Sized Q (tr.run i).value.app.data.idx.book := by
  rcases le.eq_or_lt with same | lt
  · rw [same]
    exact sized_base tr Q le_rfl
  obtain ⟨⟨q, o⟩, he⟩ := finProdFinEquiv.surjective (⟨i,lt⟩ : Fin (Q*(M+1)))
  have atSlot : i = q.val*(M+1) + o.val :=
    (congrArg Fin.val he).symm.trans (Birth.slot_val q o)
  rw [atSlot, (tr.track q o.val (Nat.le_of_lt_succ o.isLt)).1]
  exact sized_base tr q.val q.isLt.le

theorem prefix_length (i : Nat) (le : i ≤ Q*(M+1)) :
    (book Q (tr.run i).value.app.data.idx.book).length ≤ bookBound M Q Q :=
  (sized_prefix tr i le).bound

theorem frame_value (q : Fin Q) (o : Option (Fin M)) :
    work M Q q.val (book Q (tr.idx q).book) (D1Logic.code Q o (tr.idx q).state.hist)
        (D1Port.decisionCode ((tr.idx q).plan (tr.cmd q))) = encode (tr.frame q) :=
  work_value q o (tr.idx q) (tr.cmd q) (tr.certified q).cat (room (tr.certified q))

theorem advance_value (q : Fin Q) (o : Option (Fin M)) :
    next M Q q.val (book Q (tr.idx q).book) (D1Logic.code Q o (tr.idx q).state.hist)
        (D1Port.decisionCode ((tr.idx q).plan (tr.cmd q))) = book Q (tr.base (q.val+1)).book := by
  rw [tr.ending]
  exact next_value q o (tr.idx q) (tr.cmd q) (tr.certified q).cat (room (tr.certified q))

end Prefix

end BeeKEMVariants.Dynamic.Flat
