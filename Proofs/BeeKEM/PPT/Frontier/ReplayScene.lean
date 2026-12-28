module

public import Proofs.BeeKEM.PPT.Frontier.ReplayData

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

namespace Host

variable {L : Nat → Nat} {p : Inputs S W m q r} {flex : Bool}
    {t : Ticket m q r L} {v : t.Scene P bits} {R : Mask (m t.z) (q t.z)} {w : Word}

structure Matches (p : Inputs S W m q r) (flex : Bool) (t : Ticket m q r L)
    (v : t.Scene P bits) (R : Mask (m t.z) (q t.z)) (w : Word) : Prop where
  pool : left w = publicCode W t.z v.pool
  tape : reserve (t.replay R w) = p.reserve.code t.z v.side
  offered : supplied flex (t.replay R w) =
    pair (pathCode W t.z v.frames) (arr fun j ↦ List.ofFn (v.keys j))
  labels : tags q flex (t.replay R w) = if flex then publicCode W t.z v.tags else []

theorem Matches.raw (p : Inputs S W m q r) (t : Ticket m q r L)
    (ps : Wide.Index (m t.z) (q t.z) (Varying.height q t.z) → (P t.z).PK)
    (side : Plain.Tapes P bits m q (Varying.height q) t.z)
    (vs : Fin (Varying.height q t.z) → Version (P t.z))
    (us : Fin (Varying.height q t.z) → IdealSecret.Bits (bits t.z)) (R : Mask (m t.z) (q t.z)) :
    Matches p false t ⟨ps,side,Derived.tags side.1.1.1,vs,us⟩ R
      (rawViewCode W t.z ps (p.reserve.code t.z side) vs us) := by
  constructor <;> simp only [reserve, supplied, src, Ticket.replay, Ticket.input, cellInput,
    rawViewCode, left_pair, right_pair, tags, Bool.false_eq_true, ite_false]

theorem Matches.flexible (p : Inputs S W m q r) (t : Ticket m q r L)
    (ps : Wide.Index (m t.z) (q t.z) (Varying.height q t.z) → (P t.z).PK)
    (side : Plain.Tapes P bits m q (Varying.height q) t.z) (aux : (P t.z).PK)
    (vs : Fin (Varying.height q t.z) → Version (P t.z))
    (ks : Fin (Varying.height q t.z) → (P t.z).DK) (R : Mask (m t.z) (q t.z)) :
    Matches p true t ⟨ps,side,Function.update (Derived.tags side.1.1.1) t.j aux,vs,S.enc t.z ∘ ks⟩ R
      (flexViewCode S W t.z ps (p.reserve.code t.z side) aux vs ks) := by
  constructor <;> simp only [reserve, supplied, src, Ticket.replay, Ticket.input, cellInput,
    flexViewCode, left_pair, right_pair, tags, ite_true, rows, draw, param, slot, slotId,
    reserve_value, tagTable_value, Function.comp_def]
  unfold writeTab publicCode
  apply tab_eq
  intro i
  by_cases eq : i = t.j
  · subst i
    rw [ite_eq_left rfl, Function.update_self]
  rw [ite_eq_right (mt Fin.ext eq), get_arr, Function.update_of_ne eq]

variable (ok : Matches p flex t v R w)
include ok

theorem Matches.draw :
    Host.draw (t.replay R w) =
      pair (namesCode S W t.z v.side.1.1.1) (tapesCode p t.z v.side.1.1.1) := by
  rw [Host.draw, ok.tape, reserve_value, left_pair, left_pair, left_pair]

theorem Matches.samples :
    Host.samples (t.replay R w) = samplesCode v.side.1.1.2 := by
  rw [Host.samples, ok.tape, reserve_value, left_pair, left_pair, right_pair]
  rfl

theorem Matches.cache (b : Boxes p) :
    Host.cache p b flex (t.replay R w) = cacheCode W t.z
      (Select.Meter.prepare R (S.fill t.z) t.j v.pool v.side.1.1.1 v.frames).value := by
  simp only [Host.cache, names, rows, ok.draw, ok.offered, left_pair, right_pair]
  exact (congrArg (fun pool ↦ makeCache p.program b.encrypt t.z (m t.z) (q t.z)
    (Varying.height q t.z) (maskBits R) t.j.val (namesCode S W t.z v.side.1.1.1)
    (tapesCode p t.z v.side.1.1.1) pool (pathCode W t.z v.frames) (message S t.z (S.fill t.z)))
      ok.pool).trans (makeCache_value p b t.z R t.j _ _ _ _)

theorem Matches.keys :
    Host.keys m q (t.replay R w) = bookCode S W t.z (Select.Meter.load R v.side.1.1.1).value := by
  rw [Host.keys, names, ok.draw, left_pair, Select.Meter.load_value]
  exact loadBook_value S W t.z R _

theorem Matches.grid :
    Host.grid p flex (t.replay R w) = gridCode (Select.Meter.grids (flavor S flex t.z) R t.j
      v.side.1.1.1 v.side.2 v.keys).value := by
  simp only [Host.grid, names, rows, ok.draw, ok.offered, ok.tape, reserve_value, left_pair,
    right_pair, Select.Meter.grids_value]
  exact makeGrid_value p flex t.z R t.j _ _ _

end Host

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
