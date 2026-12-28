module

public import Proofs.BeeKEMVariants.D1.Protocol.LogicBase

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.D1Logic

open Security Security.Live Security.Live.Wide
open Security.PPT (Word)
open Security.PPT.Frontier Security.PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {A : Type} {enc : A ↪ Word} {M Q i j : Nat}
    {g : History (Fin M)} {o : Option (Fin M)} {v : View} {x a : Fin M}

def structuralIds (w v : Word) : Word :=
  encList encUnary ((viewRead v).filter fun i ↦ !decide (kind (msg w i) = 0))

def structuralEdges (q : Nat) (w : Word) : Word :=
  tab (q+2) fun j ↦ structuralIds w (past w j)

def touches (w : Word) (k x : Nat) (ids : List Nat) : Bool :=
  ids.any fun i ↦ action (msg w i) k x

def advance (w : Word) (x : Nat) (old : Bool) (ids : List Nat) : Bool :=
  (old || touches w 1 x ids) && !touches w 3 x ids

def active (q : Nat) (w v : Word) (x : Nat) : Bool :=
  (batches (structuralEdges q w) (structuralIds w v)).foldl (advance w x) false

theorem structuralIds_value (o : Option (Fin M)) (g : History (Fin M)) (h : Small Q v) :
    structuralIds (code Q o g) (viewCode v) = viewCode (structuralView g.event v) := by
  rw [structuralIds, viewRead_value, viewCode]
  apply congrArg (encList encUnary)
  apply filter_sorted_view
  intro i
  rw [structuralView, Finset.mem_filter]
  exact and_congr_right fun hi ↦ by rw [msg_code o g (h i hi), structural_ev]

theorem structuralEdges_value (q : Nat) (o : Option (Fin M)) (g : History (Fin M)) :
    structuralEdges q (code q o g) = dagCode q (structuralDAG g.dag g.event) := by
  apply eq_tab
  intro j hj
  rw [past_code o g hj, structuralIds_value o g (Small.past g.dag hj)]
  rfl

private theorem touches_value (o : Option (Fin M)) (g : History (Fin M)) (h : Small Q v)
    (p : Fin M → Event (Fin M) → Bool) (k : Nat)
    (hk : ∀ e x, action (ev e) k x.val = p x e) (x : Fin M) :
    touches (code Q o g) k x.val v.sort =
      decide (∃ i ∈ v, p x (g.event i) = true) := by
  rw [Bool.eq_iff_iff, touches, List.any_eq_true, decide_eq_true_eq]
  simp only [Finset.mem_sort]
  exact exists_congr fun i ↦ and_congr_right fun hi ↦ by rw [msg_code o g (h i hi), hk]

theorem replay_value (o : Option (Fin M)) (g : History (Fin M)) (x : Fin M)
    (d : DAG) (h : Small Q v) :
    (batchList d v).foldl (advance (code Q o g) x.val) false = Policy.member d g.event v x := by
  induction v using Finset.strongInductionOn with
  | _ v ih =>
    by_cases hs : v.Nonempty
    · have hv := h.mono (d.batch_sub v)
      rw [batchList_step d hs, List.foldl_append, ih _ (d.prior_lt hs) (h.mono (d.prior_lt hs).1),
        List.foldl_cons, List.foldl_nil, advance,
        touches_value o g hv Policy.joined 1 join_ev x,
        touches_value o g hv Policy.removed 3 remove_ev x]
      conv_rhs => rw [Policy.member, dite_eq_left hs]
    · rw [batchList, dite_eq_right hs, Policy.member, dite_eq_right hs]
      rfl

theorem active_value (o : Option (Fin M)) (g : History (Fin M)) (x : Fin M) (h : Small Q v) :
    active Q (code Q o g) (viewCode v) x.val = Policy.active g.dag g.event v x := by
  have bound : Small Q (structuralView g.event v) := h.mono (Finset.filter_subset ..)
  rw [active, structuralEdges_value, structuralIds_value o g h, batches_value _ _ bound,
    replay_value _ _ _ _ bound]
  rfl

theorem active_iff (o : Option (Fin M)) (g : History (Fin M)) (x : Fin M) (h : Small Q v) :
    active Q (code Q o g) (viewCode v) x.val = true ↔ Active g.dag g.event v x := by
  rw [active_value o g x h, Policy.active_iff]

@[fun_prop] theorem structuralIds_time {w : A → Word} {v : A → Word}
    (hw : ComputableInPolyTime w enc encBits)
    (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun z ↦ structuralIds (w z) (v z)) enc encBits := by
  have p := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have ok := bool_not.comp ((kind_time (msg_time (hw.comp p) i)).decide_eq' (.const 0))
  exact (filterWith ok id' (viewRead_time hv)).of_enc_eq fun _ ↦ rfl

@[fun_prop] theorem structuralEdges_time {q : A → Nat} {w : A → Word}
    (hq : ComputableInPolyTime q enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun z ↦ structuralEdges (q z) (w z)) enc encBits := by
  unfold structuralEdges
  apply tab_time (unary_add' hq (.const 2))
  have p := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  exact structuralIds_time (hw.comp p) (past_time (hw.comp p) j)

@[fun_prop] theorem touches_time {w : A → Word} {k : A → Nat} {x : A → Nat} {ids : A → List Nat}
    (hw : ComputableInPolyTime w enc encBits)
    (hk : ComputableInPolyTime k enc encUnary)
    (hx : ComputableInPolyTime x enc encUnary)
    (hids : ComputableInPolyTime ids enc (encList encUnary)) :
    ComputableInPolyTime (fun z ↦ touches (w z) (k z) (x z) (ids z)) enc encBool := by
  have p := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  exact anyWith (action_time (msg_time (hw.comp p) i) (hk.comp p) (hx.comp p)) id' hids

@[fun_prop] theorem advance_time {w : A → Word} {x : A → Nat} {old : A → Bool} {ids : A → List Nat}
    (hw : ComputableInPolyTime w enc encBits)
    (hx : ComputableInPolyTime x enc encUnary)
    (hold : ComputableInPolyTime old enc encBool)
    (hids : ComputableInPolyTime ids enc (encList encUnary)) :
    ComputableInPolyTime (fun z ↦ advance (w z) (x z) (old z) (ids z)) enc encBool := by
  unfold advance
  fun_prop

@[fun_prop] theorem active_time {q : A → Nat} {w : A → Word} {v : A → Word} {x : A → Nat}
    (hq : ComputableInPolyTime q enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hv : ComputableInPolyTime v enc encBits)
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun z ↦ active (q z) (w z) (v z) (x z)) enc encBool := by
  have bs := batches_time (structuralEdges_time hq hw) (structuralIds_time hw hv)
  have p := ComputableInPolyTime.fst (encProd enc encBool) (encList encUnary)
  have ids := ComputableInPolyTime.snd (encProd enc encBool) (encList encUnary)
  have base := (ComputableInPolyTime.fst enc encBool).comp p
  have old := (ComputableInPolyTime.snd enc encBool).comp p
  have step := advance_time (hw.comp base) (hx.comp base) old ids
  refine foldlWith (step := fun z ↦ advance (w z) (x z)) id' bs (.const false) step (.const 1) ?_
  intro z n _
  exact (show ∀ b : Bool, (encBool b).length ≤ 1 from by decide) _

end Proofs.BeeKEM.Variants.C1.D1Logic
