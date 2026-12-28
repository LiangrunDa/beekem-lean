module

public import Proofs.BeeKEMVariants.D1.Simulation.FeedbackStep

@[expose] public section

namespace BeeKEMVariants.Dynamic.Feedback

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z M Q : ℕ} {A : Type}

namespace Counts

open D1Logic

def label (x n : ℕ) := pair (unaryWord x) (unaryWord n)
def name (a : Head.LocalName.Name (Fin M)) := label a.1.val a.2
def size (v : Word) := (viewRead v).length

def counted (w v : Word) (k x : ℕ) :=
  ((viewRead v).filter fun i ↦ D1Logic.action (msg w i) k x).length

def authored (w v : Word) (x : ℕ) :=
  ((viewRead v).filter fun i ↦ decide (uid (msg w i) = x)).length

def serial (w : Word) (i : ℕ) :=
  let x := uid (msg w i)
  if online w then (if x = founder w then 1 else 0) + authored w (past w i) x + 1 else 0

def address (w : Word) (i : ℕ) := label (uid (msg w i)) (serial w i)

def delta (v old : Word) := (viewRead v).filter fun j ↦ !(inView old j)

def drop (w v old : Word) (x : ℕ) := touches w 3 x (delta v old)

variable {o : Option (Fin M)} {g : Variants.C1.History (Fin M)}
  {v old : View} {x : Fin M} {i : ℕ}

theorem size_value (v : View) : size (viewCode v) = v.card := by
  simp only [size,viewRead_value,Finset.length_sort]

private theorem count_value (o : Option (Fin M)) (x : Fin M) (bound : Small Q v)
    (k : ℕ) (s : View)
    (hit : ∀ i, i ∈ s ↔ i ∈ v ∧ D1Logic.action (ev (g.event i)) k x.val = true) :
    counted (code Q o g) (viewCode v) k x.val = s.card := by
  rw [counted,viewRead_value,← Finset.length_sort (s:=s) (r:=(· ≤ ·))]
  apply congrArg List.length
  apply filter_sorted_view
  intro j
  rw [hit]
  exact and_congr_right fun h ↦ by rw [msg_code _ _ (bound _ h)]

theorem removed (o : Option (Fin M)) (g : Variants.C1.History (Fin M))
    (x : Fin M) (bound : Small Q v) :
    counted (code Q o g) (viewCode v) 3 x.val = (Threshold.removals g.event v x).card :=
  count_value o x bound _ _ (fun i ↦ by rw [Threshold.removals,Finset.mem_filter,Flat.drop_iff])

theorem activated (o : Option (Fin M)) (g : Variants.C1.History (Fin M))
    (x : Fin M) (bound : Small Q v) :
    counted (code Q o g) (viewCode v) 1 x.val = (Threshold.activations g.event v x).card :=
  count_value o x bound _ _ (fun i ↦ by rw [Threshold.activations,Finset.mem_filter,join_ev])

theorem authored_value (o : Option (Fin M)) (g : Variants.C1.History (Fin M))
    (x : Fin M) (bound : Small Q v) :
    authored (code Q o g) (viewCode v) x.val = (History.sentOf g.event v x).length := by
  rw [authored,viewRead_value,History.sentOf,List.length_reverse,Finset.length_sort]
  have same : (v.sort.filter fun i ↦ decide (uid (msg (code Q o g) i) = x.val)) =
      (History.authoredOf g.event v x).sort := by
    apply filter_sorted_view
    intro j
    rw [History.authoredOf,Finset.mem_filter]
    exact and_congr_right fun h ↦ by rw [msg_code _ _ (bound _ h),uid_ev,decide_eq_true_eq,Fin.val_inj]
  rw [same,Finset.length_sort]

theorem address_value (s : Ledger.State (Fin M)) (hi : i < Q+2) :
    address (Core.recorded Q s) i = name (Head.LocalName.address s i) := by
  simp only [Core.recorded,address,serial,msg_code _ _ hi,uid_ev,online_code,founder_code,
    past_code _ _ hi,authored_value _ _ _ (Small.past _ hi),name,Head.LocalName.address]
  cases h : s.owner with
  | none => rfl
  | some x =>
    simp only [Option.elim_some,Option.isSome_some,↓reduceIte,Head.LocalName.key,
      History.countOf,History.base,Fin.val_inj]

theorem delta_value (v old : View) :
    delta (viewCode v) (viewCode old) = (v \ old).sort := by
  rw [delta,viewRead_value]
  exact filter_sorted_view _ _ _ (fun i ↦ by simp [inView_value])

theorem drop_value (o : Option (Fin M)) (g : Variants.C1.History (Fin M))
    (x : Fin M) (bound : Small Q v) (old : View) :
    drop (code Q o g) (viewCode v) (viewCode old) x.val = true ↔
      x ∈ Head.targets g (v \ old) := by
  rw [drop,delta_value,touches,List.any_eq_true,Head.mem_targets]
  apply exists_congr
  intro j
  rw [Finset.mem_sort]
  exact and_congr_right fun h ↦ by
    rw [msg_code _ _ (bound _ (Finset.mem_sdiff.mp h).1),Flat.drop_iff]

section Time
variable {X : Type} {e : X ↪ Word} {n k x : X → ℕ} {w v u : X → Word}

@[fun_prop] theorem label_time (hx : ComputableInPolyTime x e encUnary)
    (hn : ComputableInPolyTime n e encUnary) :
    ComputableInPolyTime (fun a ↦ label (x a) (n a)) e encBits :=
  pair_time (TreeStack.unary_time hx) (TreeStack.unary_time hn)

@[fun_prop] theorem size_time (hv : ComputableInPolyTime v e encBits) :
    ComputableInPolyTime (fun a ↦ size (v a)) e encUnary :=
  length_list' (viewRead_time hv)

@[fun_prop] theorem counted_time (hw : ComputableInPolyTime w e encBits)
    (hv : ComputableInPolyTime v e encBits) (hk : ComputableInPolyTime k e encUnary)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun a ↦ counted (w a) (v a) (k a) (x a)) e encUnary := by
  have p := ComputableInPolyTime.fst e encUnary
  have i := ComputableInPolyTime.snd e encUnary
  exact length_list' (filterWith (D1Logic.action_time (msg_time (hw.comp p) i) (hk.comp p)
    (hx.comp p)) id' (viewRead_time hv))

@[fun_prop] theorem authored_time (hw : ComputableInPolyTime w e encBits)
    (hv : ComputableInPolyTime v e encBits) (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun a ↦ authored (w a) (v a) (x a)) e encUnary := by
  have p := ComputableInPolyTime.fst e encUnary
  have i := ComputableInPolyTime.snd e encUnary
  exact length_list' (filterWith ((uid_time (msg_time (hw.comp p) i)).decide_eq' (hx.comp p))
    id' (viewRead_time hv))

@[fun_prop] theorem serial_time (hw : ComputableInPolyTime w e encBits)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun a ↦ serial (w a) (x a)) e encUnary := by
  unfold serial
  fun_prop

@[fun_prop] theorem address_time (hw : ComputableInPolyTime w e encBits)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun a ↦ address (w a) (x a)) e encBits :=
  label_time (uid_time (msg_time hw hx)) (serial_time hw hx)

@[fun_prop] theorem delta_time (hv : ComputableInPolyTime v e encBits)
    (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun a ↦ delta (v a) (u a)) e (encList encUnary) := by
  have p := ComputableInPolyTime.fst e encUnary
  have i := ComputableInPolyTime.snd e encUnary
  exact filterWith (bool_not.comp (inView_time (hu.comp p) i)) id' (viewRead_time hv)

@[fun_prop] theorem drop_time (hw : ComputableInPolyTime w e encBits)
    (hv : ComputableInPolyTime v e encBits) (hu : ComputableInPolyTime u e encBits)
    (hx : ComputableInPolyTime x e encUnary) :
    ComputableInPolyTime (fun a ↦ drop (w a) (v a) (u a) (x a)) e encBool :=
  touches_time hw (.const 3) hx (delta_time hv hu)

end Time
end Counts

end BeeKEMVariants.Dynamic.Feedback
