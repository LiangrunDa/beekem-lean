module

public import Proofs.BeeKEM.PPT.Frontier.InspectSize
public import Proofs.BeeKEMVariants.D1.Protocol.LogicWallet

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.D1Logic

open Security Security.Live Security.Live.Wide
open Security.PPT (Word)
open Security.PPT.Frontier Security.PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {A : Type} {enc : A ↪ Word} {M Q i j : Nat}
    {g : History (Fin M)} {o : Option (Fin M)} {v : View} {x a : Fin M}

def eventBound (m : Nat) := pairBudget 3 (pairBudget m m)
def stateBound (m q : Nat) :=
  pairBudget (ledgerBound m q (eventBound m)) (pairBudget (viewBudget q) (Inspect.logBudget m q))

theorem id_length (x : User M) : (idWord x).length ≤ M := by
  rw [idWord, unaryWord_length]
  exact Nat.le_of_lt_succ x.isLt

theorem ev_length (e : Event (User M)) : (ev e).length ≤ eventBound M := by
  cases e <;> apply pairBudget_le _ (pairBudget_le (id_length _) (id_length _)) <;>
    rw [unaryWord_length] <;> decide

theorem owner_length (o : Option (User M)) : (maybeCode idWord o).length ≤ eventBound M := by
  cases o with
  | none => exact pairBudget_le (Nat.zero_le _) (Nat.zero_le _)
  | some x =>
    exact pairBudget_le (show [true].length ≤ 3 by decide)
      ((id_length x).trans (Nat.le_add_left _ _))

theorem core_length {g : History (User M)} (o : Option (User M)) (bound : g.rank ≤ Q+2) :
    (code Q o g).length ≤ ledgerBound M Q (eventBound M) := by
  have init : (unaryWord (o.elim 0 Fin.val)).length ≤ M := by
    cases o with
    | none => exact Nat.zero_le _
    | some x => exact id_length x
  refine pairBudget_le (pairBudget_le (pairBudget_le init (owner_length o))
    (pairBudget_le (by rwa [unaryWord_length]) (viewBudget_le (Small.view bound))))
    (pairBudget_le (pairBudget_le (tabBudget_le ?_) (tabBudget_le fun _ _ ↦ id_length _))
      (pairBudget_le (tabBudget_le fun _ _ ↦ ev_length _) (arrBudget_le fun x ↦
        viewBudget_le (Small.box x bound))))
  intro i hi
  exact viewBudget_le (Small.past g.dag hi)

variable {s : Ledger.State (User M)}

theorem op_bound (bound : s.hist.rank ≤ Q+2) (r : Request (User M)) :
    Ledger.op s r (Ledger.plan s r) ≤ Q+2 := by
  have num : Ledger.number s (Ledger.plan s r) ≤ Q+2 := by
    cases hit : Ledger.plan s r with
    | ask b i => exact (Small.view bound i (Ledger.ask_seen hit)).le
    | receive x i => exact (Small.view bound i (Ledger.receive_origin hit).2.2.1).le
    | publish _ => exact bound
    | _ => exact Nat.zero_le _
  cases r with
  | challenge u c | reveal u c =>
    change (s.index u c).getD 0 ≤ _
    cases hit : s.index u c with
    | none => exact Nat.zero_le _
    | some i => exact (Small.view bound i (Ledger.index_sound hit).1).le
  | _ => exact num

theorem entry_bound (bound : s.hist.rank ≤ Q+2) (r : Request (User M)) :
    (queryCode (Ledger.entry s r (Ledger.plan s r))).length ≤ Inspect.entryBudget M Q := by
  apply Inspect.entryBudget_le r _ (op_bound bound r)
  rintro x rfl
  exact Small.box x bound

structure Sized (Q : Nat) (s : Ledger.State (User M)) : Prop where
  valid : Ledger.Valid s
  length : s.log.length ≤ Q+1
  entries : ∀ a ∈ s.log, (queryCode a).length ≤ Inspect.entryBudget M Q

theorem sized_start (Q : Nat) (anchor : User M) : Sized Q (Ledger.init anchor) :=
  ⟨Ledger.valid_init anchor, Nat.zero_le _, fun _ h ↦ nomatch h⟩

theorem Sized.rank (h : Sized Q s) : s.hist.rank ≤ Q+2 := by
  rw [h.valid.reachable.rank_eq]
  exact Nat.succ_le_succ (h.valid.bound.trans h.length)

theorem Sized.room (h : Sized Q s) (n : s.log.length ≤ Q) : s.hist.rank < Q+2 := by
  rw [h.valid.reachable.rank_eq]
  exact Nat.succ_lt_succ (Nat.lt_succ_of_le (h.valid.bound.trans n))

theorem Sized.after (h : Sized Q s) (room : s.log.length ≤ Q) (r : Request (User M)) :
    Sized Q (Ledger.step s r) := by
  refine ⟨h.valid.step r, ?_, ?_⟩
  · rw [Ledger.log_length]
    exact Nat.succ_le_succ room
  · intro a ha
    rw [Ledger.log_step] at ha
    rcases List.mem_append.mp ha with mem | mem
    · exact h.entries a mem
    · rw [List.mem_singleton.mp mem]
      exact entry_bound h.rank r

theorem Sized.bound (h : Sized Q s) : (encode Q s).length ≤ stateBound M Q := by
  refine pairBudget_le (core_length s.owner h.rank)
    (pairBudget_le (viewBudget_le ((Small.view h.rank).mono h.valid.used))
      (listBudget_le (by simpa using h.length) ?_))
  intro x hx
  obtain ⟨e, mem, rfl⟩ := List.mem_map.mp hx
  exact h.entries e mem

theorem sized_run (h : Sized Q s) (rs : List (Request (User M)))
    (room : s.log.length + rs.length ≤ Q+1) : Sized Q (Ledger.run s rs) := by
  induction rs generalizing s with
  | nil => exact h
  | cons r rs ih =>
    rw [List.length_cons] at room
    exact ih (h.after (by omega) r) (by rw [Ledger.log_length]; omega)

def advanceBounded (m q : Nat) (z req : Word) := (step m q z req).take (stateBound m q)

def run (m q anchor : Nat) (rs : List Word) :=
  rs.foldl (advanceBounded m q) (start m q anchor)

theorem advanceBounded_value (h : Sized Q s) (room : s.log.length ≤ Q) (r : Request (User M)) :
    advanceBounded M Q (encode Q s) (requestCode r) = encode Q (Ledger.step s r) := by
  rw [advanceBounded, step_value r h.valid (h.room room),
    List.take_of_length_le (h.after room r).bound]

theorem fold_value (h : Sized Q s) (rs : List (Request (User M)))
    (room : s.log.length + rs.length ≤ Q+1) :
    (rs.map requestCode).foldl (advanceBounded M Q) (encode Q s) =
      encode Q (Ledger.run s rs) := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    rw [List.length_cons] at room
    have next : s.log.length ≤ Q := by omega
    rw [List.map_cons, List.foldl_cons, advanceBounded_value h next r, Ledger.run_cons]
    exact ih (h.after next r) (by rw [Ledger.log_length]; omega)

theorem run_value (anchor : User M) (rs : List (Request (User M)))
    (bound : rs.length ≤ Q+1) :
    run M Q anchor.val (rs.map requestCode) = encode Q (Ledger.run (Ledger.init anchor) rs) := by
  rw [run, start_value, fold_value (sized_start Q anchor) rs (by simpa [Ledger.init])]

theorem check_run (anchor : User M) (rs : List (Request (User M)))
    (bound : rs.length ≤ Q+1) (k : Nat) :
    check (run M Q anchor.val (rs.map requestCode)) k = true ↔
      let s := Ledger.run (Ledger.init anchor) rs
      BeePred s.hist.dag k s.log := by
  have ok := sized_run (sized_start Q anchor) rs (by simpa [Ledger.init])
  rw [run_value anchor rs bound, check_value ok.valid ok.rank, Ledger.check_iff]

@[fun_prop] theorem stateBound_time {m : A → Nat} {q : A → Nat}
    (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) :
    ComputableInPolyTime (fun z ↦ stateBound (m z) (q z)) enc encUnary := by
  have first : ComputableInPolyTime (fun z ↦ eventBound (m z)) enc encUnary := by
    unfold eventBound pairBudget
    fun_prop
  have seen : ComputableInPolyTime (fun z ↦ viewBudget (q z)) enc encUnary := by
    unfold viewBudget listBudget
    fun_prop
  have core := ledgerBound_time hm hq first
  have log := Inspect.logBudget_time hm hq
  unfold stateBound pairBudget
  exact unary_add' (unary_add' (unary_mul' (.const 2) core) (.const 1))
    (unary_add' (unary_add' (unary_mul' (.const 2) seen) (.const 1)) log)

@[fun_prop] theorem advanceBounded_time {m : A → Nat} {q : A → Nat} {s : A → Word} {r : A → Word}
    (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary)
    (hs : ComputableInPolyTime s enc encBits)
    (hr : ComputableInPolyTime r enc encBits) :
    ComputableInPolyTime (fun z ↦ advanceBounded (m z) (q z) (s z) (r z)) enc encBits := by
  exact take_time (step_time hm hq hs hr) (stateBound_time hm hq)

@[fun_prop] theorem run_time {m q anchor : A → Nat} {rs : A → List Word}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (ha : ComputableInPolyTime anchor enc encUnary)
    (hr : ComputableInPolyTime rs enc (encList encBits)) :
    ComputableInPolyTime (fun z ↦ run (m z) (q z) (anchor z) (rs z)) enc encBits := by
  have old := ComputableInPolyTime.fst (encProd enc encBits) encBits
  have req := ComputableInPolyTime.snd (encProd enc encBits) encBits
  have next := advanceBounded_time (hm.comp old.fst') (hq.comp old.fst') old.snd' req
  exact foldlWith_of_bounded_growth (step := fun z ↦ advanceBounded (m z) (q z))
    id' hr (start_time hm hq ha) next (stateBound_time hm hq).polyBounded
    fun _ _ _ _ ↦ (List.length_take_le _ _).trans (Nat.le_add_left _ _)

end Proofs.BeeKEM.Variants.C1.D1Logic
