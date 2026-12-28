module

public import Proofs.BeeKEM.PPT.Scalar.Assignment
public import Proofs.BeeKEM.PPT.Scalar.Replay
public import Proofs.BeeKEM.PPT.Frontier.LayerPatchRoute
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
public import Proofs.BeeKEM.PPT.Frontier.Issue

@[expose] public section

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

section
variable {P : Suite} {U : Type} [DecidableEq U]
    (keys : ℕ → P.PK × P.SK) (dummy : ℕ → P.PK) (coins : ℕ → P.PK → P.Coins)

def wrap (d n : ℕ) (qs : List P.PK) (x : Patch P) : Patch P :=
  let a := keys d
  let b := keys n
  let v := Version.wrap a.1 a.2 b.1 b.2 (Version.targets (dummy n) qs) (coins n)
  ⟨x.personal, v :: x.layers⟩

def direct (u : U) : Tree U P → Patch P
  | .node a b _ =>
    if a.key u = none then wrap keys dummy coins b.depth (a.depth+1) a.resolve (direct u b)
    else wrap keys dummy coins a.depth (a.depth+1) b.resolve (direct u a)
  | _ => ⟨(keys 0).1,[]⟩

theorem direct_eq (K : Keys P) (τ : Tape P) (u : U) (t : Tree U P)
    (publicAt : ∀ j, (keys j).1 = τ.key j) (privateAt : ∀ j, (keys j).2 = K.sk (τ.key j)) :
    direct keys τ.dummy τ.coins u t = (t.plan K u τ).path := by
  induction t with
  | node a b _ ha hb =>
    simp only [direct, Tree.plan, wrap, ha, hb, publicAt, privateAt]
    split <;> simp only [Plan.extend, Tree.plan_top]
  | _ => simp only [direct, Tree.plan, publicAt]
end

section
variable {P : Suite} {n : ℕ} (r : Pairs P n) (p : P.PK)

def lookup : Option P.SK :=
  ((List.finRange n).find? fun k ↦ decide (pubs r k = p)).map fun k ↦ (r k).2

theorem lookup_correct (K : Keys P) (valid : ∀ k, K.sk (r k).1 = (r k).2)
    (found : p ∈ List.ofFn (pubs r)) : lookup r p = some (K.sk p) := by
  obtain ⟨j, atJ⟩ := List.mem_ofFn.mp found
  unfold lookup
  cases hx : (List.finRange n).find? fun k ↦ decide (pubs r k = p) with
  | none => exact ((List.find?_eq_none.mp hx) j (List.mem_finRange _) (by simpa)).elim
  | some k =>
    have atK := List.find?_some hx
    have eq : (r k).1 = p := of_decide_eq_true atK
    rw [Option.map_some, ← valid k, eq]

end

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {m q h : ℕ}
    (S : Setup P bits) (z : ℕ) (hh : 0 < h)
    (i : Wide.Slot q) (w : Trial S z m q h) (r : Pairs (P z) (Wide.count m q h))

def localKeys (j : Wide.Slot q) (d : ℕ) :=
  if lt : d < h then r (Wide.code m q h (Wide.focus j ⟨d,lt⟩))
  else pair S z (w.1.2 j).1.2

def localTape (tab : Wide.Table (P z) m q h) (j : Wide.Slot q) : Tape (P z) where
  key d := (localKeys S z w r j d).1
  dummy d := dummyAt tab j (d-1)
  coins d p :=
    let l := if lt : d-1 < h then (⟨d-1,lt⟩ : Fin h) else ⟨0,hh⟩
    coin S z (((w.1.2 j).2 l).2 (recipient j tab p))

def boardAt (tab : Wide.Table (P z) m q h) (replace : Option (Patch (P z))) :
    Public.Inputs (User m) (P z) where
  initial x := oldTable r (Wide.init x)
  patch x op t :=
    let j := Repeated.slot q op
    let τ := localTape S z hh w r tab j
    let ordinary := direct (localKeys S z w r j) τ.dummy τ.coins x t
    if j = i then replace.getD ordinary else ordinary
  compromise _ ps := ps.map fun p ↦ (p, (lookup r p).getD (S.fill z))

def tags (q0 : (P z).PK) (j : Wide.Slot q) :=
  if j = i then q0 else (pair S z (w.1.2 j).1.1).1

def reply (p : Public.Root (User m) (P z)) : Bits (bits z) :=
  let j := Repeated.slot q p.op
  if j = i then S.pad z else
    S.enc z ((P z).share (localKeys S z w r j p.tree.depth).1 (pair S z (w.1.2 j).1.1).2)

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {m q h : ℕ}

section
variable {P : Suite} (i : Wide.Slot q) (r : Pairs P (Wide.count m q h))

def overlay (d : ℕ) (f : Fin h → P.PK) (p : P.PK) : Wide.Table P m q h
  | .inr (.inr (j,x)) =>
    if j = i then
      Fin.snoc (α := fun _ : Fin (h+1) ↦ P.PK) f p (turn (h+1) (h-d) x.castSucc)
    else oldTable r (Wide.focus j x)
  | x => oldTable r x

def agrees (j : Wide.Slot q) (x y : Wide.Table P m q h) :=
  ∀ s, old j s → x s = y s

theorem agrees.prior {j : Wide.Slot q} {x y : Wide.Table P m q h} (a : agrees j x y) :
    Wide.prior j x = Wide.prior j y :=
  funext fun _ ↦ a _ (limit_old _ _)

theorem agrees.recipient {j : Wide.Slot q} {x y : Wide.Table P m q h} (a : agrees j x y)
    (p : P.PK) : Wide.recipient j x p = Wide.recipient j y p := by
  simp only [Wide.recipient, Wide.lookup, a.prior]

theorem agrees.dummy {j : Wide.Slot q} {x y : Wide.Table P m q h} (a : agrees j x y)
    (n : ℕ) : dummyAt x j n = dummyAt y j n := by
  unfold dummyAt
  split <;> exact a _ (by trivial)

end

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ) (hh : 0 < h)
    (i : Wide.Slot q) (w : Trial S z m q h) (a : Front S z m q h) (d : ℕ) (u : Back S z m q h)

theorem overlay_eq :
    overlay i (pool S z a) d (pubs (line S z u)) (pair S z u.1).1 =
    Wide.table (sheet S z i w a d u) := by
  funext x
  rcases x with x | ⟨j,l⟩ | ⟨j,l⟩
  · rfl
  · rfl
  by_cases eq : j = i
  · subst j
    simp only [overlay, ↓reduceIte]
    let φ := fun t ↦ (pair S z t).1
    let y := Fin.snoc (α := fun _ : Fin (h+1) ↦ Bits (S.pairs z).length) u.2.1 u.1
    have ext (s : Fin (h+1)) : Fin.snoc (α := fun _ : Fin (h+1) ↦ (P z).PK)
        (pubs (line S z u)) (pair S z u.1).1 s = φ (y s) := by
      induction s using Fin.lastCases with
      | last => simp only [y, Fin.snoc_last]; rfl
      | cast x => simp only [y, Fin.snoc_castSucc]; rfl
    rw [ext]
    have step := congrArg φ (spine_read u d l.castSucc).symm
    refine step.trans ?_
    simp only [atDepth, Fin.val_castSucc, l.isLt, ↓reduceDIte, sheet, world, sample, plant, late,
      Wide.table, atFocus, Function.comp_apply, ↓reduceIte]
    rfl
  · simp only [overlay, eq, ↓reduceIte, oldTable, sheet, world, sample, plant, late, early,
      Wide.table, atFocus, Function.comp_apply, Wide.focus, pool, pubs]

theorem pre_agrees {j : Wide.Slot q} (earlier : j < i) :
    agrees j (oldTable (pool S z a)) (Wide.table (sheet S z i w a d u)) := by
  intro x oldX
  have oldi : old i x := by
    rcases x with _ | ⟨x,l⟩ | ⟨x,l⟩
    · trivial
    · trivial
    · exact lt_trans (show x < j from oldX) earlier
  exact congrArg Prod.fst (sheet_old S z i w a d u x oldi).symm

theorem local_fresh {j : Wide.Slot q} (away : j ≠ i) (n : ℕ) :
    localKeys S z w (pool S z a) j n = fresh S z j (plant S z i w a d u).1 n := by
  by_cases hn : n < h <;>
    simp [localKeys, fresh, hn, plant, late, early, away, atFocus, Wide.focus, pool]

theorem local_key {j : Wide.Slot q} (away : j ≠ i) (n : ℕ) :
    (localKeys S z w (pool S z a) j n).1 =
      (Wide.tape hh (sheet S z i w a d u) j).key n := by
  rw [local_fresh S z i w a d u away]
  exact fresh_key S z hh j _ n

theorem local_secret {j : Wide.Slot q} (away : j ≠ i) (n : ℕ) :
    (localKeys S z w (pool S z a) j n).2 =
      (S.K z).sk ((Wide.tape hh (sheet S z i w a d u) j).key n) := by
  rw [← local_key S z hh i w a d u away n, local_fresh S z i w a d u away]
  exact (fresh_pair S z j _ n).symm

theorem local_tags :
    tags S z i w (pair S z a.1).1 = Wide.Derived.tags (sheet S z i w a d u) := by
  funext j
  by_cases eq : j = i
  · subst j
    simp only [tags, ↓reduceIte, sheet_tag]
  · simp [tags, Wide.Derived.tags, sheet, world, sample, plant, late, early, eq]

theorem local_reply :
    reply S z i w (pool S z a) = other S z hh i (plant S z i w a d u).1 := by
  funext p
  by_cases e : Repeated.slot q p.op = i
  · simp only [reply, other, localRead, e, ↓reduceIte]
  · simp only [reply, other, localRead, e, ↓reduceIte, inputs, Data.publicInputs, board, generate,
      Tree.plan_top, local_key S z hh i w a d u e]
    simp only [plant, late, early, e, ↓reduceIte]
    rfl

theorem local_coin {j : Wide.Slot q} (away : j ≠ i) {tab : Wide.Table (P z) m q h}
    (agree : agrees j tab (Wide.table (sheet S z i w a d u))) :
    (localTape S z hh w (pool S z a) tab j).coins =
      (Wide.tape hh (sheet S z i w a d u) j).coins := by
  funext n p
  by_cases lt : n-1 < h <;>
    simp only [localTape, Wide.tape, lt, ↓reduceDIte, agree.recipient, sheet, world, sample,
      plant, late, early, away, ↓reduceIte, Function.comp_apply]

theorem local_initial (tab : Wide.Table (P z) m q h) (replacement : Option (Patch (P z))) :
    (boardAt S z hh i w (pool S z a) tab replacement).initial =
      (inputs S z hh (plant S z i w a d u).1).initial := rfl

theorem local_patch (x : User m) (op : ℕ) (t : Tree (User m) (P z))
    (away : Repeated.slot q op ≠ i)
    (tab : Wide.Table (P z) m q h) (replacement : Option (Patch (P z)))
    (agree : agrees (Repeated.slot q op) tab (Wide.table (sheet S z i w a d u))) :
    (boardAt S z hh i w (pool S z a) tab replacement).patch x op t =
      (inputs S z hh (plant S z i w a d u).1).patch x op t := by
  let j := Repeated.slot q op
  let τ := Wide.tape hh (sheet S z i w a d u) j
  have dum : (localTape S z hh w (pool S z a) tab j).dummy = τ.dummy :=
    funext fun _ ↦ agree.dummy _
  dsimp only [j] at dum
  simp only [boardAt, away, ↓reduceIte, dum, local_coin S z hh i w a d u away agree]
  exact direct_eq _ (S.K z) τ x t (local_key S z hh i w a d u away)
    (local_secret S z hh i w a d u away)

theorem local_held (x : User m) (ps : List (P z).PK)
    (tab : Wide.Table (P z) m q h) (replacement : Option (Patch (P z)))
    (known : ∀ p ∈ ps, p ∈ List.ofFn (pubs (pool S z a))) :
    (boardAt S z hh i w (pool S z a) tab replacement).compromise x ps =
      (inputs S z hh (plant S z i w a d u).1).compromise x ps := by
  simp only [boardAt, inputs, Data.publicInputs, board, generate]
  refine List.map_congr_left fun p mem ↦ ?_
  rw [lookup_correct (pool S z a) p (S.K z) (fun _ ↦ S.pointwise z _) (known p mem), Option.getD_some]

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

abbrev Sender (P : Suite) (m : ℕ) := User m × Tree (User m) P
abbrev Saved (P : Suite) (m q h : ℕ) :=
  P.PK × Pairs P (Wide.count m q h) × Option (Sender P m)

variable {m q h : ℕ}
section
variable {P : Suite} {b N : ℕ}
    (I : Public.Inputs (User m) P) (k : ℕ) (i : Wide.Slot q)
    (t : ℕ → Bits b) (pad : Bits b) (out : Public.Root (User m) P → Bits b)

def inspect (s : Public.State (User m) P) (r : Request (User m)) : Option (Sender P m) :=
  match s.1,r with
  | some g, .update x =>
    if g.rank = i.val+1 ∧ ((g.tree x).key x).isSome then some (x,g.tree x) else none
  | _, _ => none

def seek (s : Public.State (User m) P) :
    Strategy (User m) (Controller.Reply b (Reply (User m) P)) → Option (Sender P m)
  | .stop _ => none
  | .ask r next =>
    match inspect i s r with
    | some p => some p
    | none =>
      let ans := I.plain k s r
      (Public.move i.val t pad pad out false r ans).bind fun b ↦
        seek ans.state (next b.2)

def ready (r : Pairs P N) (s : Public.State (User m) P) : Request (User m) → Bool
  | .compromise x => (I.retained s.1 k x).all fun p ↦ decide (p ∈ List.ofFn (pubs r))
  | _ => true

def finish (r : Pairs P N) (y : Bits b) (passed : Bool) (s : Public.State (User m) P) :
    Strategy (User m) (Controller.Reply b (Reply (User m) P)) → Option (Transcript (User m))
  | .stop v => if passed then some ⟨Public.graph s, [], v, false⟩ else none
  | .ask req next =>
    if ready I k r s req then
      let ans := I.plain k s req
      (Public.move i.val t pad y out passed req ans).bind fun b ↦
        (finish r y b.1 ans.state (next b.2)).map fun tr ↦ tr.record req ans
    else none
end

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ) (hh : 0 < h)
    (A : Wide.Derived.Tagged (P z) (bits z) m q) (k : ℕ) (i : Wide.Slot q)
    (w : Trial S z m q h)

def pre (Q : (P z).PK) (r : Pairs (P z) (Wide.count m q h)) :=
  let I := boardAt S z hh i w r (oldTable r) none
  let B := A (tags S z i w Q)
  seek I k i (Position.extend w.2 (S.pad z)) (S.pad z) (reply S z i w r)
    (none, ∅) (B (.inl (.ready I.initial)))

def choose (Q : (P z).PK) (r : Pairs (P z) (Wide.count m q h)) :
    Saved (P z) m q h × (Index m q h → Fin h) :=
  let x := pre S z hh A k i w Q r
  let v := match x with
    | none => fun _ ↦ ⟨0,hh⟩
    | some (owner,t) =>
      if ok : t.depth ≤ h then picks i r owner t hh ok else fun _ ↦ ⟨0,hh⟩
  ((Q,r,x),v)

def post (x : Saved (P z) m q h) (f : Fin h → (P z).PK) (p : (P z).PK)
    (C : Index m q h → (P z).CT) (y : Bits (bits z)) : Bool :=
  let Q := x.1
  let r := x.2.1
  match x.2.2 with
  | none => false
  | some (owner,t) =>
    if ok : t.depth ≤ h then
      let msg := rebuild r f p C t.depth (batch i r owner t ok)
      let I := boardAt S z hh i w r (overlay i r t.depth f p) (some msg)
      let B := A (tags S z i w Q)
      Wide.judge k (finish I k i (Position.extend w.2 (S.pad z)) (S.pad z)
        (reply S z i w r) r y false (none,∅) (B (.inl (.ready I.initial))))
    else false

def program : Scheme (P z) h m q (bits z) (Saved (P z) m q h) where
  plan := choose S z hh A k i w
  run x f p C y := if post S z hh A k i w x f p C y then 1 else 0

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Assignment (poolPublic poolPublic_value poolPublic_time)

def rotated (h d j : ℕ) (f p : Word) :=
  let x := (j+(h-d)) % (h+1)
  if x < h then Fields.get f x else p

def replace (m q h i d : ℕ) (table f p : Word) :=
  let start := focusId m q h i 0
  tab (len table) fun a ↦
    if start ≤ a ∧ a < start+h then rotated h d (a-start) f p
    else Fields.get table a

section
variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (W : Wire P) (z : ℕ)
    {m q h : ℕ} (r : Pairs (P z) (Wide.count m q h))
    (i : Wide.Slot q) (d : ℕ) (f : Fin h → (P z).PK) (p : (P z).PK)

def poolCode := arr (fun k ↦ pairCode S W z (r k))

theorem old_value : poolPublic (poolCode S W z r) = publicCode W z (allKeys (oldTable r)) := by
  have eq : allKeys (oldTable r) = pubs r := by
    funext a
    simp only [allKeys, oldTable, Equiv.apply_symm_apply]
  rw [eq]
  exact poolPublic_value S W z r

theorem rotated_value (j : Fin h) :
    rotated h d j.val (publicCode W z f) (W.pk z p) =
    W.pk z (Fin.snoc (α := fun _ : Fin (h+1) ↦ (P z).PK) f p
      (Record.Original.turn (h+1) (h-d) j.castSucc)) := by
  have e : (Record.Original.turn (h+1) (h-d) j.castSucc).val = (j.val+(h-d))%(h+1) := by
    rw [Record.Original.turn, dite_eq_left (Nat.succ_pos h)]
    change (j.val + ((h-d) % (h+1))) % (h+1) = _
    rw [Nat.mod_eq_of_lt (by omega : h-d < h+1)]
  rw [rotated, ← e]
  generalize Record.Original.turn (h+1) (h-d) j.castSucc = x
  induction x using Fin.lastCases with
  | last => simp
  | cast x => simp only [Fin.val_castSucc, x.isLt, ↓reduceIte, publicCode, get_arr, Fin.snoc_castSucc]

theorem replace_value :
    replace m q h i.val d (poolPublic (poolCode S W z r)) (publicCode W z f) (W.pk z p) =
      publicCode W z (allKeys (overlay i r d f p)) := by
  rw [old_value, replace, publicCode, len_arr]
  apply tab_eq
  intro a
  obtain ⟨x,rfl⟩ := (Wide.code m q h).surjective a
  simp only [get_arr, allKeys, Equiv.symm_apply_apply]
  by_cases prev : old i x
  · have prior := (prior_iff i x).mpr prev
    rw [ite_eq_right (fun hx ↦ (not_le_of_gt prior) hx.1)]
    rcases x with _ | ⟨_,_⟩ | ⟨s,l⟩
    · rfl
    · rfl
    · change s < i at prev
      rw [overlay, ite_eq_right prev.ne]
      rfl
  rcases x with _ | ⟨_,_⟩ | ⟨s,l⟩
  · exact (prev trivial).elim
  · exact (prev trivial).elim
  change ¬s < i at prev
  change (if focusId m q h i.val 0 ≤ (Wide.code m q h (Wide.focus s l)).val ∧
    (Wide.code m q h (Wide.focus s l)).val < focusId m q h i.val 0 + h then
    rotated h d ((Wide.code m q h (Wide.focus s l)).val - focusId m q h i.val 0)
      (publicCode W z f) (W.pk z p)
    else W.pk z (oldTable r (Wide.focus s l))) =
    W.pk z (overlay i r d f p (Wide.focus s l))
  rw [focus_id, Wide.focus, overlay]
  by_cases same : s = i
  · subst s
    rw [ite_eq_left rfl, ite_eq_left (by simp [focusId]; omega), show
      focusId m q h i.val l.val - focusId m q h i.val 0 = l.val by simp [focusId]; omega]
    exact rotated_value W z d f p l
  · have lt : i.val+1 ≤ s.val := lt_of_le_of_ne (not_lt.mp prev) (Ne.symm same)
    have far := Nat.mul_le_mul_right h lt
    rw [Nat.succ_mul] at far
    rw [ite_eq_right same, ite_eq_right (by unfold focusId; omega)]
    rfl

end
section
variable {A : Type} {enc : A ↪ Word} {m q h i d j : A → ℕ}
    {table f p : A → Word}

theorem rotated_time (hh : ComputableInPolyTime h enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hf : ComputableInPolyTime f enc encBits) (hp : ComputableInPolyTime p enc encBits) :
    ComputableInPolyTime (fun a ↦ rotated (h a) (d a) (j a) (f a) (p a)) enc encBits := by
  have x := unary_mod' (unary_add' hj (unary_sub' hh hd)) (unary_add' hh (.const 1))
  exact (unary_lt' x hh).ite_decide (get_time hf x) hp

theorem replace_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime table enc encBits)
    (hf : ComputableInPolyTime f enc encBits) (hp : ComputableInPolyTime p enc encBits) :
    ComputableInPolyTime (fun a ↦ replace (m a) (q a) (h a) (i a) (d a)
      (table a) (f a) (p a)) enc encBits := by
  refine tab_time (len_time ht) ?_
  have b := ComputableInPolyTime.fst enc encUnary
  have a := ComputableInPolyTime.snd enc encUnary
  have start := (focusId_time hm hq hh hi (.const 0)).comp b
  have test := decide_and (unary_le' start a) (unary_lt' a (unary_add' start (hh.comp b)))
  have current := rotated_time (hh.comp b) (hd.comp b) (unary_sub' a start) (hf.comp b) (hp.comp b)
  exact test.ite_decide current (get_time (ht.comp b) a)

end
end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open TrialTape (fetch fields fetch_time fetch_join join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

def slips (S : Setup P bits) (m q r : ℕ → ℕ) (z : ℕ) (ω : Word) (i j x : ℕ) :=
  fetch (Wide.count (m z) (q z) (Varying.height q z)) (q z) (Varying.height q z)
    (bits z) (S.pairs z).length (S.coins z).length (r z) ω i j x

def keyAt (z : ℕ) (ω pairs : Word) (i j : ℕ) :=
  if j < Varying.height q z then Fields.get pairs (focusId (m z) (q z) (Varying.height q z) i j)
  else
    let k := p.program.pair (z,(slips S m q r z ω i 0 0).2.1.2)
    Fields.pair k.1 k.2

def tagAt (z : ℕ) (ω : Word) (i : ℕ) :=
  p.program.pair (z,(slips S m q r z ω i 0 0).2.1.1)

def labels (z i : ℕ) (ω Q : Word) :=
  tab (q z+1) fun j ↦ if j = i then Q else (tagAt p z ω j).1

def client (S : Setup P bits) (m q r : ℕ → ℕ) (z : ℕ) (ω : Word) :=
  (slips S m q r z ω 0 0 0).1.1

section
variable (z : ℕ) (a : Bits (r z)) (w : Record.Original.Trial S z (m z) (q z) (Varying.height q z))
    (j : Wide.Slot (q z)) (x : Pairs (P z) (Wide.count (m z) (q z) (Varying.height q z)))

theorem slips_value (l : Fin (Varying.height q z)) (k : Fin (Wide.count (m z) (q z) (Varying.height q z))) :
    slips S m q r z (join S z a w) j.val l.val k.val = fields a w j l k :=
  fetch_join S z a w j l k

theorem first_value :
    slips S m q r z (join S z a w) j.val 0 0 =
      fields a w j ⟨0, Varying.positive q z⟩ ⟨0,by simp [Wide.count]⟩ :=
  slips_value z a w j ⟨0, Varying.positive q z⟩ ⟨0, by simp [Wide.count]⟩

theorem keyAt_value (l : ℕ) :
    keyAt p z (join S z a w) (poolCode S W z x) j.val l =
      pairCode S W z (localKeys S z w x j l) := by
  by_cases lt : l < Varying.height q z
  · rw [keyAt, ite_eq_left lt, poolCode, localKeys, dite_eq_left lt,
      ← focus_id (m z) j ⟨l,lt⟩, get_arr]
  · simp only [keyAt, ite_eq_right lt, first_value, fields, localKeys, pairCode]
    rw [p.good.keys z (w.1.2 j).1.2, dite_eq_right lt]
    rfl

theorem tagAt_value :
    tagAt p z (join S z a w) j.val =
      (W.pk z (Record.Original.pair S z (w.1.2 j).1.1).1,
        message S z (Record.Original.pair S z (w.1.2 j).1.1).2) := by
  simp only [tagAt, first_value, fields]
  exact p.good.keys z _

theorem labels_value (Q : (P z).PK) :
    labels p z j.val (join S z a w) (W.pk z Q) = publicCode W z (tags S z j w Q) := by
  apply tab_eq
  intro i
  simp only [tagAt_value, Record.Original.tags, Fin.val_inj]
  split <;> rfl

theorem client_value : client S m q r z (join S z a w) = List.ofFn a := by
  exact congrArg (fun v ↦ v.1.1) (first_value z a w 0)

end

section
variable {A : Type} {enc : A ↪ Word} {z i j x : A → ℕ} {ω pairs Q : A → Word}

include p in
theorem slips_time (hz : ComputableInPolyTime z enc encUnary)
    (hw : ComputableInPolyTime ω enc encBits) (hi : ComputableInPolyTime i enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a ↦ slips S m q r (z a) (ω a) (i a) (j a) (x a)) enc TrialTape.code :=
  fetch_time p p.size.height hz hw hi hj hx

theorem keyAt_time (hz : ComputableInPolyTime z enc encUnary)
    (hw : ComputableInPolyTime ω enc encBits) (hr : ComputableInPolyTime pairs enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a ↦ keyAt p (z a) (ω a) (pairs a) (i a) (j a)) enc encBits := by
  have h := p.size.height.comp hz
  have ix := focusId_time (p.size.members.comp hz) (p.size.queries.comp hz) h hi hj
  have y := slips_time p hz hw hi (.const 0) (.const 0)
  have k := p.good.time.pair.comp (hz.prod y.snd'.fst'.snd')
  exact (unary_lt' hj h).ite_decide (get_time hr ix) (pair_time k.fst' k.snd')

theorem tagAt_time (hz : ComputableInPolyTime z enc encUnary)
    (hw : ComputableInPolyTime ω enc encBits) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ tagAt p (z a) (ω a) (i a)) enc (encProd encBits encBits) :=
  p.good.time.pair.comp (hz.prod (slips_time p hz hw hi (.const 0) (.const 0)).snd'.fst'.fst')

theorem labels_time (hz : ComputableInPolyTime z enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hw : ComputableInPolyTime ω enc encBits)
    (hQ : ComputableInPolyTime Q enc encBits) :
    ComputableInPolyTime (fun a ↦ labels p (z a) (i a) (ω a) (Q a)) enc encBits := by
  refine tab_time (unary_add' (p.size.queries.comp hz) (.const 1)) ?_
  have b := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  exact (j.decide_eq' (hi.comp b)).ite_decide (hQ.comp b)
    (tagAt_time p (hz.comp b) (hw.comp b) j).fst'

include p in
theorem client_time (hz : ComputableInPolyTime z enc encUnary) (hw : ComputableInPolyTime ω enc encBits) :
    ComputableInPolyTime (fun a ↦ client S m q r (z a) (ω a)) enc encBits :=
  (slips_time p hz hw (.const 0) (.const 0) (.const 0)).fst'.fst'

end

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open TrialTape (fetch fields fetch_time fetch_join join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

def cell (z i j : ℕ) (ω table lo hi pk : Word) :=
  let pos := layerRecipient (m z) (q z) (Varying.height q z) i table pk
  let randomness := (slips S m q r z ω i j pos).2.2.1.2
  let shared := p.program.share (z,pk,right lo)
  Fields.pair pk (p.program.encrypt (((z,right hi),shared),randomness))

def wrapped (z i j u : ℕ) (ω pairs table t : Word) :=
  let lo := keyAt p z ω pairs i j
  let hi := keyAt p z ω pairs i (j+1)
  let spare := Fields.get table (spareId (m z) (Varying.height q z) i j)
  let targets := targetList spare (treeSibling u j t)
  let cells := (Fields.list targets).map (cell p z i j ω table lo hi)
  Fields.pair (left hi) (Fields.pair (left lo) (encList encBits cells))

section
variable (z : ℕ) (a : Bits (r z)) (w : Record.Original.Trial S z (m z) (q z) (Varying.height q z))
    (i : Wide.Slot (q z)) (j : ℕ)
    (x : Pairs (P z) (Wide.count (m z) (q z) (Varying.height q z)))
    (T : Wide.Table (P z) (m z) (q z) (Varying.height q z))

theorem cell_value (lo hi : (P z).PK × (P z).SK) (pk : (P z).PK) (lt : j < Varying.height q z) :
    cell p z i.val j (join S z a w) (publicCode W z (allKeys T)) (pairCode S W z lo)
      (pairCode S W z hi) (W.pk z pk) =
    Fields.pair (W.pk z pk) (W.ct z ((P z).enc ((P z).share pk lo.2) hi.2
      ((localTape S z (Varying.positive q z) w x T i).coins (j+1) pk))) := by
  simp only [cell, pairCode, right_pair, layerRecipient_value]
  rw [show slips S m q r z (join S z a w) i.val j (recipient i T pk).val =
      fields a w i ⟨j,lt⟩ (recipient i T pk) from slips_value z a w i ⟨j,lt⟩ _]
  simp only [fields, localTape, Nat.add_sub_cancel, dite_eq_left lt]
  rw [p.good.share z pk lo.2, p.good.encrypt z, Setup.enc, Equiv.symm_apply_apply]
  rfl

theorem wrapped_value (u : User (m z)) (t : Tree (User (m z)) (P z)) (lt : j < Varying.height q z) :
    let l := localKeys S z w x i j
    let b := localKeys S z w x i (j+1)
    let τ := localTape S z (Varying.positive q z) w x T i
    wrapped p z i.val j u.val (join S z a w) (poolCode S W z x) (publicCode W z (allKeys T))
      (treeCode W z t) =
    versionCode W z (Version.wrap l.1 l.2 b.1 b.2 (layerPeers t u τ j) (τ.coins (j+1))) := by
  have spare : Fields.get (publicCode W z (allKeys T))
      (spareId (m z) (Varying.height q z) i.val j) =
      W.pk z ((localTape S z (Varying.positive q z) w x T i).dummy (j+1)) := by
    rw [← spare_id (m z) i ⟨j,lt⟩, publicCode, get_arr, allKeys, Equiv.symm_apply_apply]
    simp only [localTape, Nat.add_sub_cancel, dummyAt, dite_eq_left lt]
  dsimp only
  simp only [wrapped, keyAt_value, spare, treeSibling_value, TreeStack.keys, targetList_value,
    TreeStack.bits_list, List.map_map, Version.wrap, versionCode, layerPeers]
  simp only [Function.comp_def, cell_value p z a w i j x T _ _ _ lt]
  simp only [pairCode, left_pair]

end

section
variable {A : Type} {enc : A ↪ Word} {z i j u : A → ℕ} {ω table lo high pk pairs t : A → Word}

theorem cell_time (hz : ComputableInPolyTime z enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hw : ComputableInPolyTime ω enc encBits) (ht : ComputableInPolyTime table enc encBits)
    (hl : ComputableInPolyTime lo enc encBits) (hb : ComputableInPolyTime high enc encBits)
    (hk : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun a ↦ cell p (z a) (i a) (j a) (ω a) (table a) (lo a) (high a) (pk a))
      enc encBits := by
  have pos := layerRecipient_time (p.size.members.comp hz) (p.size.queries.comp hz)
    (p.size.height.comp hz) hi ht hk
  have coin := (slips_time p hz hw hi hj pos).snd'.snd'.fst'.snd'
  have shared := p.good.time.share.comp (hz.prod (hk.prod (right_time hl)))
  exact pair_time hk (p.good.time.encrypt.comp (((hz.prod (right_time hb)).prod shared).prod coin))

theorem wrapped_time (hz : ComputableInPolyTime z enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hu : ComputableInPolyTime u enc encUnary)
    (hw : ComputableInPolyTime ω enc encBits) (hr : ComputableInPolyTime pairs enc encBits)
    (hb : ComputableInPolyTime table enc encBits) (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun a ↦ wrapped p (z a) (i a) (j a) (u a) (ω a) (pairs a) (table a) (t a))
      enc encBits := by
  have lo := keyAt_time p hz hw hr hi hj
  have up := keyAt_time p hz hw hr hi (unary_add' hj (.const 1))
  have spare := get_time hb (spareId_time (p.size.members.comp hz) (p.size.height.comp hz) hi hj)
  have peers := targetList_time spare (treeSibling_time hu hj ht)
  have b := ComputableInPolyTime.fst enc encBits
  have each := cell_time p (hz.comp b) (hi.comp b) (hj.comp b) (hw.comp b) (hb.comp b)
    (lo.comp b) (up.comp b) (ComputableInPolyTime.snd enc encBits)
  have cells := mapWith each id' ((Decoder.list Decoder.bits).computableInPolyTime.comp peers)
  exact pair_time (left_time up) (pair_time (left_time lo) (cells.of_enc_eq fun _ ↦ rfl))

end

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open TrialTape (fetch fields fetch_time fetch_join join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

def ordinary (z i u : ℕ) (ω pairs table t : Word) :=
  let layers := (List.range (treeDepth t)).map (fun j ↦ wrapped p z i j u ω pairs table t)
  Fields.pair (left (keyAt p z ω pairs i 0)) (encList encBits layers.reverse)

def update (z i op u : ℕ) (ω pairs table t : Word) (post : Bool) (msg : Word) :=
  let j := rowSlot (q z) op
  if j = i ∧ post = true then msg else ordinary p z j u ω pairs table t

section
variable (z : ℕ) (a : Bits (r z)) (w : Record.Original.Trial S z (m z) (q z) (Varying.height q z))
    (i : Wide.Slot (q z))
    (x : Pairs (P z) (Wide.count (m z) (q z) (Varying.height q z)))
    (T : Wide.Table (P z) (m z) (q z) (Varying.height q z))
    (valid : ∀ k, (S.K z).sk (x k).1 = (x k).2)

theorem height (g : Public.Group (User (m z)) (P z)) (u : User (m z))
    (bound : g.rank < q z + 2) : (g.tree u).depth ≤ Varying.height q z := by
  have sub : g.inbox u ⊆ Finset.range g.rank :=
    fun _ member ↦ Finset.mem_range.mpr (lt_nextId (g.sub u member))
  have size : addCountOn g.net (g.inbox u) ≤ g.rank :=
    (Finset.card_filter_le _ _).trans ((Finset.card_le_card sub).trans_eq (Finset.card_range _))
  refine (depth_materialize ..).trans ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_)
  rw [Varying.height, pow_succ]
  have power := Nat.le_pow_clog (by decide : 1 < 2) (q z+2)
  omega

include valid

theorem ordinary_value (u : User (m z)) (t : Tree (User (m z)) (P z)) (pf : t.Perfect)
    (depth : t.depth ≤ Varying.height q z) :
    let τ := localTape S z (Varying.positive q z) w x T i
    ordinary p z i.val u.val (join S z a w) (poolCode S W z x) (publicCode W z (allKeys T))
      (treeCode W z t) =
    patchCode W z (Record.Original.direct (localKeys S z w x i) τ.dummy τ.coins u t) := by
  intro τ
  have priv : ∀ j, (localKeys S z w x i j).2 = (S.K z).sk (τ.key j) := by
    intro j
    change (localKeys S z w x i j).2 = (S.K z).sk (localKeys S z w x i j).1
    rw [localKeys]
    split
    · exact (valid _).symm
    · exact (S.pointwise z _).symm
  rw [Record.Original.direct_eq _ (S.K z) τ u t (fun _ ↦ rfl) priv]
  simp only [ordinary, treeDepth_value, keyAt_value, pairCode, left_pair, patchCode, Tree.plan_personal]
  apply congrArg (Fields.pair _)
  apply congrArg (encList encBits)
  apply List.reverse_inj.mp
  rw [List.reverse_reverse, ← List.map_reverse]
  apply List.ext_getElem?
  intro j
  by_cases small : j < t.depth
  · rw [List.getElem?_map, List.getElem?_range small, List.getElem?_map,
      plan_layer pf _ _ _ small, Option.map_some, Option.map_some,
      wrapped_value p z a w i j x T u t (small.trans_le depth)]
    rw [← priv, ← priv]
    rfl
  · rw [List.getElem?_eq_none (by simp; omega),
      List.getElem?_eq_none (by simp [Tree.plan_length pf]; omega)]

theorem update_value (g : Public.Group (User (m z)) (P z)) (u : User (m z))
    (bound : g.rank < q z + 2) (msg : Option (Patch (P z))) :
    update p z i.val g.rank u.val (join S z a w) (poolCode S W z x)
      (publicCode W z (allKeys T)) (treeCode W z (g.tree u)) msg.isSome
      ((msg.map (patchCode W z)).getD []) =
    patchCode W z ((boardAt S z (Varying.positive q z) i w x T msg).patch u g.rank (g.tree u)) := by
  simp only [update, rowSlot_value, Fin.val_inj, boardAt,
    ordinary_value p z a w _ x T valid u (g.tree u) (materialize_fits _ _).perfect (height z g u bound)]
  cases msg <;> by_cases hit : Repeated.slot (q z) g.rank = i <;> simp [hit]

end

section
variable {A : Type} {enc : A ↪ Word} {z i op u : A → ℕ} {ω table pairs t msg : A → Word}
    {post : A → Bool}

theorem ordinary_time (hz : ComputableInPolyTime z enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hu : ComputableInPolyTime u enc encUnary)
    (hw : ComputableInPolyTime ω enc encBits) (hr : ComputableInPolyTime pairs enc encBits)
    (hb : ComputableInPolyTime table enc encBits) (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun a ↦ ordinary p (z a) (i a) (u a) (ω a) (pairs a) (table a) (t a))
      enc encBits := by
  have b := ComputableInPolyTime.fst enc encUnary
  have layer := wrapped_time p (hz.comp b) (hi.comp b) (ComputableInPolyTime.snd enc encUnary)
    (hu.comp b) (hw.comp b) (hr.comp b) (hb.comp b) (ht.comp b)
  have layers := (listReverse encBits).comp (mapWith layer id' (unary_range' (treeDepth_time ht)))
  exact pair_time (left_time (keyAt_time p hz hw hr hi (.const 0))) (layers.of_enc_eq fun _ ↦ rfl)

theorem update_time (hz : ComputableInPolyTime z enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (ho : ComputableInPolyTime op enc encUnary)
    (hu : ComputableInPolyTime u enc encUnary) (hw : ComputableInPolyTime ω enc encBits)
    (hr : ComputableInPolyTime pairs enc encBits) (hb : ComputableInPolyTime table enc encBits)
    (ht : ComputableInPolyTime t enc encBits) (hf : ComputableInPolyTime post enc encBool)
    (hm : ComputableInPolyTime msg enc encBits) :
    ComputableInPolyTime (fun a ↦ update p (z a) (i a) (op a) (u a) (ω a) (pairs a)
      (table a) (t a) (post a) (msg a)) enc encBits := by
  have j := rowSlot_time (p.size.queries.comp hz) ho
  have use := decide_and (j.decide_eq' hi) (hf.decide_eq' (.const true))
  exact use.ite_decide hm (ordinary_time p hz j hu hw hr hb ht)

end
end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

end
