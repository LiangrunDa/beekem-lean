module

public import Proofs.BeeKEMVariants.D1.Tables.FlatOrder
public import Proofs.BeeKEMVariants.D1.Protocol.LogicLookup

@[expose] public section

namespace BeeKEMVariants.Dynamic.Flat
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Security.PPT (Word)
open Security.PPT.Frontier Security.PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {A : Type} {enc : A ↪ Word} {Q M n i j : Nat} {q : Fin Q}

variable {b : Nat} {g : Variants.C1.History (Fin M)} {db : Stage.Book Q M}
    {a : Variants.C1.Event (Fin M)} {r : Request (Fin M)} {creator : Fin M}

def fresh (m c : Nat) (xs : List Nat) :=
  construct m c xs.length (fun i ↦ decide (1 ≤ i) && decide (i < xs.length))
    (fun i ↦ leaf (xs.getD (i-xs.length) 0))

theorem fresh_value (q : Fin Q) (xs : List Nat) :
    fresh M q.val xs = encode (Q := Q) (M := M)
      ⟨xs.length, Roster.rebuild (Birth.tag Q M) (Birth.names M q) xs, Heap.parents xs.length⟩ := by
  unfold fresh Roster.rebuild
  apply construct_value (Finset.Subset.refl _)
  · intro i
    simp [Heap.parents]
  · intro i _
    rw [Roster.base,ref_leaf,List.getD_eq_getElem?_getD]

def reset (m b c : Nat) (w e : Word) :=
  let updated := publishMsg (m-1) b w (D1Logic.uid e) e
  fresh m c (listAt m b updated (D1Logic.slice b updated (eventId w)))

theorem reset_value (q : Fin Q) (o : Option (Fin M)) (a : Variants.C1.Event (Fin M))
    (lt : g.rank < b+2) :
    reset M b q.val (D1Logic.code b o g) (D1Logic.ev a) = encode (Stage.reset q g a) := by
  cases M with
  | zero => exact Fin.elim0 a.author
  | succ m =>
    simp only [reset, Nat.succ_sub_one, D1Logic.uid_ev, D1Logic.node_publish o a lt,
      D1Logic.rank_code, D1Logic.slice_code _ _ lt,
      listAt_value _ _ (D1Logic.Small.slice (g.publish a).dag lt), fresh_value]
    rfl

def publish (m b c : Nat) (db w e : Word) :=
  let old := sourceVersion b db w (D1Logic.uid e)
  if hasEvent old then edit m c (eventId w) (right old) (act b w (right old) e)
  else reset m b c w e

theorem publish_value (q : Fin Q) (o : Option (Fin M)) (cat : Stage.Catalog g db)
    (p : Roster.Permit g creator r a) (lt : g.rank < b+2) :
    publish M b q.val (book b db) (D1Logic.code b o g) (D1Logic.ev a) =
      encode (Stage.publish db q g a) := by
  simp only [publish,D1Logic.uid_ev,sourceVersion_value o db a.author lt.le,Stage.publish]
  cases h : Stage.sourceVersion db g a.author with
  | none =>
    simp only [hasEvent,maybeCode,absent,left_pair]
    exact reset_value q o a lt
  | some v =>
    have ok := cat.get h
    simp only [hasEvent,maybeCode,present,left_pair,right_pair,D1Logic.rank_code,act_value o a lt.le ok]
    exact edit_value q _ (Stage.Version.size ok) (Stage.edit_ok q p ok).2

def blank (m : Nat) : Word :=
  pack 0 (tab (width m) fun _ ↦ leaf 0) (viewCode ∅)

theorem blank_value (Q M : Nat) : blank M = encode (Stage.blank Q M) := rfl

def work (m b c : Nat) (db w d : Word) : Word :=
  if decide (D1Logic.kind d = 2) then publish m b c db w (right d) else blank m

theorem work_value (q : Fin Q) (o : Option (Fin M)) (idx : Stage.Index Q M) (u : Stage.Command M)
    (cat : Stage.Catalog idx.state.hist idx.book) (lt : idx.state.hist.rank < b+2) :
    work M b q.val (book b idx.book) (D1Logic.code b o idx.state.hist)
        (D1Port.decisionCode (idx.plan u)) = encode (idx.work q u) := by
  rw [work, D1Logic.Lookup.flag_value, Stage.Index.work]
  cases h : idx.event u with
  | none => exact blank_value _ _
  | some e =>
    obtain ⟨r,creator,_,p⟩ := Stage.Index.origin h
    have plan := Stage.Index.event_iff.mp h
    simp only [Option.isSome_some, ↓reduceIte,plan, ← D1Logic.decision_eq,D1Logic.decision,D1Logic.post,right_pair]
    exact publish_value q o cat p lt

variable {m k c : A → Nat} {u w e : A → Word} {xs : A → List Nat}

@[fun_prop] theorem fresh_time
    (hm : ComputableInPolyTime m enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary)
    (hxs : ComputableInPolyTime xs enc (encList encUnary)) :
    ComputableInPolyTime (fun z ↦ fresh (m z) (c z) (xs z)) enc encBits := by
  have p := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have n := length_list' hxs
  exact construct_time hm hc n (bool_and' (unary_le' (.const 1) i) (unary_lt' i (n.comp p)))
    (leaf_time (listGetDWithInput (hxs.comp p) (unary_sub' i (n.comp p)) 0))

@[fun_prop] theorem reset_time
    (hm : ComputableInPolyTime m enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (he : ComputableInPolyTime e enc encBits) :
    ComputableInPolyTime (fun z ↦ reset (m z) (k z) (c z) (w z) (e z)) enc encBits := by
  unfold reset
  fun_prop

@[fun_prop] theorem publish_time
    (hm : ComputableInPolyTime m enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary)
    (hu : ComputableInPolyTime u enc encBits)
    (hw : ComputableInPolyTime w enc encBits)
    (he : ComputableInPolyTime e enc encBits) :
    ComputableInPolyTime (fun z ↦ publish (m z) (k z) (c z) (u z) (w z) (e z)) enc encBits := by
  unfold publish
  fun_prop

@[fun_prop] theorem blank_time
    (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun z ↦ blank (m z)) enc encBits := by
  exact pack_time (.const 0) (tab_time (width_time hm) (.const (leaf 0))) (.const (viewCode ∅))

@[fun_prop] theorem work_time
    (hm : ComputableInPolyTime m enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary)
    (hu : ComputableInPolyTime u enc encBits)
    (hw : ComputableInPolyTime w enc encBits)
    (he : ComputableInPolyTime e enc encBits) :
    ComputableInPolyTime (fun z ↦ work (m z) (k z) (c z) (u z) (w z) (e z)) enc encBits := by
  unfold work
  fun_prop

end BeeKEMVariants.Dynamic.Flat
