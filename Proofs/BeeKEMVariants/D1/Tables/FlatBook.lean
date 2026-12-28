module

public import Proofs.BeeKEMVariants.D1.Tables.FlatPublish

@[expose] public section

namespace BeeKEMVariants.Dynamic.Flat
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Security.PPT (Word)
open Security.PPT.Frontier Security.PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {A : Type} {enc : A ↪ Word} {Q M n i j : Nat} {q : Fin Q}

variable {b : Nat}

def initial (m b : Nat) : Word := tab (b+2) fun _ ↦ blank m

def write (b : Nat) (db : Word) (i : Nat) (v : Word) : Word :=
  tab (b+2) fun j ↦ if j = i then v else Fields.get db j

def record (b : Nat) (db w d v : Word) :=
  if decide (D1Logic.kind d = 2) then write b db (eventId w) v else db

def next (m b c : Nat) (db w d : Word) :=
  record b db w d (work m b c db w d)

theorem initial_value (Q b : Nat) (x : Fin M) :
    initial M b = book b (Stage.Index.start Q x).book := rfl

theorem write_value (b : Nat) (db : Stage.Book Q M) (i : Nat) (v : Stage.Version Q M) :
    write b (book b db) i (encode v) = book b (Function.update db i v) := by
  unfold write book
  apply tab_ext
  intro j hj
  rw [get_tab hj]
  by_cases eq : j = i
  · rw [ite_eq_left eq,eq,Function.update_self]
  rw [ite_eq_right eq, Function.update_of_ne eq]

theorem record_value (q : Fin Q) (o : Option (Fin M)) (idx : Stage.Index Q M) (u : Stage.Command M) :
    record b (book b idx.book) (D1Logic.code b o idx.state.hist) (D1Port.decisionCode (idx.plan u))
        (encode (idx.work q u)) = book b (idx.next q u).book := by
  rw [record, D1Logic.Lookup.flag_value,D1Logic.rank_code]
  unfold Stage.Index.next
  cases idx.event u with
  | none => rfl
  | some a => exact write_value b _ _ _

theorem next_value (q : Fin Q) (o : Option (Fin M)) (idx : Stage.Index Q M) (u : Stage.Command M)
    (cat : Stage.Catalog idx.state.hist idx.book) (lt : idx.state.hist.rank < b+2) :
    next M b q.val (book b idx.book) (D1Logic.code b o idx.state.hist)
        (D1Port.decisionCode (idx.plan u)) = book b (idx.next q u).book := by
  rw [next,work_value q o idx u cat lt,record_value]

variable {m k c : A → Nat} {u w e v : A → Word}

@[fun_prop] theorem initial_time
    (hm : ComputableInPolyTime m enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime (fun z ↦ initial (m z) (k z)) enc encBits := by
  have p := ComputableInPolyTime.fst enc encUnary
  exact tab_time (unary_add' hk (.const 2)) (blank_time (hm.comp p))

@[fun_prop] theorem write_time
    (hk : ComputableInPolyTime k enc encUnary)
    (hu : ComputableInPolyTime u enc encBits)
    (hc : ComputableInPolyTime c enc encUnary)
    (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun z ↦ write (k z) (u z) (c z) (v z)) enc encBits := by
  have p := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  exact tab_time (unary_add' hk (.const 2))
    ((i.decide_eq' (hc.comp p)).ite_decide (hv.comp p) (get_time (hu.comp p) i))

@[fun_prop] theorem record_time
    (hk : ComputableInPolyTime k enc encUnary)
    (hu : ComputableInPolyTime u enc encBits)
    (hw : ComputableInPolyTime w enc encBits)
    (he : ComputableInPolyTime e enc encBits)
    (hv : ComputableInPolyTime v enc encBits) :
    ComputableInPolyTime (fun z ↦ record (k z) (u z) (w z) (e z) (v z)) enc encBits := by
  unfold record
  fun_prop

@[fun_prop] theorem next_time
    (hm : ComputableInPolyTime m enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary)
    (hu : ComputableInPolyTime u enc encBits)
    (hw : ComputableInPolyTime w enc encBits)
    (he : ComputableInPolyTime e enc encBits) :
    ComputableInPolyTime (fun z ↦ next (m z) (k z) (c z) (u z) (w z) (e z)) enc encBits := by
  unfold next
  fun_prop

end BeeKEMVariants.Dynamic.Flat
