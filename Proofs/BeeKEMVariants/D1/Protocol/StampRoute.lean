module

public import Proofs.BeeKEMVariants.D1.Protocol.StampSend

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Stamp

open Security
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

variable {U : Type}

def visits (y : U) (f : Fields U) : List U := Permit.touches y f.packet

theorem visits_length (y : U) (f : Fields U) : (visits y f).length = 3 := rfl

def receive [DecidableEq U] (y : U) (requested : Head.LocalName.Name U)
    (f : Fields U) (processed : Bool) (width : ℕ) (args : List Permit.Row) :
    Option (Permit.Change U) :=
  if f.name = requested then
    match args with
    | [me,sponsor,dest] =>
      if Permit.ordinary y f.packet processed me sponsor then
        some (Permit.land y f.packet width me dest)
      else none
    | _ => none
  else none

theorem receive_eq [DecidableEq U] (y : U) (f : Fields U) (processed : Bool)
    (width : ℕ) (db : U → Permit.Row) :
    receive y f.name f processed width ((visits y f).map db) =
      Permit.route y f.packet processed width db := by
  unfold receive
  rw [ite_eq_left rfl]
  rfl

theorem wrong_name [DecidableEq U] (y : U) (f : Fields U) {requested : Head.LocalName.Name U}
    (ne : f.name ≠ requested) (processed : Bool) (width : ℕ) (args : List Permit.Row) :
    receive y requested f processed width args = none := by
  unfold receive
  rw [ite_eq_right ne]

def Receiver (q : Fin Q) (x : Fin M) (i : ℕ) (f : Fields (Fin M)) (done : Bool) : Prop :=
  tr.cmd q = .inr (.deliver f.name.1 f.name.2 x) ∧
  (visits x f).length = 3 ∧
  let result := receive x f.name f done (Home.cache tr q.val x).tally.size
    ((visits x f).map (Home.rows tr q x))
  (tr.idx q).plan (tr.cmd q) = (if result.isSome then .receive x i else .deny) ∧
  Home.cache tr (q.val+1) = result.elim (Home.cache tr q.val)
    fun d ↦ Function.update (Home.cache tr q.val) x (Permit.write (Home.cache tr q.val x) d)

theorem receiver (src : Home.Origin tr q.val i b r e)
    (cmd : tr.cmd q = .inr (.deliver e.author (Home.address tr b e) x))
    (full : Home.Ordinary tr q x i) {done : Bool}
    (mark : done = decide (i ∈ (tr.idx q).state.hist.inbox x)) :
    Receiver tr q x i (fields tr b e) done := by
  have idx := src.index
  rw [← tr.old] at idx
  refine ⟨cmd,rfl,?_⟩
  dsimp only
  rw [receive_eq,packet]
  exact Home.route_at tr cmd idx full src mark (db := Home.rows tr q x) (fun _ _ ↦ rfl)

theorem accepted (hit : (tr.idx q).plan (tr.cmd q) = .receive x i)
    (full : Home.Ordinary tr q x i) :
    ∃ b u ev, Home.Origin tr q.val i b u ev ∧ Sender tr b u (fields tr b ev) ∧
      Receiver tr q x i (fields tr b ev) false ∧
        ∃ d, receive x (fields tr b ev).name (fields tr b ev) false
              (Home.cache tr q.val x).tally.size
              ((visits x (fields tr b ev)).map (Home.rows tr q x)) = some d ∧
          Home.cache tr (q.val+1) = Function.update (Home.cache tr q.val) x
            (Permit.write (Home.cache tr q.val x) d) := by
  obtain ⟨p,u,ev,src,cmd,_,_,out,got⟩ := Home.received tr hit full
  have pub : tr.Posted p ev := Index.event_iff.mpr src.actual
  refine ⟨p,u,ev,src,sender tr src.cmd pub,
    receiver tr src cmd full (decide_eq_false out).symm,?_⟩
  simp only [receive_eq,packet]
  exact got _ (fun _ _ ↦ rfl)

end Proofs.BeeKEM.Variants.C1.Stamp
