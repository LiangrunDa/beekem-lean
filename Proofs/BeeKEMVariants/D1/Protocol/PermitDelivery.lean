module

public import Proofs.BeeKEMVariants.D1.Protocol.PermitArrival

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Permit

open Security

variable {U : Type} [DecidableEq U] {g h : History U} {s t : View}
    {i j : Nat} {a x y creator : U} {e : Event U} {st : Ledger.State U}
    {r : Request U}

variable {homes : U → Home U} {db : U → Row} {p : Packet U} {done : Bool} {n : Nat}

def calls (x : U) (p : Packet U) := [x,p.event.author]

omit [DecidableEq U] in
theorem calls_length (x : U) (p : Packet U) : (calls x p).length = 2 := rfl

def accepts (x : U) (p : Packet U) (done : Bool) (db : U → Row) :=
  match (calls x p).map db with
  | [mine,sponsor] => ordinary x p done mine sponsor
  | _ => false

theorem Valid.accepts_eq (ok : Valid st homes) (known : i ∈ st.hist.seen)
    (full : st.hist.dag.past i ⊆ st.hist.inbox x)
    (stampOK : p = packet st.hist i) (tracked : done = decide (i ∈ st.hist.inbox x))
    (read : ∀ y ∈ calls x p, db y = expected st.hist homes x y) :
    accepts x p done db =
      Policy.ready st.hist.dag st.hist.event st.hist.seen st.hist.inbox i x := by
  subst p done
  have both : (calls x (packet st.hist i)).map db =
      (calls x (packet st.hist i)).map (expected st.hist homes x) :=
    List.map_congr_left read
  rw [accepts, both]
  simp only [calls, List.map_cons, List.map_nil, expected, row, (ok.fits x).tally]
  exact ordinary_value ok.good (ok.fits x) known full

theorem delivery_missing (miss : st.index a n = none) :
    Ledger.plan st (.deliver a n x) = .deny := by
  rw [Ledger.plan, Ledger.delivery, miss]
  rfl

theorem Valid.plan_deliver (ok : Valid st homes) (idx : st.index a n = some i)
    (full : st.hist.dag.past i ⊆ st.hist.inbox x)
    (stampOK : p = packet st.hist i) (tracked : done = decide (i ∈ st.hist.inbox x))
    (read : ∀ y ∈ calls x p, db y = expected st.hist homes x y) :
    Ledger.plan st (.deliver a n x) =
      if accepts x p done db then .receive x i else .deny := by
  rw [Ledger.plan, Ledger.delivery, idx,
    ok.accepts_eq (Ledger.index_sound idx).1 full stampOK tracked read]
  simp only [Option.filter]
  split <;> rfl

theorem catchup_value {owner : Option U} {c : Home U}
    (well : Good g) (ok : Fits owner g x c) (hi : i ∈ g.seen) :
    vote x (packet g i) (decide (i ∈ g.inbox x)) (decide (g.dag.past i ⊆ g.inbox x))
      (Policy.paid g.dag g.event (g.inbox x) x i)
      (Policy.active g.dag g.event (merged g x i) x)
      (onView g (merged g x i) c x) (onView g (merged g x i) c (g.event i).author) =
      Policy.ready g.dag g.event g.seen g.inbox i x := by
  have mem : i ∈ merged g x i := Finset.mem_union_right _ (Finset.mem_insert_self ..)
  have sub : g.dag.past i ⊆ merged g x i :=
    (Finset.subset_insert ..).trans Finset.subset_union_right
  rw [vote, offered_eq well hi mem sub]
  simp [onView, ok.pending, Policy.ready, hi, merged, packet, issue]

def Home.preview (c : Home U) (extra : List (Event U)) : Home U :=
  { c with tally := extra.foldl push c.tally }

def delayed (x : U) (p : Packet U) (done paid : Bool) (c : Home U)
    (extra : List (Event U)) (mine sponsor : Option Nat) :=
  let fresh := c.preview extra
  vote x p done false paid mine.isSome (row fresh x mine) (row fresh p.event.author sponsor)

theorem delayed_eq {owner : Option U} {c : Home U} {xs : List Nat}
    (well : Good g) (ok : Fits owner g x c) (hi : i ∈ g.seen)
    (missing : ¬g.dag.past i ⊆ g.inbox x) (d : Delta g x i xs) :
    delayed x (packet g i) (decide (i ∈ g.inbox x))
      (Policy.paid g.dag g.event (g.inbox x) x i) c (xs.map g.event)
      (seat g (merged g x i) x) (seat g (merged g x i) (g.event i).author) =
      Policy.ready g.dag g.event g.seen g.inbox i x := by
  have see (y : U) : row (c.preview (xs.map g.event)) y (seat g (merged g x i) y) =
      onView g (merged g x i) c y := by
    simp only [row, Home.preview, ok.tally, d.totals_eq]
    rfl
  have field : (packet g i).event = g.event i := rfl
  rw [delayed]
  dsimp only
  rw [field, see, see, seat_active, ← catchup_value well ok hi, decide_eq_false missing]

end Proofs.BeeKEM.Variants.C1.Permit
