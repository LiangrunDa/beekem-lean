module

public import Proofs.BeeKEMVariants.D1.Protocol.HotWireCost

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.HotWire

open Security Head.LocalName
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

variable {xs : List (D1Wire.Meta.Item M)} {db : Cache (Fin M)}

def records (q b : Fin Q) (e : Event (Fin M)) (x : Fin M) (xs : List (D1Wire.Meta.Item M)) :=
  (ids tr q.val b e x xs).map (tr.idx q).state.hist.event

def afterSeat (q : Fin Q) (x : Fin M) (i : ℕ) (y : Fin M) :=
  let g := (tr.idx q).state.hist
  Permit.seat g (Permit.merged g x i) y

def trial (q b : Fin Q) (e : Event (Fin M)) (x : Fin M) (i : ℕ)
    (xs : List (D1Wire.Meta.Item M)) :=
  let f := Stamp.fields tr b e
  Permit.delayed x f.packet (Stamp.mark tr q x f.name) true (Home.cache tr q.val x)
    (records tr q b e x xs) (afterSeat tr q x i x) (afterSeat tr q x i f.packet.event.author)

theorem delta (src : Home.Origin tr q.val i b r e) (sup : Supply tr q.val b e xs db)
    (x : Fin M) : Permit.Delta (tr.idx q).state.hist x i (ids tr q.val b e x xs) := by
  rw [tr.old,src.rank]
  exact ⟨(sup.order x).nodup,(sup.order x).listed⟩

theorem size (src : Home.Origin tr q.val i b r e) (sup : Supply tr q.val b e xs db)
    (gap : ¬Home.Ordinary tr q x i) :
    (records tr q b e x xs).length = (fresh tr q.val x i).card ∧
      2 ≤ (records tr q b e x xs).length := by
  have eq : (records tr q b e x xs).length = (fresh tr q.val x i).card := by
    rw [records,List.length_map,ids,List.length_map,needed tr sup,src.rank]
  refine ⟨eq,?_⟩
  rw [eq,fresh,← tr.old]
  obtain ⟨j,hj,out⟩ := Finset.not_subset.mp gap
  have miss : i ∉ (tr.idx q).state.hist.inbox x := fun h ↦
    out ((tr.idx q).state.hist.localClosed x i h hj)
  exact Finset.one_lt_card_iff.mpr
    ⟨j,i,Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem hj,out⟩,
      Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self ..,miss⟩,
      ((tr.idx q).state.hist.dag.ranked hj).ne⟩

theorem trial_eq (src : Home.Origin tr q.val i b r e) (sup : Supply tr q.val b e xs db)
    (gap : ¬Home.Ordinary tr q x i) (paid : credit tr q x i = true) :
    trial tr q b e x i xs = gate tr q x i := by
  have ok := Home.atRound tr q
  have idx := src.index
  rw [← tr.old] at idx
  have got := Permit.delayed_eq ok.good (ok.fits x) (Ledger.index_sound idx).1 gap
    (delta tr src sup x)
  have pkt := (Stamp.packet tr b e).trans (Home.at_packet tr src)
  dsimp only [trial]
  rw [Stamp.mark_eq tr src,pkt,← paid]
  exact got

theorem commit (src : Home.Origin tr q.val i b r e) (sup : Supply tr q.val b e xs db)
    (gap : ¬Home.Ordinary tr q x i) (hit : (tr.idx q).plan (tr.cmd q) = .receive x i) :
    Home.cache tr (q.val+1) = Function.update (Home.cache tr q.val) x
      ((Home.cache tr q.val x).accept x (Stamp.fields tr b e).packet.event
        (afterSeat tr q x i x).isSome (records tr q b e x xs)) := by
  have pkt := (Stamp.packet tr b e).trans (Home.at_packet tr src)
  have done := (Home.delayed tr hit gap).2 _ (delta tr src sup x)
  rw [afterSeat,Permit.seat_active,pkt]
  exact done.2

structure Catchup (q b : Fin Q) (e : Event (Fin M)) (x : Fin M) (i : ℕ)
    (xs : List (D1Wire.Meta.Item M)) : Prop where
  gap : ¬ Home.Ordinary tr q x i
  paid : credit tr q x i = true
  target : requested tr q x i = true
  length : (records tr q b e x xs).length = (fresh tr q.val x i).card
  several : 2 ≤ (records tr q b e x xs).length
  exact : trial tr q b e x i xs = gate tr q x i
  verdict : (tr.idx q).plan (tr.cmd q) =
    (if trial tr q b e x i xs then .receive x i else .deny)
  keep : trial tr q b e x i xs = false → Refused tr q
  write : trial tr q b e x i xs = true →
    Home.cache tr (q.val+1) = Function.update (Home.cache tr q.val) x
      ((Home.cache tr q.val x).accept x (Stamp.fields tr b e).packet.event
        (afterSeat tr q x i x).isSome (records tr q b e x xs))

theorem catchup (src : Home.Origin tr q.val i b r e) (sup : Supply tr q.val b e xs db)
    (cmd : tr.cmd q = .inr (.deliver a j x)) (idx : (tr.idx q).state.index a j = some i)
    (gap : ¬Home.Ordinary tr q x i) (ok : (credit tr q x i && requested tr q x i) = true) :
    Catchup tr q b e x i xs := by
  rw [Bool.and_eq_true] at ok
  have eq := trial_eq tr src sup gap ok.1
  have result := decision tr cmd idx
  rw [← eq] at result
  have count := size tr src sup gap
  refine ⟨gap,ok.1,ok.2,count.1,count.2,eq,result,?_,?_⟩
  · intro no
    apply refused
    rw [result,no]
    rfl
  intro yes
  apply commit tr src sup gap
  rw [result,yes]
  rfl

end Proofs.BeeKEM.Variants.C1.HotWire
