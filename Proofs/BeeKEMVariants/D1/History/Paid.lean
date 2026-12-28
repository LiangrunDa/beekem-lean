module

public import Proofs.BeeKEMVariants.D1.History.PaidOrigin
public import Proofs.BeeKEMVariants.D1.Protocol.HomeRun

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Paid

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Head.LocalName

variable {Q M i j n k : ℕ} {x : Fin M} {A α β γ Sig : Type}
    {g t : Variants.C1.History (Fin M)} {st ft : Ledger.State (Fin M)}
open D1Wire.Meta

variable {q : Fin Q} {a : Variants.C1.Event (Fin M)} {db : Cache (Fin M)}
    {xs : List (Packet (Fin M) Unit)} {homes : Fin M → Permit.Home (Fin M)}
    (tr : Stage.Trace Q M α β γ A)

structure Delivery (n : ℕ) (homes : Fin M → Permit.Home (Fin M)) (u : Fin M) (j i : ℕ)
    (q : Fin Q) (a : Variants.C1.Event (Fin M)) : Prop where
  earlier : q.val < n
  published : tr.Posted q a
  number : (tr.idx q).state.hist.rank = i
  schedule : ∀ ids, Boundary.Topo (tr.base n).state.hist.dag
      ((tr.base n).state.hist.dag.past i) ids →
    ∃ xs db, Path (pool tr n) (fun _ ↦ none) xs db ∧
      visible xs = ids.map (address (tr.base n).state) ∧
      Ready db (.real (Sig := Unit) (causal tr q a)) ∧
      ∀ x : Fin M, Boundary.Topo (tr.base n).state.hist.dag
        ((tr.base n).state.hist.dag.atEvent i \ (tr.base n).state.hist.inbox x)
        ((names (received (tr.base n).state x) xs (.real (causal tr q a))).map
          (resolve (tr.base n).state))
  inspect : ∀ xs db, Path (pool tr n) (fun _ ↦ none) xs db → ∀ x,
    let st := (tr.base n).state
    let p := Packet.real (Sig := Unit) (causal tr q a)
    D1Paid.inspect db (received st x) (localRecords st x xs) xs p =
      if (check db p.refs).1 then some (checks st x i) else none
  permission : ∀ xs db, Path (pool tr n) (fun _ ↦ none) xs db → ∀ x,
    let st := (tr.base n).state
    let p := Packet.real (Sig := Unit) (causal tr q a)
    evaluate st homes x db xs (original tr q a) =
      if (check db p.refs).1
      then some (Policy.ready st.hist.dag st.hist.event st.hist.seen st.hist.inbox i x)
      else none
  decision : ∀ xs db, Path (pool tr n) (fun _ ↦ none) xs db →
    Ready db (.real (Sig := Unit) (causal tr q a)) → ∀ x,
      Ledger.plan (tr.base n).state (.deliver u j x) =
        if evaluate (tr.base n).state homes x db xs (original tr q a) = some true
        then .receive x i else .deny

theorem serves (last : n ≤ Q) :
    ∃ homes, Permit.Valid (tr.base n).state homes ∧
      ∀ (u : Fin M) (j i : ℕ), (tr.base n).state.index u j = some i →
        ∃ q a, Delivery tr n homes u j i q a := by
  have auth := material tr last
  obtain ⟨c,ok⟩ := homes_exist tr last
  refine ⟨c,ok,?_⟩
  intro u j i hit
  obtain ⟨h,sent,eq⟩ := auth.covered _ (Ledger.index_sound hit).1
  obtain ⟨q,lt,a,pub,rfl⟩ := (original_iff tr last _).mp sent
  subst i
  have same := issued_packet tr pub lt last
  refine ⟨q,a,lt,pub,rfl,?_,?_,?_,?_⟩
  · intro ids top
    obtain ⟨xs,db,path,vis,ready⟩ := schedule auth sent top
    refine ⟨xs,db,path,vis,?_,?_⟩
    · rwa [← same]
    intro x
    rw [← same]
    exact delta_order auth path sent ready top vis x
  · exact fun _ _ path x ↦ issued_flags tr pub lt last path x
  · exact fun _ _ path x ↦ issued_ready tr pub lt last ok path x
  intro xs db path ready x
  rw [← same] at ready
  exact plan auth (located_trace tr last) ok path sent ready hit x

theorem available (last : n ≤ Q) {u : Fin M} (hit : (tr.base n).state.index u j = some i) :
    ∃ homes q a xs db, Delivery tr n homes u j i q a ∧
      Path (pool tr n) (fun _ ↦ none) xs db ∧
      Ready db (.real (Sig := Unit) (causal tr q a)) ∧
      ∀ x, let st := (tr.base n).state
           let outcome := evaluate st homes x db xs (original tr q a)
           outcome = some (Policy.ready st.hist.dag st.hist.event st.hist.seen st.hist.inbox i x) ∧
           Ledger.plan st (.deliver u j x) =
              if outcome = some true then .receive x i else .deny := by
  obtain ⟨c,_,all⟩ := serves tr last
  obtain ⟨q,a,src⟩ := all u j i hit
  obtain ⟨xs,db,path,_,ready,_⟩ := src.schedule _ (Boundary.Topo.sorted _ _)
  refine ⟨c,q,a,xs,db,src,path,ready,fun x ↦ ⟨?_,src.decision _ _ path ready x⟩⟩
  have eq := src.permission _ _ path x
  dsimp only at eq
  rw [(check_iff _ _).mpr ready,ite_eq_left rfl] at eq
  exact eq

theorem requests_same (last : n ≤ Q) : requests tr n = Home.requests tr n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let b : Fin Q := ⟨n,last⟩
    have split : Home.requests tr (n+1) = Home.requests tr n ++ Home.emitted (tr.cmd b) :=
      Home.requests_step tr b
    rw [requests,dite_eq_left (show n < Q from last),split,ih (by omega)]
    change Home.requests tr n ++ (match tr.cmd b with
      | .inl _ => [] | .inr r => [r]) = _
    cases tr.cmd b <;> rfl

theorem serves_cache (last : n ≤ Q) {u : Fin M} (hit : (tr.base n).state.index u j = some i) :
    ∃ q a, Delivery tr n (Home.cache tr n) u j i q a := by
  obtain ⟨c,ok,all⟩ := serves tr last
  have same := Home.valid_unique ok (Home.valid tr n last)
  rw [← same]
  exact all u j i hit

theorem command (b : Fin Q) {u : Fin M} (cmd : tr.cmd b = .inr (.deliver u j x))
    (hit : (tr.idx b).state.index u j = some i) :
    ∃ q a, Delivery tr b.val (Home.cache tr b.val) u j i q a ∧
      ∀ xs db, Path (pool tr b.val) (fun _ ↦ none) xs db →
        Ready db (.real (Sig := Unit) (causal tr q a)) →
        (tr.idx b).plan (tr.cmd b) =
          if evaluate (tr.idx b).state (Home.cache tr b.val) x db xs (original tr q a) = some true
          then .receive x i else .deny := by
  rw [tr.old] at hit
  obtain ⟨q,a,src⟩ := serves_cache tr b.isLt.le hit
  refine ⟨q,a,src,?_⟩
  intro xs db path ready
  rw [cmd,Stage.Index.plan,tr.old]
  exact src.decision _ _ path ready x

theorem delayed_update {b : Fin Q}
    (hit : (tr.idx b).plan (tr.cmd b) = .receive x i) (gap : ¬Home.Ordinary tr b x i)
    (pub : tr.Posted q a) (prior : q.val < b.val) (number : (tr.idx q).state.hist.rank = i)
    (path : Path (pool tr b.val) (fun _ ↦ none) xs db)
    (ready : Ready db (.real (Sig := Unit) (causal tr q a))) :
    let st := (tr.idx b).state
    let g := st.hist
    let ids := (names (received st x) xs (.real (causal tr q a))).map (resolve st)
    2 ≤ ids.length ∧
    Home.cache tr (b.val+1) = Function.update (Home.cache tr b.val) x
      ((Home.cache tr b.val x).accept x (g.event i)
        (Policy.active g.dag g.event (Permit.merged g x i) x) (ids.map g.event)) := by
  obtain ⟨_,accept⟩ := Home.delayed tr hit gap
  apply accept
  rw [tr.old,← number,← issued_packet tr pub prior b.isLt.le]
  rw [← issued_packet tr pub prior b.isLt.le] at ready
  exact delta (material tr b.isLt.le) path (issued_archive tr pub prior b.isLt.le) ready x

theorem visible_ancestors (last : n ≤ Q) (path : Path (pool tr n) (fun _ ↦ none) xs db)
    (known : i ∈ (tr.base n).state.hist.seen)
    (seen : address (tr.base n).state i ∈ visible xs) :
    ∀ j ∈ (tr.base n).state.hist.dag.atEvent i, address (tr.base n).state j ∈ visible xs := by
  have auth := material tr last
  have here : Known db (.inl (address (tr.base n).state i)) := by
    obtain ⟨p,mem,eq⟩ := List.mem_filterMap.mp seen
    cases p with
    | aux _ => contradiction
    | real h => rw [← Option.some.inj eq]; exact path.known mem
  let included : Name (Fin M) → Bool := fun a ↦ decide (a ∈ visible xs)
  have same : bits included xs = bits (fun _ ↦ true) xs :=
    fold_congr (fun _ mem ↦ decide_eq_true mem) _
  have on := ((accurate auth path (fun _ ↦ true)) _ here).mpr (fun _ _ ↦ rfl)
  rw [← same] at on
  have covered := ((accurate auth path included) _ here).mp on
  rw [expected_real auth.valid (papers tr n) known] at covered
  exact fun _ mem ↦ of_decide_eq_true (covered _ (Finset.mem_image_of_mem _ mem))

theorem loaded (last : n ≤ Q) (path : Path (pool tr n) (fun _ ↦ none) xs db)
    {a : Name (Fin M)} (seen : a ∈ visible xs) (x : Fin M) :
    let w := (tr.step n).value.app.data
    let st := (tr.base n).state
    ∃ i, ∃ hi : i ∈ st.hist.seen, address st i = a ∧
      (∀ j ∈ st.hist.dag.past i, address st j ∈ visible xs) ∧
      localRecords st x xs a =
        some (packetLoc (w.fetch i) (fun j _ ↦ w.fetch j) x
          (D1Correct.packet_coherent hi x ([] : Stage.Held Unit))) ∧
      (loc st.hist i x).isSome = Policy.active st.hist.dag st.hist.event
        (st.hist.dag.atEvent i) x := by
  have auth := material tr last
  obtain ⟨i,known,rfl⟩ := visible_known auth path seen
  refine ⟨i,known,rfl,fun j old ↦ visible_ancestors tr last path known seen _
    (Finset.mem_insert_of_mem old),?_,?_⟩
  · rw [localRecords,ite_eq_left seen]
    exact record_packet _ auth.valid known x
  rw [Bool.eq_iff_iff,Policy.active_iff]
  exact located_trace tr last i known x

end BeeKEMVariants.Dynamic.D1Paid
end
