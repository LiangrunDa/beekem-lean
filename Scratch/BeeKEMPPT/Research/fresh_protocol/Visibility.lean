module

public import Proofs.BeeKEM.Security.GeneralAddressCurrent
public import Proofs.BeeKEM.Security.GeneralAncestorTime
public import Proofs.BeeKEM.Security.GeneralConcurrentCount
public import Proofs.BeeKEM.Security.GeneralCurrentPeers
public import Proofs.BeeKEM.Security.SelectLevelsFoldDuoFor
public import Proofs.BeeKEM.Security.SelectLevelsReentryCurrent
public import Proofs.BeeKEM.Security.SelectLevelsLatest

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Archive.Visibility

variable {U : Type} {P : Suite} {N : Network U P} {x a : U} {s t : View}
    {qs : List (Query U)} {ctr c e j k idx : Nat} {p : P.PK}

private theorem distinct (added : (N.msg e).Adds x) (up : (N.msg j).Rotates x) :
    e ≠ j := by
  rintro rfl
  cases h : N.msg e <;> rw [h] at added up <;> contradiction

variable [DecidableEq U]

theorem current_initial (cur : CurrentIndex N t x p idx) (init : entry N idx = none)
    (mem : j ∈ t) (up : (N.msg j).Rotates x) :
    ∃ l ∈ t, (N.msg l).Adds x ∧ j < l ∧ idx = l+1 := by
  have le := cur.latest j mem up
  cases idx with
  | zero => omega
  | succ l =>
    obtain ⟨hl, add | rot⟩ := issued_succ_iff.mp cur.issued
    · exact ⟨l, hl, add, lt_of_le_of_ne (Nat.le_of_succ_le_succ le) (distinct add up).symm, rfl⟩
    · cases h : N.msg l <;> simp [entry, Network.isUpdate, h, Message.Rotates] at init rot

theorem initial_after_chain {o : Nat} (closed : N.dag.Closed s)
    (hist : RecordsRotations N qs s) (ho : o ∈ s) (pos : 0 < k)
    (f : Fin k → Nat) (chain : UpdateChain N.dag qs x f)
    (last : f ⟨k-1, by omega⟩ ∈ N.dag.atEvent o)
    (held : Retained N s x k none) :
    ∃ l ∈ s, (N.msg l).Adds x ∧ f ⟨0, pos⟩ < l ∧
      l+1 ∈ (Retention.last k).keep (N.issued s x) := by
  let j := f ⟨0, pos⟩
  have hj : j ∈ s := N.dag.event_subset closed ho (chain.before_end pos last _)
  have up : (N.msg j).Rotates x := (hist j hj x).mp (chain.present _)
  have after (n : Nat) (le : n ≤ j) :
      k ≤ ((N.issued s x).filter (n < ·)).card := by
    have sub : Finset.univ.image (Nat.succ ∘ f) ⊆ (N.issued s x).filter (n < ·) := by
      intro b hb
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hb
      have hi := N.dag.event_subset closed ho (chain.before_end pos last i)
      have more : n ≤ f i :=
        le.trans (chain.strictMono.monotone (show (⟨0, pos⟩ : Fin k) ≤ i from Nat.zero_le _))
      exact Finset.mem_filter.mpr ⟨issued_succ_iff.mpr
        ⟨hi, .inr ((hist _ hi x).mp (chain.present i))⟩, Nat.lt_succ_of_le more⟩
    have inj := Nat.succ_injective.comp chain.strictMono.injective
    simpa [Finset.card_image_of_injective _ inj] using Finset.card_le_card sub
  rcases held with ⟨_, empty, _⟩ | ⟨n, kept, initial⟩
  · have issued : j+1 ∈ N.issued s x := issued_succ_iff.mpr ⟨hj, .inr up⟩
    rw [empty] at issued
    contradiction
  have issued := issued_of_kept kept
  have lt : j < n := lt_of_not_ge fun le ↦ ((mem_newest issued).mp kept).not_ge (after n le)
  cases n with
  | zero => omega
  | succ l =>
    obtain ⟨hl, add | rot⟩ := issued_succ_iff.mp issued
    · exact ⟨l, hl, add, (Nat.le_of_lt_succ lt).lt_of_ne (distinct add up).symm, kept⟩
    · cases h : N.msg l <;> simp [entry, Network.isUpdate, h, Message.Rotates] at initial rot

def Reissue (N : Network U P) (s : View) (x : U) (k c e idx : Nat) : Prop :=
  (∃ j ∈ N.dag.atEvent c, (N.msg j).Rotates x ∧ e ∈ N.dag.past j ∧
    ∃ l ∈ N.dag.atEvent c, (N.msg l).Adds x ∧ j < l ∧ idx = l+1) ∨
  (∃ j ∈ s, (N.msg j).Rotates x ∧ j ∉ N.dag.atEvent c ∧
    ∃ l ∈ s, (N.msg l).Adds x ∧ j < l ∧ l+1 ∈ (Retention.last k).keep (N.issued s x))

theorem initial_seen (safe : BeePred N.dag k qs) (hc : Query.challenge a ctr c ∈ qs)
    (hx : Query.compromise x s ∈ qs) (closed : N.dag.Closed s)
    (hist : RecordsRotations N qs s) (target : RecordsRotations N qs (N.dag.atEvent c))
    (cur : CurrentIndex N (N.dag.atEvent c) x p idx)
    (init : entry N idx = none) (held : Retained N s x k none)
    (mem : e ∈ s) (updated : IsUpdate qs e) : Reissue N s x k c e idx := by
  obtain ⟨o, ho, past⟩ := ctou_covers (g := N.dag) mem updated
  have chain_case (pos : 0 < k) (f : Fin k → Nat) (chain : UpdateChain N.dag qs x f)
      (last : f ⟨k-1, by omega⟩ ∈ N.dag.atEvent o)
      (out : f ⟨0, pos⟩ ∉ N.dag.atEvent c) : Reissue N s x k c e idx := by
    have seen := N.dag.event_subset closed (ctou_seen ho).1 (chain.before_end pos last ⟨0, pos⟩)
    exact .inr ⟨_, seen, (hist _ seen x).mp (chain.present _), out,
      initial_after_chain closed hist (ctou_seen ho).1 pos f chain last held⟩
  rcases safe a ctr c hc x s hx o ho with fsu | pcs | cfs
  · obtain ⟨pos, f, chain, first, last⟩ := fsu
    exact chain_case pos f chain last (fun h ↦ N.dag.not_past c (before_of_before_at first h))
  · obtain ⟨j, hj, earlier, inside⟩ := pcs
    have up := (target j inside x).mp hj
    exact .inl ⟨_, inside, up, before_of_at_before past earlier,
      current_initial cur init inside up⟩
  · obtain ⟨pos, f, chain, last, first, _⟩ := cfs
    exact chain_case pos f chain last
      (fun h ↦ (Finset.mem_insert.mp h).elim (Ne.symm first.1) first.2.2)

theorem current_entry (safe : BeePred N.dag k qs) (hc : Query.challenge a ctr c ∈ qs)
    (hx : Query.compromise x s ∈ qs) (closed : N.dag.Closed s)
    (hist : RecordsRotations N qs s) (target : RecordsRotations N qs (N.dag.atEvent c))
    (ordered : OrderedRotations N.dag qs x) (cur : CurrentIndex N (N.dag.atEvent c) x p idx)
    (held : Retained N s x k (entry N idx)) : entry N idx = none := by
  cases h : entry N idx with
  | none => rfl
  | some i =>
    rw [h] at held
    obtain rfl := entry_some h
    obtain ⟨hi, add | rot⟩ := issued_succ_iff.mp cur.issued
    · cases g : N.msg i <;> simp [entry, Network.isUpdate, g, Message.Adds] at h add
    have seen := held.seen
    have active := mem_rotations.mpr ⟨seen, (hist i seen x).mpr rot⟩
    rcases held with ⟨eq, _⟩ | ⟨j, kept, same⟩
    · contradiction
    obtain rfl := entry_some same
    obtain ⟨d, upd, prior, mem⟩ :=
      safe.retained_successor closed ordered hc hx hist active kept hi
    have le := cur.latest d mem ((target d mem x).mp upd)
    exact ((N.dag.ranked prior).not_ge (Nat.le_of_succ_le_succ le)).elim

structure InitialOverlap (N : Network U P) (s : View) (x : U) (k c idx : Nat) : Prop where
  initial : entry N idx = none
  target : ∀ j ∈ N.dag.atEvent c, (N.msg j).Rotates x →
    ∃ l ∈ N.dag.atEvent c, (N.msg l).Adds x ∧ j < l ∧ idx = l+1
  seen : ∀ e ∈ s, ∀ b, (N.msg e).Rotates b → Reissue N s x k c e idx

theorem overlap (safe : BeePred N.dag k qs) (hc : Query.challenge a ctr c ∈ qs)
    (hx : Query.compromise x s ∈ qs) (closed : N.dag.Closed s)
    (hist : RecordsRotations N qs s) (target : RecordsRotations N qs (N.dag.atEvent c))
    (ordered : OrderedRotations N.dag qs x) (cur : CurrentIndex N (N.dag.atEvent c) x p idx)
    (held : Retained N s x k (entry N idx)) : InitialOverlap N s x k c idx := by
  have init := current_entry safe hc hx closed hist target ordered cur held
  rw [init] at held
  exact ⟨init, fun _ hj ↦ current_initial cur init hj,
    fun _ he b rot ↦ initial_seen safe hc hx closed hist target cur init held he
      ⟨b, (hist _ he b).mpr rot⟩⟩

variable {y : Sample U P} {u : U} {τ : Tape P}

def EarlierUse (y : Sample U P) (x : U) (c idx : Nat) : Prop :=
  ∃ i ∈ y.net.dag.past c, ∃ b σ, y.ops i = .update b σ ∧
    let t := y.net.materialize (y.net.dag.past i)
    ∃ d < t.depth,
      Ancestor y.net y.ops y.seen (pathSlot b i t.depth (d+1)) (.layer c 0) ∧
      LeafInput t b σ d x ∧ (∃ p, CurrentIndex y.net (y.net.dag.atEvent i) x p idx) ∧
      ∃ j ∈ y.net.dag.atEvent c, (y.net.msg j).Rotates x ∧ idx ≤ j ∧ j ∉ y.net.dag.atEvent i

theorem ancestor (hc : c ∈ y.seen) (up : y.ops c = .update u τ)
    (path : Ancestor y.net y.ops y.seen (.person x idx) (.layer c 0)) :
    (∃ p, CurrentIndex y.net (y.net.dag.atEvent c) x p idx) ∨ EarlierUse y x c idx := by
  obtain ⟨i, hi, b, σ, op, d, lt, edge, leaf, p, cur⟩ :=
    path.personal_input y.closed y.honest hc up
  by_cases old : ∀ j ∈ y.net.dag.atEvent c, (y.net.msg j).Rotates x → j+1 ≤ idx
  · exact .inl ⟨p, issued_subset _ _ (y.net.dag.event_subset (y.net.dag.event_closed c) hi)
      cur.issued, cur.key, old⟩
  push Not at old
  obtain ⟨j, mem, rot, later⟩ := old
  have out : j ∉ y.net.dag.atEvent i := fun h ↦ later.not_ge (cur.latest j h rot)
  have ne : i ≠ c := fun eq ↦ out (eq.symm ▸ mem)
  exact .inr ⟨i, (Finset.mem_insert.mp hi).resolve_left ne, b, σ, op, d, lt, edge, leaf,
    ⟨p, cur⟩, j, mem, rot, Nat.le_of_lt_succ later, out⟩

def Recovered (N : Network U P) (s : View) (x : U) (c idx : Nat) : Prop :=
  ∃ j ∈ N.dag.atEvent c, (N.msg j).Rotates x ∧ j ∉ s ∧ idx ≤ j ∧
    (∀ e ∈ s, ∀ b, (N.msg e).Rotates b → e ∈ N.dag.past j) ∧
    ∀ t q, CurrentIndex N t x q idx → j ∉ t

private theorem common_recovery (safe : BeePred N.dag k qs) (hc : Query.challenge a ctr c ∈ qs)
    (hx : Query.compromise x s ∈ qs) (hist : RecordsRotations N qs s)
    (target : RecordsRotations N qs (N.dag.atEvent c)) (ordered : OrderedRotations N.dag qs x)
    (late : ∃ j ∈ N.dag.atEvent c, (N.msg j).Rotates x ∧ idx ≤ j)
    (all : ∀ o ∈ ctou N.dag qs s, o ∈ N.dag.past c) : Recovered N s x c idx := by
  obtain ⟨i, hi, rot, li⟩ := late
  have active := (target i hi x).mpr rot
  let ids := Security.rotations qs (N.dag.atEvent c) x
  have hids : ids.Nonempty := ⟨i, mem_rotations.mpr ⟨hi, active⟩⟩
  let j := ids.max' hids
  obtain ⟨inside, current⟩ := mem_rotations.mp (ids.max'_mem hids)
  have event : (N.msg j).Rotates x := (target _ inside x).mp current
  have before (e : Nat) (he : e ∈ s) (b : U) (up : (N.msg e).Rotates b) : e ∈ N.dag.past j := by
    obtain ⟨o, ho, past⟩ := ctou_covers (g := N.dag) he (show IsUpdate qs e from
      ⟨b, (hist _ he b).mpr up⟩)
    obtain ⟨u, update, earlier, within⟩ := (safe.classify hc hx ho).2.1.mp (all o ho)
    have le : u ≤ j := ids.le_max' u (mem_rotations.mpr ⟨within, update⟩)
    have reached : u ∈ N.dag.atEvent j := by
      rcases ordered _ _ update current with h | h
      · exact h
      rcases Finset.mem_insert.mp h with eq | lt
      · exact Finset.mem_insert.mpr (.inl eq.symm)
      · exact ((N.dag.ranked lt).not_ge le).elim
    exact before_of_before_at (before_of_at_before past earlier) reached
  have le : idx ≤ j := li.trans (ids.le_max' i (mem_rotations.mpr ⟨hi, active⟩))
  exact ⟨j, inside, event, fun h ↦ N.dag.not_past _ (before j h x event), le, before,
    fun t q cur hj ↦ (Nat.lt_succ_of_le le).not_ge (cur.latest j hj event)⟩

def Reissued (N : Network U P) (s : View) (x : U) (k c : Nat) : Prop :=
  ∃ j ∈ s, (N.msg j).Rotates x ∧ j ∉ N.dag.atEvent c ∧
    ∃ l ∈ s, (N.msg l).Adds x ∧ j < l ∧ l+1 ∈ (Retention.last k).keep (N.issued s x)

theorem recovery_or_reissue (safe : BeePred N.dag k qs) (hc : Query.challenge a ctr c ∈ qs)
    (hx : Query.compromise x s ∈ qs) (closed : N.dag.Closed s)
    (hist : RecordsRotations N qs s) (target : RecordsRotations N qs (N.dag.atEvent c))
    (ordered : OrderedRotations N.dag qs x) (issued : idx ∈ N.issued (N.dag.atEvent c) x)
    (held : Retained N s x k (entry N idx))
    (late : ∃ j ∈ N.dag.atEvent c, (N.msg j).Rotates x ∧ idx ≤ j) :
    Recovered N s x c idx ∨ (entry N idx = none ∧ Reissued N s x k c) := by
  by_cases all : ∀ o ∈ ctou N.dag qs s, o ∈ N.dag.past c
  · exact .inl (common_recovery safe hc hx hist target ordered late all)
  push Not at all
  obtain ⟨o, ho, notBefore⟩ := all
  have adv : Advanced N.dag qs k c s :=
    fun _ ↦ ⟨o, (ctou_seen ho).1, (ctou_seen ho).2, notBefore⟩
  cases addr : entry N idx with
  | some i =>
    rw [addr] at held
    obtain rfl := entry_some addr
    obtain ⟨hi, add | rot⟩ := issued_succ_iff.mp issued
    · cases g : N.msg i <;> simp [entry, Network.isUpdate, g, Message.Adds] at addr add
    have seen := held.seen
    have active := (hist _ seen x).mpr rot
    have mem := mem_rotations.mpr ⟨seen, active⟩
    rcases held with ⟨eq, _⟩ | ⟨n, kept, same⟩
    · contradiction
    obtain rfl := entry_some same
    have few := (mem_newest mem).mp (retained_rotation hist mem kept)
    exact (few.not_ge (count_advanced safe hc hx closed
      (fun d _ hd ↦ ordered _ _ active hd) adv hi)).elim
  | none =>
    rw [addr] at held
    have fromChain (pos : 0 < k) (f : Fin k → Nat) (chain : UpdateChain N.dag qs x f)
        (last : f ⟨k-1, by omega⟩ ∈ N.dag.atEvent o)
        (out : f ⟨0, pos⟩ ∉ N.dag.atEvent c) : Reissued N s x k c := by
      have seen := N.dag.event_subset closed (ctou_seen ho).1 (chain.before_end pos last ⟨0, pos⟩)
      exact ⟨_, seen, (hist _ seen x).mp (chain.present _), out,
        initial_after_chain closed hist (ctou_seen ho).1 pos f chain last held⟩
    refine .inr ⟨rfl, ?_⟩
    rcases safe a ctr c hc x s hx o ho with fsu | pcs | cfs
    · obtain ⟨pos, f, chain, first, last⟩ := fsu
      exact fromChain pos f chain last (fun h ↦ N.dag.not_past c (before_of_before_at first h))
    · exact (notBefore pcs.before).elim
    · obtain ⟨pos, f, chain, last, first, _⟩ := cfs
      exact fromChain pos f chain last
        (fun h ↦ (Finset.mem_insert.mp h).elim (Ne.symm first.1) first.2.2)

open IdealSecret SingleChallenge

section Derived

variable {Ω : Type} {n : Nat} {z : Snapshot U P}
    (D : Data U Ω P n) (f : Transform Ω n) (k : Nat) (ω : Coins Ω (Bits n))
    (w : Nat → Bool) (A : Game.Player U (Response U P n))

local notation "run" => Game.run (Source.game (Data.derived D f)) A k w ω
local notation "B" => Data.adapt D f k (Prod.fst ω) w A
local notation "fin" => Data.derivedFinal D f A k w ω

theorem derived_held (safe : BeePred (run).dag k (run).log)
    (hi : c ∈ (fin).seen) (up : (fin).ops c = .update u τ)
    (challenge : Query.challenge a ctr c ∈ (run).log)
    (answer : (x,z) ∈ snapshots D k ω w B) (hp : p ∈ z.held.map Prod.fst) :
    ∃ r, Used (fin) x r ∧ p = value D ω.1 x r ∧ Retained (fin).net z.seen x k r ∧
      ∀ idx, entry (fin).net idx = r →
        (∀ q, PathOrigin (fin).net c u τ q (.person x idx) →
          InitialOverlap (fin).net z.seen x k c idx) ∧
        (Ancestor (fin).net (fin).ops (fin).seen (.person x idx) (.layer c 0) →
          InitialOverlap (fin).net z.seen x k c idx ∨
            (EarlierUse (fin) x c idx ∧ (Recovered (fin).net z.seen x c idx ∨
              (r = none ∧ Reissued (fin).net z.seen x k c)))) := by
  rw [Data.adapt_run] at safe challenge
  rw [Data.adapt_final] at hi up ⊢
  let y := D.controller.final B k w ω
  let t := D.controller.source.game.run B k w ω
  have safe' : BeePred y.net.dag k t.log := by
    rw [show y.net.dag = t.dag from D.controller.final_graph B k w ω]
    exact safe
  obtain ⟨r, used, key, kept⟩ := held_source D k ω w B answer hp
  have recorded := (snapshots_iff D k ω w B x z.seen).mpr ⟨z, answer, rfl⟩
  obtain ⟨subset, closed⟩ := view_of_compromise D k ω w B recorded
  have logs := rotations D k ω w B
  refine ⟨r, used, key, kept, ?_⟩
  intro idx addr
  have main {q : P.PK} (cur : CurrentIndex y.net (y.net.dag.atEvent c) x q idx) :
      InitialOverlap y.net z.seen x k c idx :=
    overlap (safe'.operations y.closed) (operationLog.challenge.mpr ⟨challenge, hi⟩)
      (operationLog.compromise.mpr ⟨recorded, subset⟩) closed (fun j hj ↦ logs j (subset hj))
      (fun j hj ↦ logs j (y.net.dag.event_subset y.closed hi hj))
      (ordered D k ω w B x) cur (by rw [addr]; exact kept)
  refine ⟨fun _ src ↦ main (path_index src y.honest hi up).1, ?_⟩
  intro path
  rcases ancestor hi up path with ⟨_, cur⟩ | prior
  · exact .inl (main cur)
  refine .inr ⟨prior, ?_⟩
  obtain ⟨_, ⟨issued, _⟩, _⟩ := path.causal y.closed y.honest hi up
  obtain ⟨_, _, _, _, _, _, _, _, _, _, j, mem, rot, le, _⟩ := prior
  rw [← addr] at kept ⊢
  exact recovery_or_reissue (safe'.operations y.closed)
    (operationLog.challenge.mpr ⟨challenge, hi⟩) (operationLog.compromise.mpr ⟨recorded, subset⟩)
    closed (fun j hj ↦ logs j (subset hj)) (fun j hj ↦ logs j (y.net.dag.event_subset y.closed hi hj))
    (ordered D k ω w B x) issued kept ⟨j, mem, rot, le⟩

end Derived

end Proofs.BeeKEM.Security.Live.Archive.Visibility

namespace Proofs.BeeKEM.Security.Live.Wide.Origin

open Archive Archive.Visibility IdealSecret SingleChallenge

variable {P : Suite} {m n h q c ctr : Nat} {u a x : User m} {τ : Tape P}
    {z : Snapshot (User m) P} {p : P.PK} (hh : 0 < h) (K : Keys P)
    (enc : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n) (k : Nat)
    (ω : Coins (Draw P m q h) (Bits n)) (w : Nat → Bool) (A : Player P n m)

local notation "D" => generate m q h hh K enc
local notation "run" => Game.run (Source.game (Data.derived D f)) A k w ω
local notation "B" => Data.adapt D f k (Prod.fst ω) w A
local notation "fin" => Data.derivedFinal D f A k w ω

theorem held_reserved_cases (queries : Game.QueryBound A (q+1))
    (safe : BeePred (run).dag k (run).log) (hi : c ∈ (fin).seen)
    (up : (fin).ops c = .update u τ) (challenge : Query.challenge a ctr c ∈ (run).log)
    (answer : (x,z) ∈ snapshots D k ω w B) (hp : p ∈ z.held.map Prod.fst) :
    ∃ r, Used (fin) x r ∧ Retained (fin).net z.seen x k r ∧
      table ω.1 (personal q hh x r) = p ∧
      (Reserved hh (fin) c (personal q hh x r) →
        ∃ idx, entry (fin).net idx = r ∧
          (InitialOverlap (fin).net z.seen x k c idx ∨
            EarlierUse (fin) x c idx ∧ (Recovered (fin).net z.seen x c idx ∨
              r = none ∧ Reissued (fin).net z.seen x k c))) := by
  obtain ⟨r, used, key, held, classified⟩ :=
    derived_held D f k ω w A safe hi up challenge answer hp
  have bound : Bounded q (fin) := by
    rw [Data.adapt_final]
    exact bounded D k ω w ((D).adapt_bound f k ω.1 w queries)
  refine ⟨r, used, held, (key.trans (personal_value hh K enc ω.1 x r)).symm, ?_⟩
  intro reserved
  obtain ⟨idx, addr, path⟩ := (reserved_personal hh bound hi up used).mp reserved
  exact ⟨idx, addr, (classified idx addr).2 path⟩

end Proofs.BeeKEM.Security.Live.Wide.Origin

namespace Proofs.BeeKEM.Security.Live.Archive.Visibility

variable {U : Type} {P : Suite} [DecidableEq U] {y : Sample U P} {x u : U} {τ : Tape P}
    {c idx j : Nat}

def Includes (N : Network U P) (j : Nat) : Slot U → Prop
  | .layer i _ => j ∈ N.dag.atEvent i
  | _ => False

private theorem cut {α : Type} {R : α → α → Prop} {a b : α} (f : α → Prop)
    (path : Relation.ReflTransGen R a b) (ha : ¬ f a) (hb : f b) :
    ∃ m n, Relation.ReflTransGen R a m ∧ R m n ∧
      Relation.ReflTransGen R n b ∧ ¬ f m ∧ f n := by
  induction path with
  | refl => exact (ha hb).elim
  | @tail b c pre edge ih =>
    by_cases inside : f b
    · obtain ⟨m, n, left, e, right, hx, hy⟩ := ih inside
      exact ⟨m, n, left, e, right.tail edge, hx, hy⟩
    · exact ⟨b, c, pre, edge, .refl, inside, hb⟩

theorem includes_mono {m n : Slot U} (path : Ancestor y.net y.ops y.seen m n)
    (seen : Includes y.net j m) : Includes y.net j n := by
  induction path with
  | refl => exact seen
  | @tail a b _ edge ih =>
    obtain ⟨l, _, v, σ, _, d, _, rfl, src⟩ := edge
    rw [pathSlot, ite_eq_right (Nat.succ_ne_zero _)]
    rcases src with rfl | ⟨p, _, orig, _⟩
    · cases d with
      | zero => exact False.elim ih
      | succ d => exact ih
    · cases a with
      | person | spare => exact False.elim ih
      | layer i k =>
        exact y.net.dag.event_subset (y.net.dag.event_closed l)
          (Finset.mem_insert_of_mem orig.1) ih

private theorem personal_end {m : Slot U}
    (path : Ancestor y.net y.ops y.seen (.person x idx) m) :
    m = .person x idx ∨ ∃ i d, m = .layer i d := by
  rcases path.cases_tail with h | ⟨_, _, edge⟩
  · exact .inl h
  · obtain ⟨l, _, _, _, _, d, _, rfl, _⟩ := edge
    rw [pathSlot, ite_eq_right (Nat.succ_ne_zero _)]
    exact .inr ⟨_, _, rfl⟩

def Handoff (y : Sample U P) (x : U) (idx j c : Nat) : Prop :=
  ∃ i d l, i ∈ y.net.dag.past l ∧ l ∈ y.net.dag.atEvent c ∧
    j ∉ y.net.dag.atEvent i ∧ j ∈ y.net.dag.atEvent l ∧
    ∃ b σ, y.ops l = .update b σ ∧
      let t := y.net.materialize (y.net.dag.past l)
      ∃ r < t.depth, ∃ p ∈ layerPeers t b σ r,
        PeerInput y.net l b σ r p (.layer i d) ∧
        0 < (Slot.layer i d : Slot U).height y.net ∧
        Ancestor y.net y.ops y.seen (.person x idx) (.layer i d) ∧
        Ancestor y.net y.ops y.seen (pathSlot b l t.depth (r+1)) (.layer c 0) ∧
        (∀ v, Ancestor y.net y.ops y.seen v (.layer i d) → ¬ Includes y.net j v) ∧
        ∀ v, Ancestor y.net y.ops y.seen (pathSlot b l t.depth (r+1)) v → Includes y.net j v

theorem handoff (hc : c ∈ y.seen) (up : y.ops c = .update u τ)
    (path : Ancestor y.net y.ops y.seen (.person x idx) (.layer c 0))
    (mem : j ∈ y.net.dag.atEvent c)
    (out : ∀ t q, CurrentIndex y.net t x q idx → j ∉ t) :
    Handoff y x idx j c := by
  obtain ⟨m, _, left, edge, right, before, after⟩ :=
    cut (Includes y.net j) path (fun h ↦ h) mem
  obtain ⟨l, hl, b, σ, op, r, lt, rfl, src⟩ := edge
  have later := after
  rw [pathSlot, ite_eq_right (Nat.succ_ne_zero _)] at later
  have inTarget : l ∈ y.net.dag.atEvent c := by
    rw [pathSlot, ite_eq_right (Nat.succ_ne_zero _)] at right
    exact (Ancestor.expand right y.closed y.honest hc up).1
  rcases personal_end left with rfl | ⟨i, d, rfl⟩
  · have origin : ∃ p, PathOrigin y.net l b σ p (.person x idx) := by
      rcases src with eq | ⟨p, hp, input⟩
      · exact ⟨σ.key r, .inl ⟨r, lt.le, rfl, eq⟩⟩
      · exact ⟨p, .inr ⟨r, lt, hp, input.1⟩⟩
    obtain ⟨p, orig⟩ := origin
    exact (out _ p (path_index orig y.honest hl op).1 later).elim
  rcases src with eq | ⟨p, hp, input⟩
  · apply (before _).elim
    rw [eq]
    cases r with
    | zero => contradiction
    | succ r => exact later
  exact ⟨i, d, l, input.1.1, inTarget, before, later, b, σ, op, r, lt, p, hp, input,
    Ancestor.shorter left (by simp), left, right,
    fun _ pre seen ↦ before (includes_mono pre seen), fun _ post ↦ includes_mono post after⟩

end Proofs.BeeKEM.Security.Live.Archive.Visibility

namespace Proofs.BeeKEM.Security.Live.Wide.Origin

open Archive Archive.Visibility Select.Levels Proximity

variable {P : Suite} {m h q idx c j i l d r : Nat} {hh : 0 < h}
    {v : BeeKEM.Sample (User m) P} {x b : User m} {σ : Tape P} {p : P.PK}
    {seed : Draw P m q h}

def MissedChange (v : BeeKEM.Sample (User m) P) (x : User m) (l : Nat) : Prop :=
  ∃ a ∈ v.net.dag.past l, ∃ u path ds, v.net.msg a = .update u path ds ∧
    u ≠ x ∧ (v.net.materialize (v.net.dag.past a)).Member x ∧
    ∃ e ∈ v.net.dag.past l, e < a ∧ Fixed u (v.net.msg e) ∧
      Changed v.net (v.net.dag.atEvent l) a e ∧ Affects v.net x a e ∧ e ∉ v.net.dag.past a

private theorem local_change {t : Nat}
    (alloc : Allocated hh seed v) (inj : Function.Injective (table seed))
    (hl : l ∈ v.seen) (op : v.ops l = .update b σ)
    (addr : entry v.net idx = some t)
    (path : Ancestor v.net v.ops v.seen (.person x idx) (.layer l 0))
    (mem : j ∈ v.net.dag.atEvent l)
    (out : ∀ w q, CurrentIndex v.net w x q idx → j ∉ w) :
    MissedChange v x l := by
  have bad : ¬ SeesFor v.net x (v.net.dag.atEvent l) := by
    intro vis
    obtain ⟨n, key, cur, same⟩ := Lineage.current_index hl op
      (vis.current v.honest (TracePlan.separated_keys alloc inj) v.closed hl op)
      (Lineage.unique alloc hl inj) ⟨idx, addr, path⟩
    have eq : n = idx := (entry_some same).trans (entry_some addr).symm
    exact out _ key (eq ▸ cur) mem
  unfold SeesFor at bad
  push Not at bad
  obtain ⟨a, ha, u, patch, ds, eq, ne, live, e, he, lt, fx, changed, aff, no⟩ := bad
  have strict : e ∈ v.net.dag.past l := by
    rcases Finset.mem_insert.mp he with rfl | he
    · rcases Finset.mem_insert.mp ha with rfl | ha
      · exact (lt_irrefl _ lt).elim
      exact ((v.net.dag.ranked ha).not_gt lt).elim
    exact he
  have earlier := (Finset.mem_insert.mp ha).resolve_left (fun eq ↦ no (eq.symm ▸ strict))
  exact ⟨a, earlier, u, patch, ds, eq, ne, live, e, strict, lt, fx, changed, aff, no⟩

def InOrder (v : BeeKEM.Sample (User m) P) : Prop :=
  ∀ i ∈ v.seen, ∀ j ∈ v.seen, i < j →
    (v.ops i).author = (v.ops j).author → i ∈ v.net.dag.past j

private theorem other_author (sep : SeparatedKeys v.net v.ops v.seen)
    (ord : InOrder v) (rot : (v.net.msg j).Rotates x)
    (hl : l ∈ v.seen) (op : v.ops l = .update b σ)
    (lt : r < (v.net.materialize (v.net.dag.past l)).depth)
    (hp : p ∈ layerPeers (v.net.materialize (v.net.dag.past l)) b σ r)
    (input : PeerInput v.net l b σ r p (.layer i d))
    (before : j ∉ v.net.dag.atEvent i) (later : j ∈ v.net.dag.atEvent l) :
    ∃ a, a ≠ x ∧ a ≠ b ∧ (v.net.materialize (v.net.dag.past l)).Member a ∧
      LastUpdate v.net (v.net.dag.past l) a i := by
  have hi := v.closed _ hl input.1.1
  obtain ⟨src, origin, latest⟩ := current_peer v.closed v.honest hl hp
  have eq := sep.layer p i d src ⟨hi, input.1.2.1⟩ (origin.issued v.closed hl op lt)
  subst src
  obtain ⟨a, ne, live, last⟩ := latest
  refine ⟨a, ?_, ne, live, last⟩
  rintro rfl
  rcases Finset.mem_insert.mp later with eq | past
  · subst j
    have own := Archive.author hl rot
    rw [op] at own
    exact ne own.symm
  have hj := v.closed _ hl past
  rcases (last.2.2 j past rot).eq_or_lt with rfl | lt
  · exact before (Finset.mem_insert_self ..)
  exact before (Finset.mem_insert_of_mem
    (ord _ hj _ hi lt ((Archive.author hj rot).trans (Archive.author hi last.2.1).symm)))

def Crossing (v : BeeKEM.Sample (User m) P) (x : User m) (idx j c : Nat) : Prop :=
  ∃ i d l, i ∈ v.net.dag.past l ∧ l ∈ v.net.dag.atEvent c ∧
    j ∉ v.net.dag.atEvent i ∧ j ∈ v.net.dag.atEvent l ∧ MissedChange v x l ∧
    ∃ b σ, v.ops l = .update b σ ∧
      let t := v.net.materialize (v.net.dag.past l)
      ∃ r < t.depth, ∃ p ∈ layerPeers t b σ r,
        PeerInput v.net l b σ r p (.layer i d) ∧
        Ancestor v.net v.ops v.seen (.person x idx) (.layer i d) ∧
        Ancestor v.net v.ops v.seen (pathSlot b l t.depth (r+1)) (.layer c 0) ∧
        ∃ a, a ≠ x ∧ a ≠ b ∧ t.Member a ∧ LastUpdate v.net (v.net.dag.past l) a i

theorem crossing {t : Nat}
    (alloc : Allocated hh seed v) (inj : Function.Injective (table seed))
    (ord : InOrder v) (hc : c ∈ v.seen) (addr : entry v.net idx = some t)
    (rot : (v.net.msg j).Rotates x)
    (out : ∀ w q, CurrentIndex v.net w x q idx → j ∉ w)
    (cross : Handoff v x idx j c) : Crossing v x idx j c := by
  obtain ⟨i, d, l, hi, hl, before, later, b, σ, op, r, lt, p, hp, input, _, left, right, _⟩ := cross
  have seen := v.net.dag.event_subset v.closed hc hl
  have path : Ancestor v.net v.ops v.seen (.person x idx) (.layer l 0) :=
    (left.tail ⟨l, seen, b, σ, op, r, lt, rfl, .inr ⟨p, hp, input⟩⟩).trans
      (Ancestor.focus v.honest seen op lt)
  exact ⟨i, d, l, hi, hl, before, later, local_change alloc inj seen op addr path later out,
    b, σ, op, r, lt, p, hp, input, left, right,
    other_author (TracePlan.separated_keys alloc inj) ord rot seen op lt hp input before later⟩

end Proofs.BeeKEM.Security.Live.Wide.Origin

namespace Proofs.BeeKEM.Security.Live.Wide.Origin

open Archive Archive.Visibility IdealSecret SingleChallenge

variable {P : Suite} {m n h q c ctr : Nat} {u a x : User m} {τ : Tape P}
    {z : Snapshot (User m) P} {p : P.PK} (K : Keys P)
    (enc : P.SK ↪ Bits n) (f : Transform (Draw P m q (h+1)) n) (k : Nat)
    (ω : Coins (Draw P m q (h+1)) (Bits n)) (w : Nat → Bool) (A : Player P n m)

local notation "hh" => Nat.succ_pos h
local notation "D" => generate m q (h+1) hh K enc
local notation "run" => Game.run (Source.game (Data.derived D f)) A k w ω
local notation "B" => Data.adapt D f k (Prod.fst ω) w A
local notation "fin" => Data.derivedFinal D f A k w ω

theorem held_rotation (queries : Game.QueryBound A (q+1)) (room : Nat.clog 2 (q+2) ≤ h)
    (safe : BeePred (run).dag k (run).log) (hi : c ∈ (fin).seen)
    (up : (fin).ops c = .update u τ) (challenge : Query.challenge a ctr c ∈ (run).log)
    (answer : (x,z) ∈ snapshots D k ω w B) (hp : p ∈ z.held.map Prod.fst) :
    ∃ r, Used (fin) x r ∧ Retained (fin).net z.seen x k r ∧
      table ω.1 (personal q hh x r) = p ∧
      (Reserved hh (fin) c (personal q hh x r) →
        ∃ idx, entry (fin).net idx = r ∧
          Ancestor (fin).net (fin).ops (fin).seen (.person x idx) (.layer c 0) ∧
          ((r = none ∧ (InitialOverlap (fin).net z.seen x k c idx ∨
            EarlierUse (fin) x c idx ∧ (Recovered (fin).net z.seen x c idx ∨
              Reissued (fin).net z.seen x k c))) ∨
           (∃ t, r = some t ∧ idx = t+1 ∧ EarlierUse (fin) x c idx ∧
             ∃ j ∈ (fin).net.dag.atEvent c, ((fin).net.msg j).Rotates x ∧
               j ∉ z.seen ∧ t < j ∧
               (∀ e ∈ z.seen, ∀ b, ((fin).net.msg e).Rotates b → e ∈ (fin).net.dag.past j) ∧
               Handoff (fin) x idx j c ∧
               (¬ Function.Injective (table ω.1) ∨ Crossing (fin) x idx j c)))) := by
  obtain ⟨r, used, key, held, classified⟩ :=
    derived_held D f k ω w A safe hi up challenge answer hp
  have alloc : Allocated hh ω.1 (fin) := by
    rw [Data.adapt_final]
    exact allocated hh K enc k ω w ((D).adapt_bound f k ω.1 w queries)
      (Nat.lt_succ_of_le room)
  have ordered : InOrder (fin) := by
    rw [Data.adapt_final]
    intro i hi j hj lt eq
    exact ordered_at («D» := D) hi hj lt eq
  refine ⟨r, used, held, (key.trans (personal_value hh K enc ω.1 x r)).symm, ?_⟩
  intro reserved
  obtain ⟨idx, addr, path⟩ := (reserved_personal hh alloc.bound hi up used).mp reserved
  refine ⟨idx, addr, path, ?_⟩
  rcases (classified idx addr).2 path with initial | ⟨old, recov | ⟨none, reissue⟩⟩
  · exact .inl ⟨addr.symm.trans initial.initial, .inl initial⟩
  · cases r with
    | none => exact .inl ⟨rfl, .inr ⟨old, .inl recov⟩⟩
    | some t =>
      obtain ⟨j, mem, rot, absent, le, all, out⟩ := recov
      have step := handoff hi up path mem out
      refine .inr ⟨t, rfl, entry_some addr, old, j, mem, rot, absent,
        (entry_some addr).ge.trans le, all, step, ?_⟩
      by_cases inj : Function.Injective (table ω.1)
      · exact .inr (crossing alloc inj ordered hi addr rot out step)
      · exact .inl inj
  · exact .inl ⟨none, .inr ⟨old, .inr reissue⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Origin
