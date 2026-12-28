module

public import Proofs.BeeKEMVariants.D1.Wire.WireHeadRange
public import Proofs.BeeKEMVariants.D1.Transport.NameOrder

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire.Meta

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry Stage Boundary
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M z n : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
    {S : Setup P bits} {W : Wire P} {A : Type}

abbrev Item (M : ℕ) := Head.LocalName.Packet (Fin M) Unit

def intake (x : Fin M) (authentic : Auth M) (group : Word) : List Word → Option (List (Item M))
  | [] => some []
  | u :: us => do
    let v ← accept x authentic group u
    let tail ← intake x authentic group us
    pure (cachePacket v :: tail)

theorem intake_encode (x : Fin M) (authentic : Auth M) (group : Word)
    (vs : List (Frame (Fin M)))
    (ok : ∀ v ∈ vs, v.fits ∧ v.group = group)
    (confirmed : ∀ v ∈ vs, authentic v.info.header.name.1 (signed x v) v.auth = true) :
    intake x authentic group (vs.map (encode x)) = some (vs.map cachePacket) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have pass : accept x authentic group (encode x v) = some v := by
      obtain ⟨fit,eq⟩ := ok _ (List.mem_cons_self ..)
      exact (accept_iff ..).mpr ⟨⟨⟨fit,rfl⟩,confirmed _ (List.mem_cons_self ..)⟩,eq⟩
    have tail := ih (fun _ h ↦ ok _ (List.mem_cons_of_mem _ h))
      (fun _ h ↦ confirmed _ (List.mem_cons_of_mem _ h))
    rw [List.map_cons,intake,pass,tail]
    rfl

variable (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))} {k : Code Word}

def Produced (W : Wire P) (n : ℕ) (k : Code Word) (group : Word)
    (main aux : Tags M) (v : Frame (Fin M)) :=
  (∃ q : Fin Q, q.val < n ∧ ∃ a, tr.Posted q a ∧
    v = message tr W q a k group (tagAt tr main q a)) ∨
  (∃ q : Fin Q, q.val < n ∧ ∃ y i rs, (tr.idx q).plan (tr.cmd q) = .receive y i ∧
    (afterStation tr q y).files = issued tr q y rs :: (station tr q y).files ∧
    v = letter (tr.idx q).state group aux (issued tr q y rs))

theorem produced_fit (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    {group : Word} {main aux : Tags M} {v : Frame (Fin M)}
    (made : Produced tr W n k group main aux v) :
    v.fits ∧ v.group = group := by
  rcases made with ⟨q,_,a,pub,rfl⟩ | ⟨q,_,y,i,rs,_,_,rfl⟩
  · exact ⟨message_fits tr honest pub ok _ _,rfl⟩
  exact ⟨rfl,rfl⟩

theorem pool_iff (last : n ≤ Q) (W : Wire P) (k : Code Word) (group : Word)
    (main aux : Tags M) (item : Item M) :
    pool tr n item ↔
      ∃ v, Produced tr W n k group main aux v ∧ cachePacket v = item := by
  constructor
  · intro source
    cases source with
    | @main h mem =>
      obtain ⟨q,lt,a,pub,rfl⟩ := (original_iff tr last _).mp mem
      rw [causal_stable tr pub lt last]
      exact ⟨_,.inl ⟨q,lt,a,pub,rfl⟩,rfl⟩
    | @aux y f mem =>
      obtain ⟨q,lt,i,rs,got,eq,rfl⟩ := inserted tr last f mem
      refine ⟨_,.inr ⟨q,lt,y,i,rs,got,eq,rfl⟩,?_⟩
      have hit : issued tr q y rs ∈ (afterStation tr q y).files := by rw [eq]; exact .head _
      rw [letter,← received_stable tr got hit,afterState,
        ← stored_stable tr (show q.val+1 ≤ n from lt) last (y := y) hit,cache_attach]
  rintro ⟨v,(⟨q,lt,a,pub,rfl⟩ | ⟨q,lt,y,i,rs,got,eq,rfl⟩),rfl⟩
  · exact archive_real tr pub lt last
  have hit : issued tr q y rs ∈ (afterStation tr q y).files := by rw [eq]; exact .head _
  exact archive_later tr got lt last hit _ _

def localToken (M : ℕ) : Head.LocalName.Hot.Authorize (Fin M) Unit := fun _ _ _ ↦ ()

theorem local_pool (last : n ≤ Q) :
    Head.LocalName.Hot.OnWire (localToken M) tr.anchor (requests tr n) = pool tr n := by
  rw [Head.LocalName.Hot.source,pool,← requests_run tr n last]
  rfl

theorem realize (last : n ≤ Q) (W : Wire P) (k : Code Word) (group : Word)
    (main aux : Tags M) (xs : List (Item M))
    (mem : ∀ x ∈ xs, pool tr n x) :
    ∃ vs : List (Frame (Fin M)), vs.map cachePacket = xs ∧
      ∀ v ∈ vs, Produced tr W n k group main aux v := by
  induction xs with
  | nil => exact ⟨[],rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨v,made,rfl⟩ := (pool_iff tr last W k group main aux x).mp (mem _ (List.mem_cons_self ..))
    obtain ⟨vs,rfl,all⟩ := ih fun _ h ↦ mem _ (List.mem_cons_of_mem _ h)
    refine ⟨v :: vs,rfl,?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | old
    · exact made
    exact all _ old

theorem in_pool {xs : List (Item M)} {start finish : Head.LocalName.Cache (Fin M)}
    (path : Head.LocalName.Path (pool tr n) start xs finish) :
    ∀ x ∈ xs, pool tr n x := by
  induction path with
  | nil => simp
  | cons src _ _ ih =>
    intro x mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact src
    exact ih _ tail

open Head.LocalName in

theorem local_graph (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : Seed S z, k.ok (W.pk z (generate S z v).1))
    (last : n ≤ Q) (group : Word) (main aux : Tags M) {s : View} {ids : List ℕ}
    (sub : s ⊆ (tr.base n).state.hist.seen)
    (closed : (tr.base n).state.hist.dag.Closed s)
    (top : Topo (tr.base n).state.hist.dag s ids) :
    let st := (tr.base n).state
    ∃ (vs : List (Frame (Fin M))) (xs : List (Item M)) (out : Head.LocalName.Cache (Fin M)) (good : Order.Good xs),
      (∀ v ∈ vs, Produced tr W n k group main aux v) ∧
      vs.map cachePacket = xs ∧
      (∀ x (authentic : Auth M), (∀ v ∈ vs, authentic v.info.header.name.1 (signed x v) v.auth = true) →
        intake x authentic group (vs.map (encode x)) = some xs) ∧
      Path (pool tr n) (fun _ ↦ none) xs out ∧
      visible xs = ids.map (Head.LocalName.address st) ∧ (visible xs).Nodup ∧
      ∀ i ∈ s, Order.look xs (Order.pos ids i) = some (Head.LocalName.address st i) ∧
        Order.slot xs (Head.LocalName.address st i) = Order.pos ids i ∧
        (Order.graph xs good).past (Order.pos ids i) = (st.hist.dag.past i).image (Order.pos ids) := by
  have eq : Head.LocalName.final tr.anchor (requests tr n) = (tr.base n).state :=
    requests_run tr n last
  have run := Order.local_graph (localToken M) tr.anchor (requests tr n) (s := s) (ids := ids)
  rw [eq,local_pool tr last] at run
  obtain ⟨xs,out,good,path,seq,nd,all⟩ := run sub closed top
  obtain ⟨vs,proj,made⟩ := realize tr last W k group main aux xs (in_pool tr path)
  refine ⟨vs,xs,out,good,made,proj,?_,path,seq,nd,all⟩
  intro x authentic confirm
  rw [intake_encode x authentic group vs (fun v h ↦ produced_fit tr honest ok (made v h)) confirm,proj]

end BeeKEMVariants.Dynamic.D1Wire.Meta
