module

public import Mathlib.Data.List.GetD
public import Proofs.BeeKEM.PPT.Scalar.Record
public import Proofs.BeeKEM.PPT.Frontier.Fields
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
public import Proofs.BeeKEM.PPT.Scalar.Primitives

@[expose] public section

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record

open IdealSecret Finset
open scoped BigOperators
variable {P : Suite} {D N n b l c : ℕ} {State : Type}

def contrast (k : Bits b) (g : Bits b → ℝ) : ℝ := g k - 𝔼 y, g y

def selected (e : P.DK ≃ Bits b) (pair : Bits l → P.PK × P.SK)
    (coin : Bits c → P.Coins) (z : Player P D N b State) (q p : P.PK) (m : P.SK) : ℝ :=
  𝔼 x : Tail N l, 𝔼 y : Tail D l, 𝔼 u,
    contrast (e (P.share q m)) (chosen coin z q p (pair ∘ x) (pair ∘ y) m u)

abbrev Decode (P : Suite) (n b : ℕ) := P.PK → P.PK → Tail n b → Bits b → ℝ

def embedded (K : Keys P) (e : P.DK ≃ Bits b) (pair : Bits l → P.PK × P.SK)
    (coin : Bits c → P.Coins) (write : Packet P D N → Tail n b)
    (read : Decode P n b) (a f p q : Public P n)
    (t : Bits (Product.tapeWidth (payload pair coin write) c)) : ℝ :=
  let H := payload pair coin write
  let ct := (Product.suite e coin H).enc (pack (table e a (K.sk ∘ f))) (K.sk ∘ p) t
  let g := scalar e (K.sk ∘ a) f ct (read (q none) (p none))
  g (pack (table e q (K.sk ∘ p))) - 𝔼 u, g u

def Good (K : Keys P) (pair : Bits l → P.PK × P.SK)
    (coin : Bits c → P.Coins) (write : Packet P D N → Tail n b)
    (z : Player P D N b State) (read : Decode P n b) (q p : P.PK) : Prop :=
  ∀ t, ∀ y : Bits b,
    let r := row (seed D N pair coin t) (K.sk p)
    read q p (write r) y = project z q p r y

theorem point (K : Keys P) (e : P.DK ≃ Bits b) (pair : Bits l → P.PK × P.SK)
    (coin : Bits c → P.Coins) (write : Packet P D N → Tail n b)
    (z : Player P D N b State) (read : Decode P n b) (a f p q : Public P n)
    (t : Bits (Product.tapeWidth (payload pair coin write) c))
    (hg : 0 < b → Good K pair coin write z read (q none) (p none)) :
    embedded K e pair coin write read a f p q t =
      contrast (e (P.share (q none) (K.sk (p none))))
        (project z (q none) (p none)
          (row (seed D N pair coin
            (Product.coinTapes (payload pair coin write) c t).2) (K.sk (p none)))) := by
  let u := Product.coinTapes (payload pair coin write) c t
  have h := transfer K e a f p q (coin ∘ u.1) (seed D N pair coin u.2)
    write (read (q none) (p none))
  refine h.trans ?_
  cases b with
  | zero =>
      exact (width_zero _ _).trans (width_zero _ _).symm
  | succ w =>
      exact congrArg (contrast (e (P.share (q none) (K.sk (p none)))))
        (funext (hg (Nat.succ_pos _) u.2))

theorem coin_mean (K : Keys P) (e : P.DK ≃ Bits b) (pair : Bits l → P.PK × P.SK)
    (coin : Bits c → P.Coins) (write : Packet P D N → Tail n b)
    (z : Player P D N b State) (read : Decode P n b) (a f p q : Public P n)
    (hg : 0 < b → Good K pair coin write z read (q none) (p none)) :
    (𝔼 t, embedded K e pair coin write read a f p q t) =
      selected e pair coin z (q none) (p none) (K.sk (p none)) := by
  let H := payload pair coin write
  let g := fun t => contrast (e (P.share (q none) (K.sk (p none))))
    (project z (q none) (p none) (row (seed D N pair coin t) (K.sk (p none))))
  let w := fun s : (Addresses n → Bits c) × Bits (length D N l c) => g s.2
  refine (Fintype.expect_equiv (Product.coinTapes H c) _ w
    (fun t => point K e pair coin write z read a f p q t hg)).trans ?_
  refine (uniform_product w).trans ?_
  simp only [w, Fintype.expect_const]
  exact seed_law pair coin z (q none) (p none) (K.sk (p none))
    (contrast (e (P.share (q none) (K.sk (p none)))))

abbrev Observe (P : Suite) :=
  P.PK × P.SK → P.PK → P.PK → P.PK → P.CT → P.DK → ℝ

def trial (e : P.DK ≃ Bits b) (coin : Bits c → P.Coins) (obs : Observe P)
    (a f p q : P.PK × P.SK) (t : Bits c) : ℝ :=
  let ct := P.enc (P.share a.1 f.2) p.2 (coin t)
  let g := obs a f.1 p.1 q.1 ct
  g (P.share q.1 p.2) - 𝔼 u, g (e.symm u)

def oneMean (e : P.DK ≃ Bits b) (pair : Bits l → P.PK × P.SK)
    (coin : Bits c → P.Coins) (obs : Observe P) : ℝ :=
  𝔼 i, 𝔼 j, 𝔼 x, 𝔼 y, 𝔼 t, trial e coin obs (pair i) (pair j) (pair x) (pair y) t

def manyMean (e : P.DK ≃ Bits b) (pair : Bits l → P.PK × P.SK)
    (coin : Bits c → P.Coins) (z : Player P D N b State) : ℝ :=
  𝔼 x, 𝔼 y, selected e pair coin z (pair y).1 (pair x).1 (pair x).2

def packRead (e : P.DK ≃ Bits b) (coin : Bits c → P.Coins)
    (H : Product.Payload P n b) (read : Decode P n b) : Observe (Product.suite e coin H) :=
  fun a f p q ct => scalar e a.2 f ct (read (q none) (p none))

def packPairs (pair : Bits l → P.PK × P.SK) (n : ℕ) (t : Bits (Product.headWidth n l)) :
    Public P n × Private P n :=
  let g := pair ∘ (Product.tapes n l t)
  (Prod.fst ∘ g, Prod.snd ∘ g)

theorem pack_sk (K : Keys P) (pair : Bits l → P.PK × P.SK)
    (hp : ∀ i, K.sk (pair i).1 = (pair i).2)
    (t : Bits (Product.headWidth n l)) :
    (packPairs pair n t).2 = K.sk ∘ (packPairs pair n t).1 := by
  funext i
  exact (hp _).symm

theorem first_mean (n l : ℕ) (g : Bits l → ℝ) :
    (𝔼 t, g (Product.tapes n l t none)) = 𝔼 x, g x := by
  let h : Head n l → ℝ := fun t => g t.1
  refine (Fintype.expect_equiv (Product.splitHead n l) _ h (fun _ => rfl)).trans ?_
  rw [uniform_product]
  simp only [h, Fintype.expect_const]

theorem trial_packed (K : Keys P) (e : P.DK ≃ Bits b) (pair : Bits l → P.PK × P.SK)
    (coin : Bits c → P.Coins) (write : Packet P D N → Tail n b)
    (read : Decode P n b) (a f p q : Public P n)
    (t : Bits (Product.tapeWidth (payload pair coin write) c)) :
    trial (P := Product.suite e coin (payload pair coin write))
      (Product.blocks n b).symm id (packRead e coin (payload pair coin write) read)
      (a, K.sk ∘ a) (f, K.sk ∘ f) (p, K.sk ∘ p) (q, K.sk ∘ q) t =
        embedded K e pair coin write read a f p q t := by
  dsimp only [trial, packRead, embedded]
  refine congrArg (_ - ·) ?_
  exact Fintype.expect_equiv (Product.blocks n b) _ _ (fun _ => rfl)

def productReaderMean (e : P.DK ≃ Bits b) (pair : Bits l → P.PK × P.SK)
    (coin : Bits c → P.Coins) (write : Packet P D N → Tail n b) (read : Decode P n b) : ℝ :=
  oneMean (P := Product.suite e coin (payload pair coin write))
    (Product.blocks n b).symm (packPairs pair n) id (packRead e coin (payload pair coin write) read)

theorem packed_mean (K : Keys P) (e : P.DK ≃ Bits b) (pair : Bits l → P.PK × P.SK)
    (coin : Bits c → P.Coins) (write : Packet P D N → Tail n b)
    (z : Player P D N b State) (read : Decode P n b)
    (hp : ∀ i, K.sk (pair i).1 = (pair i).2)
    (hg : ∀ x y, 0 < b → Good K pair coin write z read (pair y).1 (pair x).1) :
    productReaderMean e pair coin write read = manyMean e pair coin z := by
  let pick := fun t => Product.tapes n l t none
  let direct := fun x y => selected e pair coin z (pair y).1 (pair x).1 (pair x).2
  let goal := 𝔼 x, 𝔼 y, direct (pick x) (pick y)
  suffices productReaderMean e pair coin write read =
      𝔼 _ : Bits (Product.headWidth n l), 𝔼 _ : Bits (Product.headWidth n l), goal by
    rw [this, Fintype.expect_const, Fintype.expect_const]
    refine Eq.trans ?_ (first_mean n l (fun x => 𝔼 y, direct x y))
    exact expect_congr rfl fun x _ => first_mean n l (direct (pick x))

  unfold productReaderMean oneMean
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => ?_
  let pk := fun t => (packPairs pair n t).1
  have pe (t) : packPairs pair n t = (pk t, K.sk ∘ pk t) :=
    Prod.ext rfl (pack_sk K pair hp t)
  refine Eq.trans ?_ ((coin_mean K e pair coin write z read (pk i) (pk j) (pk x) (pk y)
    (hg (pick x) (pick y))).trans ?_)
  · refine expect_congr rfl fun t _ => ?_
    rw [pe i, pe j, pe x, pe y]
    exact trial_packed K e pair coin write read _ _ _ _ _
  · exact congrArg (selected e pair coin z (pk y none) (pk x none)) (hp (pick x))

end Proofs.BeeKEM.Security.ScalarTransfer.Record

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar

open PPT PPT.Frontier Cslib Turing.MultiTapeTM
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

abbrev Test := ℕ × Word × Word × Word × Word × Word × Word × Word

abbrev code : Test ↪ Word :=
  encProd encUnary (encProd encBits (encProd encBits (encProd encBits
    (encProd encBits (encProd encBits (encProd encBits encBits))))))

abbrev Time (Z : Test → Bool) := ComputableInPolyTime Z code encBool

variable {P : ℕ → Suite} {bits : ℕ → ℕ}

def observe (S : Setup P bits) (W : Wire P) (Z : Test → Bool) (z : ℕ)
    (ω : Word) : Record.Observe (P z) := fun a f p q ct u =>
  if Z (z,ω,Fields.pairCode S W z a,W.pk z f,W.pk z p,W.pk z q,W.ct z ct,List.ofFn (S.enc z u))
  then 1 else 0

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Projection

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {R : ℕ → Suite} {bits : ℕ → ℕ} {σ : Type} {D N : ℕ}

structure Stages (σ : Type) where
  plan : ℕ × Word × Word × Word → σ × List ℕ
  run : ℕ × σ × Word × Word × Word × Word → Bool

structure Time (s : σ ↪ Word) (A : Stages σ) : Prop where
  plan : ComputableInPolyTime A.plan
    (encProd encUnary (encProd encBits (encProd encBits encBits))) (encProd s (encList encUnary))
  run : ComputableInPolyTime A.run
    (encProd encUnary (encProd s (encProd encBits (encProd encBits (encProd encBits encBits)))))
    encBool

def layer (D : ℕ) (choice : List ℕ) (i : ℕ) : ℕ :=
  let j := choice.getD i 0
  if j < D then j else 0

def selected (D N : ℕ) (choice : List ℕ) (cells : Word) : Word :=
  Fields.tab N (fun i => Fields.get (Fields.get cells (layer D choice i)) i)

def score (A : Stages σ) (z D N : ℕ) (ω : Word) (v : Word × Word × Word × Word) : Bool :=
  let record := v.2.2.1
  let front := Fields.left record
  let t := A.plan (z,ω,v.1,Fields.left front)
  A.run (z,t.1,Fields.right front,v.2.1,selected D N t.2 (Fields.right record),v.2.2.2)

def positions (D N : ℕ) (hd : 0 < N → 0 < D) (choice : List ℕ) (i : Fin N) : Fin D :=
  ⟨layer D choice i.val,by
    simp only [layer]
    split
    · assumption
    · exact hd (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

theorem positions_valid (hd : 0 < N → 0 < D) (v : Fin N → Fin D) :
    positions D N hd (List.ofFn (fun i => (v i).val)) = v := by
  funext i
  apply Fin.ext
  simp only [positions,layer]
  rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  exact ite_eq_left (v i).isLt

def model (S : Setup R bits) (W : Wire R) (A : Stages σ) (z D N : ℕ) (ω : Word)
    (hd : 0 < N → 0 < D) : Player (R z) D N (bits z) σ where
  plan q old :=
    let t := A.plan (z,ω,W.pk z q,Fields.arr (fun i => Fields.pairCode S W z (old i)))
    (t.1, positions D N hd t.2)
  run st f p ct y :=
    if A.run (z,st,Fields.publicCode W z f,W.pk z p,Fields.cipherCode W z ct,List.ofFn y)
    then 1 else 0

theorem selected_value (W : Wire R) (z : ℕ) (hd : 0 < N → 0 < D) (choice : List ℕ)
    (cells : Fin D → Fin N → (R z).CT) :
    selected D N choice (Fields.arr fun j => Fields.cipherCode W z (cells j)) =
    Fields.cipherCode W z (fun i => cells (positions D N hd choice i) i) := by
  unfold selected Fields.cipherCode
  apply Fields.tab_eq
  intro i
  let j := positions D N hd choice i
  have eq : layer D choice i.val = j.val := rfl
  rw [eq, Fields.get_arr, Fields.get_arr]

theorem score_write (S : Setup R bits) (W : Wire R) (A : Stages σ) (z : ℕ) (ω : Word)
    (hd : 0 < N → 0 < D) (q p : (R z).PK) (r : Packet (R z) D N) (y : Bits (bits z)) :
    (if score A z D N ω (W.pk z q,W.pk z p,Record.Machine.write S W z r,List.ofFn y)
      then 1 else 0 : ℝ) =
      project (model S W A z D N ω hd) q p r y := by
  simp only [score, Record.Machine.write, Fields.left_pair, Fields.right_pair,
    selected_value W z hd, project, model]

section Time

variable {Y : Type} {e : Y ↪ Word} {z d n : Y → ℕ} {g : Y → List ℕ}
    {ω q p recd u : Y → Word} {s : σ ↪ Word} {A : Stages σ}

theorem selected_time (hd : ComputableInPolyTime d e encUnary)
    (hn : ComputableInPolyTime n e encUnary)
    (hg : ComputableInPolyTime g e (encList encUnary)) (hr : ComputableInPolyTime recd e encBits) :
    ComputableInPolyTime (fun a => selected (d a) (n a) (g a) (recd a)) e encBits := by
  have x := ComputableInPolyTime.fst e encUnary
  have i := ComputableInPolyTime.snd e encUnary
  have j := listGetDWithInput (hg.comp x) i 0
  have actual := (unary_lt' j (hd.comp x)).ite_decide j (.const 0)
  exact Fields.tab_time (f := fun a i => Fields.get (Fields.get (recd a) (layer (d a) (g a) i)) i)
    hn (Fields.get_time (Fields.get_time (hr.comp x) actual) i)

theorem score_time (ht : Time s A) (hz : ComputableInPolyTime z e encUnary)
    (hd : ComputableInPolyTime d e encUnary) (hn : ComputableInPolyTime n e encUnary)
    (hω : ComputableInPolyTime ω e encBits) (hq : ComputableInPolyTime q e encBits)
    (hp : ComputableInPolyTime p e encBits) (hr : ComputableInPolyTime recd e encBits)
    (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime
      (fun a => score A (z a) (d a) (n a) (ω a) (q a,p a,recd a,u a)) e encBool := by
  have front := Fields.left_time hr
  have t := ht.plan.comp (hz.prod (hω.prod (hq.prod (Fields.left_time front))))
  have focus := Fields.right_time front
  have selected := selected_time hd hn t.snd' (Fields.right_time hr)
  exact ht.run.comp (hz.prod (t.fst'.prod (focus.prod (hp.prod (selected.prod hu)))))

end Time

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Projection

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Padding

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {R : ℕ → Suite} {bits copies D N L : ℕ → ℕ} {n b : ℕ}
    {S : Setup R bits} {W : Wire R} {H : ∀ z, Payload (R z) (copies z) (bits z)}
    {C : PPT.Local}

def replay (C : PPT.Local) (z n b : ℕ) (old focus ct : Word) : Word :=
  let key := C.share (z,focus,old)
  Fields.left ((key.drop (headWidth n b)).zipWith Bool.xor (Fields.right ct))

theorem replay_time {A : Type} {e : A ↪ Word} {z n b : A → ℕ} {x y w : A → Word}
    (ht : LocalTime C) (hz : ComputableInPolyTime z e encUnary)
    (hn : ComputableInPolyTime n e encUnary) (hb : ComputableInPolyTime b e encUnary)
    (hx : ComputableInPolyTime x e encBits) (hy : ComputableInPolyTime y e encBits)
    (hw : ComputableInPolyTime w e encBits) :
    ComputableInPolyTime (fun a => replay C (z a) (n a) (b a) (x a) (y a) (w a)) e encBits := by
  have k := ht.share.comp (hz.prod (hy.prod hx))
  have t := Machine.skip_time k (unary_add' hb (unary_mul' hn hb))
  exact Fields.left_time (bitsZipWithInput Bool.xor t (Fields.right_time hw))

theorem tail_drop (k : Block n b) :
    (List.ofFn ((blocks n b).symm k)).drop (headWidth n b) =
      List.ofFn ((vector n b).symm k.2) := by
  change (List.ofFn ((cut (headWidth n b) (n*b)).symm
    ((splitHead n b).symm k.1, (vector n b).symm k.2))).drop (headWidth n b) = _
  rw [KeyLaw.split_right, Equiv.apply_symm_apply]

theorem replay_value (ok : ShareCorrect (setup S H) (wire S H W) C) (z : ℕ)
    (s : Private (R z) (copies z)) (f : Public (R z) (copies z))
    (y : Cipher (R z) (copies z) (bits z)) :
    replay C z (copies z) (bits z) (message (setup S H) z s)
      ((wire S H W).pk z f) ((wire S H W).ct z y) =
    Fields.left (tailWord (copies z) (bits z) (shift (pack (table (S.key z) f s)).2 y.2)) := by
  unfold replay
  rw [ok]
  change Fields.left (((List.ofFn ((blocks (copies z) (bits z)).symm
    (pack (table (S.key z) f s)))).drop (headWidth (copies z) (bits z))).zipWith Bool.xor
      (Fields.right (Fields.pair (wordArray (copies z) (W.ct z) y.1)
        (tailWord (copies z) (bits z) y.2)))) = _
  rw [tail_drop, Fields.right_pair]
  exact congrArg Fields.left (Machine.tail_correct _ _)

theorem replay_honest (ok : ShareCorrect (setup S H) (wire S H W) C) (z : ℕ)
    (a f : Public (R z) (copies z)) (m : Private (R z) (copies z))
    (t : Addresses (copies z) → (R z).Coins) (u : Bits (H z).length) :
    let y := enclose (S.key z) (pack (table (S.key z) a ((S.K z).sk ∘ f)))
      m t ((H z).seed u) (H z).write
    replay C z (copies z) (bits z) (message (setup S H) z ((S.K z).sk ∘ a))
      ((wire S H W).pk z f) ((wire S H W).ct z y) =
    Fields.left (tailWord (copies z) (bits z) ((H z).write (row ((H z).seed u) (m none)))) := by
  dsimp only
  rw [replay_value ok, symmetric (S.K z) (S.key z) a f]
  simp only [enclose, twice]

theorem candidate (k : Block n b) :
    part b 0 (List.ofFn ((blocks n b).symm k)) = List.ofFn k.1.1 := by
  rw [show 0 = index (none : Addresses n) from rfl, part_head, Equiv.apply_symm_apply]
  rfl

theorem label {α : Type} (e : α ↪ Word) (x : Addresses n → α) :
    Fields.get (wordArray n e x) 0 = e (x none) :=
  Machine.array_read e x none

def present (C : PPT.Local) (z n b : ℕ) (old focus pk q ct key : Word) : Word × Word × Word × Word :=
  (Fields.get q 0,Fields.get pk 0,replay C z n b old focus ct,part b 0 key)

theorem present_time {A : Type} {e : A ↪ Word} {z n b : A → ℕ} {x f p q w u : A → Word}
    (ht : LocalTime C) (hz : ComputableInPolyTime z e encUnary)
    (hn : ComputableInPolyTime n e encUnary) (hb : ComputableInPolyTime b e encUnary)
    (hx : ComputableInPolyTime x e encBits) (hf : ComputableInPolyTime f e encBits)
    (hp : ComputableInPolyTime p e encBits) (hq : ComputableInPolyTime q e encBits)
    (hw : ComputableInPolyTime w e encBits) (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime
      (fun a => present C (z a) (n a) (b a) (x a) (f a) (p a) (q a) (w a) (u a))
      e (encProd encBits (encProd encBits (encProd encBits encBits))) :=
  (Fields.get_time hq (.const 0)).prod ((Fields.get_time hp (.const 0)).prod
    ((replay_time ht hz hn hb hx hf hw).prod (part_time hb (.const 0) hu)))

theorem present_value (ok : ShareCorrect (setup S H) (wire S H W) C) (z : ℕ)
    (s : Private (R z) (copies z)) (f p q : Public (R z) (copies z))
    (y : Cipher (R z) (copies z) (bits z)) (u : Block (copies z) (bits z)) :
    present C z (copies z) (bits z) (message (setup S H) z s)
      ((wire S H W).pk z f) ((wire S H W).pk z p) ((wire S H W).pk z q)
      ((wire S H W).ct z y) (List.ofFn ((setup S H).enc z u)) =
    (W.pk z (q none),W.pk z (p none),
      Fields.left (tailWord (copies z) (bits z) (shift (pack (table (S.key z) f s)).2 y.2)),
      List.ofFn u.1.1) := by
  unfold present
  rw [replay_value ok]
  exact Prod.ext (label _ q) (Prod.ext (label _ p) (Prod.ext rfl (candidate u)))

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Padding

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Projection

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {R : ℕ → Suite} {bits copies : ℕ → ℕ} {σ : Type} {D N n l c : ℕ}
    {S : Setup R bits} {W : Wire R} {H : ∀ z, Payload (R z) (copies z) (bits z)}
    {C : PPT.Local}

def write (S : Setup R bits) (W : Wire R) (z n : ℕ) (r : Packet (R z) D N) : Tail n (bits z) :=
  Padding.put n (bits z) (Record.Machine.write S W z r)

def read (W : Wire R) (A : Stages σ) (z D N n b : ℕ) (ω : Word) :
    Record.Decode (R z) n b := fun q p t u =>
  if score A z D N ω (W.pk z q,W.pk z p,Fields.left (tailWord n b t),List.ofFn u)
  then 1 else 0

theorem good (S : Setup R bits) (W : Wire R) (A : Stages σ) (z : ℕ) (ω : Word)
    (hd : 0 < N → 0 < D)
    (pair : Bits l → (R z).PK × (R z).SK) (coin : Bits c → (R z).Coins)
    (room : ∀ x (t : Bits (Record.length D N l c)),
      2*(Record.Machine.write S W z (row (Record.seed D N pair coin t) x)).length+1 ≤ n)
    (q p : (R z).PK) (hb : 0 < bits z) :
    Record.Good (S.K z) pair coin (write S W z n) (model S W A z D N ω hd)
      (read W A z D N n (bits z) ω) q p := by
  intro t y
  dsimp only [read,write]
  rw [Padding.read _ hb (room ((S.K z).sk p) t)]
  exact score_write S W A z ω hd q p _ y

theorem score_fields_time {Y : Type} {e : Y ↪ Word} {z d n : Y → ℕ}
    {ω : Y → Word} {v : Y → Word × Word × Word × Word} {s : σ ↪ Word} {A : Stages σ}
    (ht : Time s A) (hz : ComputableInPolyTime z e encUnary)
    (hd : ComputableInPolyTime d e encUnary) (hn : ComputableInPolyTime n e encUnary)
    (hω : ComputableInPolyTime ω e encBits)
    (hv : ComputableInPolyTime v e (encProd encBits (encProd encBits (encProd encBits encBits)))) :
    ComputableInPolyTime (fun a => score A (z a) (d a) (n a) (ω a) (v a)) e encBool :=
  score_time ht hz hd hn hω hv.fst' hv.snd'.fst' hv.snd'.snd'.fst' hv.snd'.snd'.snd'

theorem score_present (ok : ShareCorrect (setup S H) (wire S H W) C)
    (A : Stages σ) (z D N : ℕ) (ω : Word)
    (s : Private (R z) (copies z)) (f p q : Public (R z) (copies z))
    (y : Cipher (R z) (copies z) (bits z)) (u : Block (copies z) (bits z)) :
    (if score A z D N ω (Padding.present C z (copies z) (bits z) (message (setup S H) z s)
      ((wire S H W).pk z f) ((wire S H W).pk z p) ((wire S H W).pk z q)
      ((wire S H W).ct z y) (List.ofFn ((setup S H).enc z u))) then 1 else 0 : ℝ) =
      scalar (S.key z) s f y (read W A z D N (copies z) (bits z) ω (q none) (p none)) u := by
  rw [Padding.present_value ok]
  rfl

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Projection

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : ℕ → Suite} {bits copies m q r D N : ℕ → ℕ}
    {S : Setup P bits} {W : Wire P} {H : ∀ z, Payload (P z) (copies z) (bits z)}
    {σ : Type} {s : σ ↪ Word} {A : Projection.Stages σ} {C : PPT.Local}

def lifted (C : PPT.Local) (bits D N copies : ℕ → ℕ) (A : Projection.Stages σ) (x : Test) :
    Bool :=
  let z := x.1
  let ω := x.2.1
  let old := x.2.2.1
  let f := x.2.2.2.1
  let p := x.2.2.2.2.1
  let label := x.2.2.2.2.2.1
  let ct := x.2.2.2.2.2.2.1
  let key := x.2.2.2.2.2.2.2
  Projection.score A z (D z) (N z) ω
    (Padding.present C z (copies z) (bits z) (Fields.right old) f p label ct key)

theorem lifted_time (ht : LocalTime C) (hb : ComputableInPolyTime bits encUnary encUnary)
    (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hn : ComputableInPolyTime copies encUnary encUnary)
    (hA : Projection.Time s A) :
    Time (lifted C bits D N copies A) := by
  have a : ComputableInPolyTime (@id Test) code code := id'
  have z := a.fst'
  have ω := a.snd'.fst'
  have old := Fields.right_time a.snd'.snd'.fst'
  have pub := a.snd'.snd'.snd'
  have values := pub.snd'.snd'.snd'
  have v := Padding.present_time ht z (hn.comp z) (hb.comp z) old
    pub.fst' pub.snd'.fst' pub.snd'.snd'.fst' values.fst' values.snd'
  exact Projection.score_fields_time hA z (hD.comp z) (hN.comp z) ω v

theorem lifted_observe (ok : ShareCorrect (setup S H) (wire S H W) C)
    (A : Projection.Stages σ) (D N : ℕ → ℕ) (z : ℕ) (ω : Word) :
    observe (setup S H) (wire S H W) (lifted C bits D N copies A) z ω =
      Record.packRead (S.key z) (fun t => ((S.coins z).run t).value) (H z)
        (Projection.read W A z (D z) (N z) (copies z) (bits z) ω) := by
  funext a f p label ct u
  simp only [observe,lifted,Fields.pairCode,Fields.right_pair]
  exact Projection.score_present ok A z (D z) (N z) ω a.2 f p label ct u

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Projection

open IdealSecret PPT
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {σ : Type}

def gap (S : Setup P bits) (W : Wire P) (D N : ℕ → ℕ) (A : Stages σ)
    (z : ℕ) (ω : Word) (hd : 0 < N z → 0 < D z) : ℝ :=
  Record.manyMean (S.key z) (fun t => ((S.pairs z).run t).value)
    (fun t => ((S.coins z).run t).value) (model S W A z (D z) (N z) ω hd)

def mean (S : Setup P bits) (W : Wire P) (D N : ℕ → ℕ) (A : Stages σ) (r : ℕ → ℕ)
    (z : ℕ) (hd : 0 < N z → 0 < D z) : ℝ :=
  𝔼 u : Bits (r z), gap S W D N A z (List.ofFn u) hd

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Projection

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators NNReal

variable {P : ℕ → Suite} {bits m q r D N copies : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Projection.Stages σ}

def raw (S : Setup P bits) (W : Wire P) (Z : Test → Bool) (z : ℕ) (ω : Word) : ℝ :=
  Record.oneMean (S.key z) (fun t => ((S.pairs z).run t).value)
    (fun t => ((S.coins z).run t).value) (observe S W Z z ω)

def mean (S : Setup P bits) (W : Wire P) (Z : Test → Bool) (r : ℕ → ℕ) (z : ℕ) : ℝ :=
  𝔼 u : Bits (r z), raw S W Z z (List.ofFn u)

theorem raw_lift (S : Setup P bits) (W : Wire P) (C : PPT.Local)
    (ok : ShareCorrect (setup S (Record.Machine.bundle S W D N copies))
      (wire S (Record.Machine.bundle S W D N copies) W) C)
    (z : ℕ) (room : ∀ x (t : Record.Machine.Tape S z (D z) (N z)),
      2 * (Record.Machine.write S W z
        (row (Record.Machine.source S z (D z) (N z) t) x)).length + 1 ≤ copies z)
    (hd : 0 < N z → 0 < D z) (A : Projection.Stages σ) (ω : Word) :
    let H := Record.Machine.bundle S W D N copies
    raw (setup S H) (wire S H W) (lifted C bits D N copies A) z ω =
      Projection.gap S W D N A z ω hd := by
  dsimp only [raw]
  rw [lifted_observe ok A D N z ω]
  let pair := fun t => ((S.pairs z).run t).value
  let coin := fun t => ((S.coins z).run t).value
  let write : Packet (P z) (D z) (N z) → Tail (copies z) (bits z) :=
    Projection.write S W z (copies z)
  exact Record.packed_mean (S.K z) (S.key z) pair coin write
    (Projection.model S W A z (D z) (N z) ω hd)
    (Projection.read W A z (D z) (N z) (copies z) (bits z) ω) (S.pointwise z)
    (fun _ _ => Projection.good S W A z ω hd pair coin room _ _)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem realize (p : Inputs S W m q r) (hk : HKR S W) (se : SingleCPA S W)
    (err : Negligible S.honestError) (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary) (hd : ∀ z, 0 < N z → 0 < D z)
    (hA : Projection.Time s A) :
    ∃ (copies : ℕ → ℕ) (hn : ComputableInPolyTime copies encUnary encUnary),
      let H := Record.Machine.bundle S W D N copies
      let S' := setup S H
      let W' := wire S H W
      let pp := inputs p (Record.Machine.program p hD hN hn) hn
      ∃ (_ : Boxes pp) (Z : Test → Bool), Time Z ∧ HKR S' W' ∧ SingleCPA S' W' ∧
        Negligible S'.honestError ∧
        (∀ z ω, raw S' W' Z z ω = Projection.gap S W D N A z ω (hd z)) ∧
        (∀ g z, mean S' W' Z g z = Projection.mean S W D N A g z (hd z)) := by
  obtain ⟨n,hn,box,room,hk',se',err'⟩ := qualify p hk se err hD hN
  let H := Record.Machine.bundle S W D N n
  let pp := inputs p (Record.Machine.program p hD hN hn) hn
  let Z := lifted pp.program bits D N n A
  have ht : Time Z := lifted_time pp.good.time p.size.secret hD hN hn hA
  have e (z : ℕ) (ω : Word) : raw (setup S H) (wire S H W) Z z ω =
      Projection.gap S W D N A z ω (hd z) :=
    raw_lift S W pp.program pp.good.share z (room z) (hd z) A ω
  refine ⟨n,hn,box,Z,ht,hk',se',err',e,?_⟩
  intro g z
  exact Finset.expect_congr rfl fun i _ => e z (List.ofFn i)

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar

end
