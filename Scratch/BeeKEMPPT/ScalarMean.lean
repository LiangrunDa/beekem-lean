import Scratch.BeeKEMPPT.ScalarSeed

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
