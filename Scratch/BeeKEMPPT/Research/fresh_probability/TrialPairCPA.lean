import Scratch.BeeKEMPPT.Research.fresh_probability.TrialPair

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open scoped BigOperators Classical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 720000

section Draw
variable {I A : Type} [DecidableEq I]

def exchange (i : I) (p : (I → A) × A) : (I → A) × A :=
  (Function.update p.1 i p.2,p.1 i)

theorem involutive_exchange (i : I) : Function.Involutive (exchange (A := A) i) := by
  rintro ⟨f,x⟩
  simp [exchange]

theorem fresh_slot [Fintype I] [Fintype A] [Nonempty A] (i : I)
    (F : (I → A) → A → ℝ)
    (off : ∀ u v, (∀ j, j ≠ i → u j = v j) → ∀ a, F u a = F v a) :
    (𝔼 u, F u (u i)) = 𝔼 u, 𝔼 a, F u a := by
  let e : Equiv.Perm ((I → A) × A) := (involutive_exchange i).toPerm
  calc
    _ = 𝔼 p : (I → A) × A, F p.1 (p.1 i) := by
      rw [uniform_product]
      simp only [Fintype.expect_const]
    _ = 𝔼 p : (I → A) × A, F p.1 p.2 := by
      refine Fintype.expect_equiv e _ _ fun p => ?_
      exact off p.1 (Function.update p.1 i p.2)
        (fun j hj => (Function.update_of_ne hj _ _).symm) (p.1 i)
    _ = _ := uniform_product _
end Draw

section Class
variable {P : Suite} {D N c b : ℕ}
variable (coin : Bits c → P.Coins) (key : Bits b → P.DK)
    (o : Record.Pairs P N) (f : Record.Pairs P D) (m pad : P.SK)

def reconstruct (j : Fin D) (v : Fin N)
    (t : Record.Coins D N c) (u : Record.Coins D N b) (ct : P.CT) : Packet P D N :=
  plug (Record.make coin o f t) (fun l w => key (u (l,w))) m pad (j.val*N+v.val) ct

theorem off_address (j : Fin D) (v : Fin N)
    {t t' : Record.Coins D N c} {u u' : Record.Coins D N b}
    (ht : ∀ a, a ≠ (j,v) → t a = t' a)
    (hu : ∀ a, a ≠ (j,v) → u a = u' a) (ct : P.CT) :
    reconstruct coin key o f m pad j v t u ct = reconstruct coin key o f m pad j v t' u' ct := by
  unfold reconstruct plug update number Record.make
  congr 1
  funext l w
  dsimp only
  by_cases hn : l.val*N + (Record.first (Record.pubs o) w).val = j.val*N+v.val
  · simp [hn]
  have ne : (l,Record.first (Record.pubs o) w) ≠ (j,v) := by
    rintro h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact hn (by rw [h₁,h₂])
  have eo : (o w).1 = Record.pubs o w := rfl
  simp only [eo,Record.pick_old,ht _ ne,hu _ ne,birth]

def challengeText (j : Fin D) (real : Bool) : P.SK :=
  if real then if h : j.val+1 < D then (f ⟨j.val+1,h⟩).2 else m else pad

def atStep (j : Fin D) (v : Fin N) (real : Bool)
    (t : Record.Coins D N c) (u : Record.Coins D N b) : Packet P D N :=
  let s := Record.make coin o f t
  let k := fun l w => key (u (l,w))
  let n := j.val*N+v.val
  if real then update s k m pad n true else update s k m pad (n+1) false

theorem reconstruct_same (j : Fin D) (v : Fin N) (real : Bool)
    (t : Record.Coins D N c) (u : Record.Coins D N b) :
    atStep coin key o f m pad j v real t u =
      reconstruct coin key o f m pad j v t u
        (P.enc (key (u (j,v))) (challengeText f m pad j real) (coin (t (j,v)))) := by
  let s := Record.make coin o f t
  let k := fun l w => key (u (l,w))
  let n := j.val*N+v.val
  let ct := P.enc (k j v) (challengeText f m pad j real) (s.coin j (s.old v).1)
  refine Eq.trans (b := plug s k m pad n ct) ?_ ?_
  · cases real
    · exact (plug_pad s k m pad j v).symm
    · exact (plug_uniform s k m pad j v).symm
  · by_cases he : Record.first (Record.pubs o) v = v
    · have hcoin : s.coin j (s.old v).1 = coin (t (j,v)) := by
        change coin (Record.pick (Record.pubs o) t j (Record.pubs o v)) = _
        rw [Record.pick_old,he]
      unfold ct
      rw [hcoin]
      rfl
    · exact (plug_nonrep s k m pad j v _ he).trans (plug_nonrep s k m pad j v _ he).symm

theorem fresh_challenge (j : Fin D) (v : Fin N) (real : Bool) (score : Packet P D N → ℝ) :
    (𝔼 t, 𝔼 u, score (atStep coin key o f m pad j v real t u)) =
      𝔼 t, 𝔼 u, 𝔼 k, 𝔼 r, score (reconstruct coin key o f m pad j v t u
        (P.enc (key k) (challengeText f m pad j real) (coin r))) := by
  let F (t : Record.Coins D N c) (u : Record.Coins D N b) (k : Bits b) (r : Bits c) :=
    score (reconstruct coin key o f m pad j v t u
      (P.enc (key k) (challengeText f m pad j real) (coin r)))
  calc
    _ = 𝔼 t, 𝔼 u, F t u (u (j,v)) (t (j,v)) :=
      expect_congr rfl fun t _ => expect_congr rfl fun u _ =>
        congrArg score (reconstruct_same coin key o f m pad j v real t u)
    _ = 𝔼 t, 𝔼 u, 𝔼 k, F t u k (t (j,v)) := by
      refine expect_congr rfl fun t _ => ?_
      exact fresh_slot (j,v) (fun u k => F t u k (t (j,v))) fun _ _ hu _ =>
        congrArg score (off_address coin key o f m pad j v (fun _ _ => rfl) hu _)
    _ = 𝔼 t, 𝔼 r, 𝔼 u, 𝔼 k, F t u k r := by
      refine fresh_slot (j,v) (fun t r => 𝔼 u, 𝔼 k, F t u k r) ?_
      intro t t' ht r
      exact expect_congr rfl fun _ _ => expect_congr rfl fun _ _ =>
        congrArg score (off_address coin key o f m pad j v ht (fun _ _ => rfl) _)
    _ = _ := by
      refine expect_congr rfl fun t _ => ?_
      rw [expect_comm]
      exact expect_congr rfl fun _ _ => expect_comm _ _ _

end Class

namespace Run
variable {P : ℕ → Suite} {bits : ℕ → ℕ} {σ : Type} (g : Run P bits σ)

abbrev coinsAt (r : Bits (g.S.coins g.z).length) := ((g.S.coins g.z).run r).value
abbrev pairAt (s : g.PairSeed) := ((g.S.pairs g.z).run s).value
abbrev randomKey (k : Bits (bits g.z)) := (g.S.key g.z).symm k

abbrev unpack := Record.unpack (g.D g.z) (g.N g.z) (g.S.pairs g.z).length
  (g.S.coins g.z).length

abbrev curry := Equiv.curry (Fin (g.D g.z)) (Fin (g.N g.z)) (Bits (bits g.z))

theorem unpack_mean (F : g.Sample → g.Fresh → ℝ) :
    (𝔼 t, 𝔼 u, F t u) =
      𝔼 a, 𝔼 b, 𝔼 c, 𝔼 u, F (g.unpack.symm (a,b,c)) (g.curry u) := by
  let H := fun s => 𝔼 u, F (g.unpack.symm s) (g.curry u)
  refine (Fintype.expect_equiv g.unpack _ H ?_).trans ?_
  · intro t
    unfold H
    rw [Equiv.symm_apply_apply]
    exact (Fintype.expect_equiv g.curry _ _ fun _ => rfl).symm
  · exact (uniform_product H).trans (expect_congr rfl fun a _ =>
      uniform_product (fun w => H (a,w)))

def payload (p : g.Fixed) (x : g.PairSeed) (n : ℕ) (real : Bool)
    (t : g.Sample) (u : g.Fresh) : ℝ :=
  g.packetScore p (update (g.source t) (g.keys u) (g.secret x) (g.S.fill g.z)
    (if real then n else n+1) real)

def externalScore (p : g.Fixed) (x : g.PairSeed) (j : Fin (g.D g.z)) (v : Fin (g.N g.z))
    (real : Bool) (t : g.Sample) (u : g.Fresh)
    (k : Bits (bits g.z)) (r : Bits (g.S.coins g.z).length) : ℝ :=
  let text := if real then birth (g.source t) (g.secret x) j else g.S.fill g.z
  let ct := (P g.z).enc (g.randomKey k) text (g.coinsAt r)
  g.packetScore p (plug (g.source t) (g.keys u) (g.secret x) (g.S.fill g.z)
    (j.val*g.N g.z + v.val) ct)

theorem external_mean (p : g.Fixed) (x : g.PairSeed)
    (j : Fin (g.D g.z)) (v : Fin (g.N g.z)) (real : Bool) :
    (𝔼 t, 𝔼 u, g.payload p x (j.val*g.N g.z + v.val) real t u) =
      𝔼 t, 𝔼 u, 𝔼 k, 𝔼 r, g.externalScore p x j v real t u k r := by
  rw [g.unpack_mean,g.unpack_mean]
  refine expect_congr rfl fun a _ => expect_congr rfl fun b _ => ?_
  simp only [payload,externalScore,source,Record.Machine.source,Record.seed,unpack,
    Equiv.apply_symm_apply]
  cases real
  · exact fresh_challenge g.coinsAt g.randomKey (g.pairAt ∘ a) (g.pairAt ∘ b)
      (g.secret x) (g.S.fill g.z) j v false (g.packetScore p)
  · exact fresh_challenge g.coinsAt g.randomKey (g.pairAt ∘ a) (g.pairAt ∘ b)
      (g.secret x) (g.S.fill g.z) j v true (g.packetScore p)

def externalGap (p : g.Fixed) (x : g.PairSeed)
    (j : Fin (g.D g.z)) (v : Fin (g.N g.z)) : ℝ :=
  𝔼 t, 𝔼 u, 𝔼 k, 𝔼 r, (g.externalScore p x j v true t u k r -
    g.externalScore p x j v false t u k r)

theorem externalGap_eq (p : g.Fixed) (x : g.PairSeed)
    (j : Fin (g.D g.z)) (v : Fin (g.N g.z)) :
    g.externalGap p x j v =
      (𝔼 t, 𝔼 u, g.payload p x (j.val*g.N g.z + v.val) true t u) -
       𝔼 t, 𝔼 u, g.payload p x (j.val*g.N g.z + v.val) false t u := by
  rw [g.external_mean,g.external_mean]
  simp only [externalGap,expect_sub_distrib]

theorem cipher_test (j : Fin (g.D g.z)) (v : Fin (g.N g.z)) :
    g.test g.cipherChange (j.val*g.N g.z + v.val) =
      𝔼 p, 𝔼 a, g.signed p a * (g.externalGap p p.1 j v - g.externalGap p p.2.2.1 j v) := by
  refine expect_congr rfl fun p _ => expect_congr rfl fun a _ => ?_
  simp only [externalGap_eq,← mul_expect,cipherChange,relative,payload,Bool.false_eq_true,
    ↓reduceIte,expect_sub_distrib]
  ring

end Run

#print axioms fresh_slot
#print axioms off_address
#print axioms fresh_challenge
#print axioms Run.external_mean
#print axioms Run.cipher_test

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired
