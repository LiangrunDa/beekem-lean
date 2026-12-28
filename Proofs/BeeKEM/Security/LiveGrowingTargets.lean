module

public import Proofs.BeeKEM.Security.LiveGrowingPlain
public import Proofs.BeeKEM.Security.LiveAllowedFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing

open IdealSecret Live.Wave

variable {U T : Type} {P : Suite} {n k r q : Nat} [DecidableEq U]
    {a b : U} {xs : List U} (I : Public.Inputs U P) (k : Nat)
    (out : Public.Root U P → Bits n) (pol : ReadTree.Policy (Bits n))

theorem eval_any (rs : List (Request U)) (guess : Round.Judge U P n) (s : Public.State U P)
    (j : Nat) (save : Transcript U → T) (h : List (Response U P n)) :
    ∃ z, ((I.script k s j save (perform (fun a ↦ .stop (guess a)) rs h)).fill out).eval pol =
      save ⟨Public.graph (feed I k s rs), record I k s rs, z, false⟩ := by
  induction rs generalizing s j save h with
  | nil => exact ⟨_, rfl⟩
  | cons r rs ih =>
    rw [perform, Public.Inputs.script]
    obtain ⟨y, eq⟩ := Public.reading_range out pol r j (I.plain k s r)
      (fun y ↦ I.script k (I.plain k s r).state (j+r.cost)
        (fun tr ↦ save (tr.record r (I.plain k s r)))
        (perform (fun a ↦ .stop (guess a)) rs (h ++ [y])))
    obtain ⟨z, step⟩ := ih (I.plain k s r).state (j+r.cost)
      (fun tr ↦ save (tr.record r (I.plain k s r))) (h ++ [y])
    refine ⟨z, eq.trans (step.trans ?_)⟩
    have auto : (I.plain k s r).autoWin = false := by cases r <;> rfl
    simp only [Transcript.record, auto, Bool.false_or]
    rfl

theorem log_any {rs : List (Request U)} {d : Public.State U P} {qs : List (Query U)}
    (run : Run I k (none, ∅) rs d qs) (guess : Round.Judge U P n) :
    (((I.tree (play rs guess) k).fill out).eval pol).log = qs := by
  obtain ⟨_, eq⟩ := eval_any I k out pol rs guess (none, ∅) 0 id [.inl (.ready I.initial)]
  exact (congrArg Transcript.log eq).trans run.log

def candidates (m q : Nat) (enough : m+5 ≤ q+1) : AllowedTargets.Table q 2 (m+5) where
  index := ⟨fun i ↦ ⟨m+3+i.val, by omega⟩, by
    intro i j eq
    have h : m+3+i.val = m+3+j.val := congrArg Fin.val eq
    exact Fin.ext (Nat.add_left_cancel h)⟩
  fits := enough
  early i := by
    change m + 3 + i.val < m+5
    omega

theorem covered (r : Nat) (guess : Round.Judge U P n) (good : (a :: b :: xs).Nodup)
    (enough : xs.length+5 ≤ q+1) :
    (candidates xs.length q enough).Covers (player a b xs r guess) k := by
  intro J read policy u c i hit
  obtain ⟨_, _, _, trace⟩ := run J k r good
  rw [player, log_any J k read policy trace] at hit
  rcases entries good hit with first | second
  · refine ⟨0, Fin.ext ?_⟩
    change xs.length+3+0 = i.val
    omega
  · refine ⟨1, Fin.ext ?_⟩
    change xs.length+3+1 = i.val
    omega

namespace All

def table (m r : Nat) : AllowedTargets.Table (cost m r) 2 (m+5) :=
  candidates m (cost m r) (by unfold cost; omega)

theorem covers_all (m r : Nat) (guess : Round.Judge (People m) P n) :
    (table m r).Covers (strategy m r guess) k := by
  have each (l : Nat) (eq : (guests m).length = l) (ok : l+5 ≤ cost m r+1) :
      (candidates l (cost m r) ok).Covers (strategy m r guess) k := by
    subst l
    exact covered k r guess (distinct m) ok
  exact each m (size m) (by unfold cost; omega)

open MeasureTheory SingleChallenge Batch.Path

variable {m : Nat}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK] [MeasurableSpace P.DK]
    [MeasurableSpace P.Coins] [Countable P.PK] [Countable P.SK] [Countable P.DK]
    [Countable P.Coins] [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {K : Keys P} {S : Sources P Unit} (e : P.SK ↪ Bits n) (fill : P.SK) (pad : Bits n)
    (v : Two.Consistent S K)
    (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)

include v independent

theorem plain_two (r : Nat) (guess : Round.Judge (People m) P n) :
    let q := cost m r
    let h := layers m r
    let A := strategy m r guess
    let D := (table m r).cells (Wide.Plain.programs (layers_pos m r) e fill k A pad)
    let R := Wide.Plain.supply S n (m+1) q h
    (Wide.generate (m+1) q h (layers_pos m r) K e).controller.source.game.ki
        (law (Wide.draws S (m+1) q h) (uniform n)) A k ≤
      4 * ((m+5 : Nat) : ℝ) * h *
        (|diff (Raw.testH D R)| + |diff (Raw.testE D R)| + |diff (Raw.testOut D R)|) := by
  have ok := (table m r).plain_bound fill pad v (Nat.lt_succ_self _) independent
    (bound m r guess) (plain_scope r guess k (layers_pos m r) K e S)
    ((table m r).scores _ _ _ _ (fun _ ↦ covers_all k m r guess))
  rw [show 4 = 2 * ((2 : Nat) : ℝ) by norm_num]
  exact ok

theorem export_two (r : Nat) (guess : (Wide.Slot (cost m r) → P.PK) → Round.Judge (People m) P n)
    {decode : Bits n → P.SK} {enc : P.DK → Bits n} (parse : Function.LeftInverse decode e)
    (uniformKey : MeasurePreserving enc S.keys (uniform n)) :
    let q := cost m r
    let h := layers m r
    let A := fun tag ↦ strategy m r (guess tag)
    let D := (table m r).cells (Wide.Later.programs (layers_pos m r) fill k A enc pad)
    let R := Wide.Varying.supply S n (m+1) q h
    Wide.Derived.ki (layers_pos m r) K e enc decode S A k ≤
      4 * ((m+5 : Nat) : ℝ) * h * (|diff (Flex.testH D R)| + |diff (Flex.testE D R)|) := by
  let A := fun tag ↦ strategy m r (guess tag)
  have scope : Wide.Later.Scope (layers_pos m r) K e enc decode S A k :=
    ae_of_all _ fun x ↦ ready _ _ _ _ _ _ _ _ x
  have ok := (table m r).export_bound fill pad v (Nat.lt_succ_self _) independent
    (fun t ↦ bound m r (guess t)) parse uniformKey scope
    ((table m r).scores _ _ _ _ (fun _ ↦ covers_all k m r _))
  rw [show 4 = 2 * ((2 : Nat) : ℝ) by norm_num]
  exact ok

end All

end Proofs.BeeKEM.Security.Live.Growing
