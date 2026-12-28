module

public import Proofs.BeeKEM.PPT.Frontier.TallyEndpoints
public import Proofs.BeeKEM.Security.LivePublicReplay
public import Proofs.BeeKEM.Security.WidePosition
public import Proofs.BeeKEM.PPT.Scalar.Calibration

@[expose] public section

set_option synthInstance.maxSize 1024

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide MeasureTheory SingleChallenge Batch.Path

section
variable {P : Suite} {n m q : ℕ}
    (I : Live.Public.Inputs (User m) P) (A : Wide.Player P n m)
    (k : ℕ) (i : Wide.Slot q) (t : Position.Prefix (Bits n) (q+1)) (pad : Bits n)
    (out other : Live.Public.Root (User m) P → Bits n)

def candidate : Bits n :=
  (((I.tree A k).fill out).value i.val (Position.extend t pad)).getD pad

def read (z : Bits n) : Bool :=
  Wide.judge k (I.select k i.val (Position.extend t pad) pad z (fun p _ ↦ other p) A)

theorem observed (queries : Game.QueryBound A (q+1))
    (away : ∀ p, Repeated.slot q p.op ≠ i → other p = out p)
    (u : Bits n) (b : Bool) :
    read I A k i t pad other (if b then candidate I A k i t pad out else u) = true ↔
    Position.observe (Game.Accept k true) b u
      (((I.tree A k).fill out).probe i.val (Position.extend t u)) := by
  have eq : (I.tree A k).fill (Public.omitRoot i.val pad other) =
      (I.tree A k).fill (Public.omitRoot i.val pad out) := by
    refine Wide.fill_eq (I.tree_all k queries) fun p hp ↦ ?_
    unfold Public.omitRoot
    split
    · rfl
    · rename_i ne
      exact away p (fun same ↦ ne ((Repeated.slot_val hp).symm.trans (congrArg Fin.val same)))
  let d := (I.tree A k).fill out
  have same : d.probe i.val (Position.extend t u) = d.probe i.val (Position.extend t pad) :=
    ReadTree.probe_prefix _ fun j hj ↦ by simp [Position.extend, hj.trans i.isLt]
  rw [read, Wide.judge_iff, I.select_eq k i.val _ pad _ other, eq, Public.Program.fill_mask,
    (I.tree_once A k out).mask_continuation, same]
  unfold candidate
  cases hit : d.probe i.val (Position.extend t pad) with
  | none =>
    dsimp only [d] at hit
    simp [ReadTree.continuation, Position.observe, hit]
  | some p =>
    dsimp only [d] at hit
    simp [ReadTree.continuation, Position.observe, hit, ReadTree.value]

theorem locate_other {T : Type} {B : Public.Program (User m) P n T}
    (valid : B.All (fun p ↦ Repeated.slot q p.op = i ↔ p.op - 1 = i.val))
    (away : ∀ p, Repeated.slot q p.op ≠ i → other p = out p) :
    B.locate i.val (fun p _ ↦ out p) (Position.extend t pad) =
    B.locate i.val (fun p _ ↦ other p) (Position.extend t pad) := by
  induction B with
  | stop => rfl
  | reveal p _ ih | ask p _ _ ih =>
    simp only [Public.Program.locate]
    by_cases eq : p.op - 1 = i.val
    · simp [eq]
    · rw [dite_eq_right eq, dite_eq_right eq, away _ (fun h ↦ eq (valid.1.mp h))]
      exact ih _ (valid.2 _)

theorem candidate_eq (target : Public.Root (User m) P → Bits n)
    (queries : Game.QueryBound A (q+1))
    (away : ∀ p, Repeated.slot q p.op ≠ i → other p = out p)
    (atSlot : ∀ p, Repeated.slot q p.op = i → target p = out p) :
    candidate I A k i t pad out =
      (((I.tree A k).locate i.val (fun p _ ↦ other p) (Position.extend t pad)).map target).getD pad := by
  have good := I.tree_slot k queries i
  rw [candidate, Public.Program.locate_value, locate_other i t pad out other good away]
  cases hit : (I.tree A k).locate i.val (fun p _ ↦ other p) (Position.extend t pad) with
  | none => rfl
  | some p =>
    obtain ⟨eq, spec⟩ := Public.Program.locate_spec _ good hit
    simp only [Option.map_some, Option.getD_some, atSlot p (spec.mpr eq)]

end

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n q : ℕ}
    (D : Data U Ω P n) (f : Transform Ω n)
    (A : Ω → Game.Player U (Controller.Reply n (Reply U P))) (k : ℕ)
    [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem sliced (queries : ∀ x, Game.QueryBound (A x) (q+1)) :
    diff (fun b ↦ (law μ (uniform n)).real (D.derivedEvent f A k b)) =
    ∑ i : Wide.Slot q, diff (fun b ↦ (Position.finiteLaw μ (uniform n) (q+1)).real
      (Position.single (D.derivedView f A k) (Game.Accept k true) (q+1) i.val b)) := by
  have once : ∀ x, (D.derivedView f A k x).Once (fun _ ↦ True) :=
    fun x ↦ (D.publicInputs x).tree_once (A x) k _
  simp only [diff, D.derived_first, measureReal_def, D.derived_last f A k μ queries]
  refine (Position.sum (Game.Accept k true) once (law μ (uniform n)) (q+1)).trans ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact congrArg₂ (· - ·) (Position.single_eq _ _ _ _ i.isLt.le true)
    (Position.single_eq _ _ _ _ i.isLt.le false)

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide MeasureTheory SingleChallenge Batch.Path
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {m q h : ℕ}
    (S : Setup P bits) (z : ℕ) (hh : 0 < h)
    (A : Wide.Derived.Tagged (P z) (bits z) m q) (k : ℕ) (i : Wide.Slot q)

abbrev world (u : Toss S z m q h) := sample S z m q h u
abbrev board (m q : ℕ) := generate m q h hh (S.K z) (S.e z)
abbrev inputs (u : Toss S z m q h) := (board S z hh m q).publicInputs (world S z u)
abbrev actor (u : Toss S z m q h) := A (Wide.Derived.tags (world S z u))

def output (u : Toss S z m q h) (p : Live.Public.Root (User m) (P z)) : Bits (bits z) :=
  Wide.Derived.transform (S.enc z) (S.decode z) (world S z u) p.op
    ((board S z hh m q).rootOutput (world S z u) p)

def localRead (I : Live.Public.Inputs (User m) (P z)) (tag : Wide.Slot q → (P z).SK)
    (p : Live.Public.Root (User m) (P z)) : Bits (bits z) :=
  let j := Repeated.slot q p.op
  if j = i then S.pad z
  else S.enc z ((P z).share (I.patch p.author p.op p.tree).top (tag j))

def other (u : Toss S z m q h) :=
  localRead S z i (inputs S z hh u) (fun j ↦ (pair S z (u.2 j).1.1).2)

theorem other_eq (u : Toss S z m q h) (p : Live.Public.Root (User m) (P z))
    (away : Repeated.slot q p.op ≠ i) :
    other S z hh i u p = output S z hh u p := by
  have corr : (S.K z).sk (Wide.Derived.tags (world S z u) (Repeated.slot q p.op)) =
      (pair S z (u.2 (Repeated.slot q p.op)).1.1).2 := S.pointwise z _
  simp only [other, localRead, away, ↓reduceIte, output, Data.rootOutput, board, generate,
    Wide.Derived.transform, S.parse z _, inputs, Data.publicInputs, Tree.plan_top]
  rw [← corr]
  exact congrArg (S.enc z) ((S.K z).symmetry _ _)

def fresh (u : Toss S z m q h) (d : ℕ) : (P z).PK × (P z).SK :=
  if hd : d < h then pair S z (u.1 (Wide.focus i ⟨d, hd⟩))
  else pair S z (u.2 i).1.2

theorem fresh_key (u : Toss S z m q h) (d : ℕ) :
    (fresh S z i u d).1 = (Wide.tape hh (world S z u) i).key d := by
  by_cases hd : d < h <;> simp only [fresh, Wide.tape, hd, ↓reduceDIte] <;> rfl

theorem fresh_pair (u : Toss S z m q h) (d : ℕ) :
    (S.K z).sk (fresh S z i u d).1 = (fresh S z i u d).2 := by
  unfold fresh
  split <;> exact S.pointwise z _

def real (u : Toss S z m q h) (p : Live.Public.Root (User m) (P z)) : Bits (bits z) :=
  S.enc z ((P z).share (Wide.Derived.tags (world S z u) i) (fresh S z i u p.tree.depth).2)

theorem real_eq (u : Toss S z m q h) (p : Live.Public.Root (User m) (P z))
    (atSlot : Repeated.slot q p.op = i) :
    real S z i u p = output S z hh u p := by
  rw [real, ← fresh_pair, fresh_key S z hh]
  simp only [output, board, Data.rootOutput, generate, Wide.Derived.transform, S.parse z _, atSlot]

def hit (w : Trial S z m q h) : Option (Live.Public.Root (User m) (P z)) :=
  ((inputs S z hh w.1).tree (actor S z A w.1) k).locate i.val
    (fun p _ ↦ other S z hh i w.1 p) (Position.extend w.2 (S.pad z))

def challenge (w : Trial S z m q h) : Bits (bits z) :=
  ((hit S z hh A k i w).map (real S z i w.1)).getD (S.pad z)

def result (w : Trial S z m q h) (y : Bits (bits z)) : Bool :=
  read (inputs S z hh w.1) (actor S z A w.1) k i w.2 (S.pad z) (other S z hh i w.1) y

def score (w : Trial S z m q h) (y : Bits (bits z)) : ℝ :=
  if result S z hh A k i w y then 1 else 0

def gain (w : Trial S z m q h) : ℝ :=
  contrast (challenge S z hh A k i w) (score S z hh A k i w)

abbrev event (b : Bool) :=
  Position.single ((board S z hh m q).derivedView
    (Wide.Derived.transform (S.enc z) (S.decode z)) (fun x ↦ A (Wide.Derived.tags x)) k)
    (Game.Accept k true) (q+1) i.val b

theorem candidate_hit (queries : ∀ a, Game.QueryBound (A a) (q+1))
    (w : Trial S z m q h) :
    candidate (inputs S z hh w.1) (actor S z A w.1) k i w.2 (S.pad z)
      (output S z hh w.1) = challenge S z hh A k i w := by
  exact candidate_eq _ _ _ _ _ _ _ _ _ (queries _) (other_eq S z hh i w.1) (real_eq S z hh i w.1)

theorem result_iff (queries : ∀ a, Game.QueryBound (A a) (q+1))
    (w : Trial S z m q h) (u : Bits (bits z)) (b : Bool) :
    result S z hh A k i w (if b then challenge S z hh A k i w else u) = true ↔
    ((world S z w.1, w.2),u) ∈ event S z hh A k i b := by
  rw [← candidate_hit S z hh A k i queries]
  exact observed _ _ _ _ _ _ _ _ (queries _) (other_eq S z hh i w.1) u b

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide Live.Wide.Select MeasureTheory SingleChallenge Batch.Path Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Lottery.AddressSampler (finite)
open scoped BigOperators

theorem transfer {X Y Ω : Type} [Fintype X] [Fintype Y] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    {μ : Measure Ω} {f : X × Y → Ω} (law : MeasurePreserving f (finite _) μ)
    (E : Set Ω) (g : X → Y → Bool) (eq : ∀ a b, g a b = true ↔ f (a,b) ∈ E) :
    μ.real E = 𝔼 a, 𝔼 b, if g a b then (1 : ℝ) else 0 := by
  classical
  rw [← law.measureReal_preimage (Set.to_countable _).measurableSet.nullMeasurableSet,
    mass, uniform_product]
  refine expect_congr rfl fun a _ ↦ expect_congr rfl fun b _ ↦ ?_
  simp [Set.indicator, eq a b]

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 560000

variable {P : ℕ → Suite} {bits : ℕ → ℕ}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    (S : Setup P bits)

section
variable {m q h : ℕ} (z : ℕ) (hh : 0 < h)
    (A : Wide.Derived.Tagged (P z) (bits z) m q) (k : ℕ) (i : Wide.Slot q)

theorem arm (queries : ∀ a, Game.QueryBound (A a) (q+1)) (b : Bool) :
    (sideLaw (S.S z) (bits z) m q h).real (event S z hh A k i b) =
    𝔼 w, 𝔼 u, score S z hh A k i w (if b then challenge S z hh A k i w else u) := by
  let : Countable (P z).SK := (S.e z).injective.countable
  let : Countable (P z).DK := (S.key z).injective.countable
  let g := fun w u ↦ result S z hh A k i w (if b then challenge S z hh A k i w else u)
  exact transfer (side_law S z m q h) (event S z hh A k i b) g
    (fun w u ↦ result_iff S z hh A k i queries w u b)

theorem amount (queries : ∀ a, Game.QueryBound (A a) (q+1)) :
    diff (Wide.Derived.rate hh (S.K z) (S.e z) (S.enc z) (S.decode z) (S.S z) A k) =
    ∑ j : Wide.Slot q, 𝔼 w, gain S z hh A k j w := by
  let : Countable (P z).SK := (S.e z).injective.countable
  let : Countable (P z).DK := (S.key z).injective.countable
  have main := sliced (board S z hh m q) (Wide.Derived.transform (S.enc z) (S.decode z))
    (fun x ↦ A (Wide.Derived.tags x)) k (draws (S.S z) m q h) (fun _ ↦ queries _)
  refine main.trans (sum_congr rfl fun j _ ↦ ?_)
  change diff (fun b ↦ (sideLaw (S.S z) (bits z) m q h).real (event S z hh A k j b)) = _
  rw [diff, arm S z hh A k j queries, arm S z hh A k j queries, ← expect_sub_distrib]
  simp only [ite_true, Bool.false_eq_true, ite_false, Fintype.expect_const, gain, contrast]

end

variable {m q h r : ℕ → ℕ} {σ : ℕ → Type}
    (hh : ∀ z, 0 < h z) (T : Phase.Private.Tagged P bits m q σ r) (z k : ℕ)

def localActor (T : Phase.Private.Tagged P bits m q σ r) (z : ℕ) (a : Bits (r z)) :=
  Select.Meter.Actor.select (Phase.Private.read T z a).value

theorem total :
    Phase.Private.totalFlex hh S T z k =
    𝔼 a : Bits (r z), ∑ j : Wide.Slot (q z),
      𝔼 w, gain S z (hh z) (localActor T z a) k j w := by
  rw [Phase.Private.totalFlex, Phase.Randomize.avg, Lottery.Retry.mean]
  let v := fun i : Fin (Phase.Private.count r z) ↦
    Residual.flexTotal hh S.K S.e S.S (Phase.Private.flexPlayer T i.val) S.enc S.decode z k
  have mid : (∑ i, v i) / Phase.Private.count r z = 𝔼 i, v i := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  refine mid.trans ?_
  symm
  refine Fintype.expect_equiv (Lottery.AddressSampler.rank (r z)) _ _ fun a ↦ ?_
  unfold localActor
  rw [Phase.Private.read_value]
  exact (amount S z (hh z) _ k
    (Select.Meter.Actor.tagged_limit (Phase.Private.fix T _) z)).symm

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide Finset
open scoped BigOperators

theorem redraw {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    (g : X → Y) (p : X → Y → X) (read : ∀ x y, g (p x y) = y)
    (stay : ∀ x, p x (g x) = x) (overwrite : ∀ x y z, p (p x y) z = p x z)
    (f : X → ℝ) : (𝔼 x, f x) = 𝔼 x, 𝔼 y, f (p x y) := by
  let flip : X × Y → X × Y := fun x ↦ (p x.1 x.2, g x.1)
  have inv : Function.Involutive flip := by
    rintro ⟨x, y⟩
    simp only [flip, read, overwrite, stay]
  let e : Equiv.Perm (X × Y) := ⟨flip, flip, inv, inv⟩
  have h := Fintype.expect_equiv e (fun x ↦ f (p x.1 x.2)) (fun x ↦ f x.1) (fun _ ↦ rfl)
  rw [uniform_product, uniform_product (fun x : X × Y ↦ f x.1)] at h
  simpa only [Fintype.expect_const] using h.symm

set_option synthInstance.maxSize 1024
variable {m q h b l c : ℕ} (i : Wide.Slot q)

abbrev Earlier (m q h l : ℕ) := Bits l × Tail (Wide.count m q h) l
abbrev Later (m q h l c : ℕ) := Bits l × Tail h l × Coins h (Wide.count m q h) c

def getEarly (w : Trials m q h b l c) : Earlier m q h l :=
  ((w.1.2 i).1.1, w.1.1 ∘ (Wide.code m q h).symm)

def early (w : Trials m q h b l c) (a : Earlier m q h l) : Trials m q h b l c :=
  ((a.2 ∘ Wide.code m q h, fun j ↦
    let r := w.1.2 j
    (((if j = i then a.1 else r.1.1),r.1.2),r.2)), w.2)

theorem early_law (f : Trials m q h b l c → ℝ) :
    (𝔼 w, f w) = 𝔼 w, 𝔼 a, f (early i w a) := by
  refine redraw (getEarly i) (early i) ?_ ?_ ?_ f
  · intro w a
    simp [getEarly, early, Function.comp_def]
  · intro w
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · funext j
      simp [early, getEarly]
    · funext j
      by_cases e : j = i <;> simp [early, getEarly, e]
  · intro w a a'
    refine Prod.ext (Prod.ext rfl ?_) rfl
    funext j
    by_cases e : j = i <;> simp [early, e]

def getLate (w : Trials m q h b l c) : Later m q h l c :=
  ((w.1.2 i).1.2, fun j ↦ w.1.1 (Wide.focus i j), fun u ↦ ((w.1.2 i).2 u.1).2 u.2)

def atFocus (s : Address m q h → Bits l) (a : Tail h l) : Address m q h → Bits l
  | .inr (.inr (j,d)) => if j = i then a d else s (Wide.focus j d)
  | k => s k

def late (w : Trials m q h b l c) (u : Later m q h l c) : Trials m q h b l c :=
  ((atFocus i w.1.1 u.2.1, fun j ↦
    let r := w.1.2 j
    if j = i then ((r.1.1,u.1), fun d ↦ ((r.2 d).1, fun k ↦ u.2.2 (d,k)))
    else r), w.2)

theorem late_law (f : Trials m q h b l c → ℝ) :
    (𝔼 w, f w) = 𝔼 w, 𝔼 a, f (late i w a) := by
  refine redraw (getLate i) (late i) ?_ ?_ ?_ f
  · intro w a
    simp [getLate, late, Wide.focus, atFocus]
  · intro w
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · funext j
      rcases j with a | ⟨a,d⟩ | ⟨a,d⟩
      · rfl
      · rfl
      · by_cases e : a = i <;> simp [late, atFocus, getLate, e, Wide.focus]
    · funext j
      by_cases e : j = i <;> simp [late, getLate, e]
  · intro w a a'
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · funext j
      rcases j with x | ⟨x,d⟩ | ⟨x,d⟩
      · rfl
      · rfl
      · by_cases e : x = i <;> simp [late, atFocus, e, Wide.focus]
    · funext j
      by_cases e : j = i <;> simp [late, e]

theorem two_stage (f : Trials m q h b l c → ℝ) :
    (𝔼 w, f w) = 𝔼 w, 𝔼 a, 𝔼 u, f (late i (early i w a) u) := by
  exact (late_law i f).trans (early_law i _)

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide Finset
open scoped BigOperators

variable {n m q h b l c : ℕ}

def turn (n s : ℕ) : Equiv.Perm (Fin n) :=
  if hn : 0 < n then
    letI : NeZero n := ⟨hn.ne'⟩
    Equiv.addRight (Fin.ofNat n s)
  else Equiv.refl _

theorem turn_val (j : Fin n) {s : ℕ} (ok : j.val + s < n) :
    (turn n s j).val = j.val + s := by
  have hn : 0 < n := by omega
  let : NeZero n := ⟨hn.ne'⟩
  rw [turn, dite_eq_left hn]
  change (j.val + s % n) % n = _
  rw [Nat.mod_eq_of_lt (by omega : s < n), Nat.mod_eq_of_lt ok]

def spine (h l s : ℕ) : Equiv.Perm (Bits l × Tail h l) :=
  let e := Fin.snocEquiv (n := h) (fun _ ↦ Bits l)
  (e.trans (Equiv.arrowCongr (turn (h+1) s).symm (Equiv.refl _))).trans e.symm

def align (m q h l c d : ℕ) : Equiv.Perm (Later m q h l c) :=
  let e := Equiv.prodAssoc (Bits l) (Tail h l) (Coins h (Wide.count m q h) c)
  let a := turn h (h-d)
  let coin := Equiv.arrowCongr (a.prodCongr (Equiv.refl (Index m q h))).symm
    (Equiv.refl (Bits c))
  (e.symm.trans ((spine h l (h-d)).prodCongr coin)).trans e

def atDepth (u : Later m q h l c) (j : ℕ) : Bits l :=
  if hj : j < h then u.2.1 ⟨j,hj⟩ else u.1

theorem spine_read (u : Later m q h l c) (d : ℕ) (j : Fin (h+1)) :
    atDepth (align m q h l c d u) j.val =
      Fin.snoc (α := fun _ : Fin (h+1) ↦ Bits l) u.2.1 u.1 (turn (h+1) (h-d) j) := by
  let f := Fin.snoc (α := fun _ : Fin (h+1) ↦ Bits l) u.2.1 u.1
  by_cases hj : j.val < h
  · rw [atDepth, dite_eq_left hj]
    change f (turn (h+1) (h-d) (Fin.castSucc ⟨j.val,hj⟩)) = f (turn (h+1) (h-d) j)
    rfl
  · rw [atDepth, dite_eq_right hj]
    change f (turn (h+1) (h-d) (Fin.last h)) = f (turn (h+1) (h-d) j)
    rw [show j = Fin.last h by ext; simp only [Fin.val_last]; omega]

theorem at_root (u : Later m q h l c) {d : ℕ} (ok : d ≤ h) :
    atDepth (align m q h l c d u) d = u.1 := by
  let j : Fin (h+1) := ⟨d,by omega⟩
  have rot : turn (h+1) (h-d) j = Fin.last h := by
    ext
    rw [turn_val _ (by dsimp [j]; omega), Fin.val_last]
    dsimp [j]
    omega
  exact (spine_read u d j).trans (by rw [rot, Fin.snoc_last])

theorem before_root (u : Later m q h l c) {d : ℕ} (ok : d ≤ h) {j : ℕ} (small : j < d) :
    atDepth (align m q h l c d u) j = u.2.1 ⟨j + (h-d), by omega⟩ := by
  let a : Fin (h+1) := ⟨j,by omega⟩
  have rot : turn (h+1) (h-d) a = Fin.castSucc ⟨j+(h-d), by omega⟩ := by
    ext
    rw [turn_val _ (by dsimp [a]; omega)]
    rfl
  exact (spine_read u d a).trans (by rw [rot, Fin.snoc_castSucc])

theorem coins_at (u : Later m q h l c) {d : ℕ} (ok : d ≤ h) {j : ℕ} (small : j < d)
    (x : Index m q h) :
    (align m q h l c d u).2.2 (⟨j, by omega⟩,x) = u.2.2 (⟨j + (h-d), by omega⟩,x) := by
  have rot : turn h (h-d) ⟨j,by omega⟩ = ⟨j+(h-d), by omega⟩ := by
    ext
    exact turn_val _ (by dsimp; omega)
  exact congrArg (fun t ↦ u.2.2 (t,x)) rot

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide Finset
open scoped BigOperators

variable {P : Suite} {State : Type} {m q h c b : ℕ} (i : Wide.Slot q)
    (r : Pairs P (Wide.count m q h))

def oldTable (r : Pairs P (Wide.count m q h)) : Wide.Table P m q h :=
  fun a ↦ pubs r (Wide.code m q h a)

def pay (j : Index m q h) : Index m q h :=
  if pubs r j ∈ List.ofFn (Wide.prior i (oldTable r)) then
    recipient i (oldTable r) (pubs r j)
  else first (pubs r) j

theorem pay_at (j : Index m q h) : pubs r (pay i r j) = pubs r j := by
  unfold pay
  split
  · rename_i mem
    have hx := recipient_eq i (oldTable r) mem
    simpa only [allKeys, oldTable, Equiv.apply_symm_apply] using hx
  · exact at_first _ _

theorem pay_iff (j k : Index m q h) : pay i r j = pay i r k ↔ pubs r j = pubs r k := by
  constructor
  · exact fun e ↦ (pay_at i r j).symm.trans ((congrArg (pubs r) e).trans (pay_at i r k))
  · intro e
    simp only [pay, e, (first_iff _ _ _).mpr e]

theorem pay_old (j : Index m q h) (valid : old i ((Wide.code m q h).symm j)) :
    pay i r j = recipient i (oldTable r) (pubs r j) := by
  have mem := Wide.prior_mem (tab := oldTable r) valid
  rw [show oldTable r ((Wide.code m q h).symm j) = pubs r j from
    congrArg (pubs r) ((Wide.code m q h).apply_symm_apply j)] at mem
  exact ite_eq_left mem

def channel (v : Index m q h → Fin h) (j : Index m q h) := (v j, pay i r j)

theorem channel_law (v : Index m q h → Fin h) (g : Tail (Wide.count m q h) c → ℝ) :
    (𝔼 t : Coins h (Wide.count m q h) c, g (t ∘ channel i r v)) =
    𝔼 u, g (u ∘ thin (pubs r) v) := by
  refine reindex _ _ ?_ g
  intro j k
  simp only [thin, channel, first_iff, Prod.mk.injEq, pay_iff]

def dispatch (coin : Bits c → P.Coins) (Z : Player P h (Wide.count m q h) b State)
    (tag : P.PK) (p : P.PK × P.SK) (f : Pairs P h)
    (t : Coins h (Wide.count m q h) c) : Bits b → ℝ :=
  let a := Z.plan tag r
  Z.run a.1 (pubs f) p.1 (deliver coin r f p.2 a.2 (t ∘ channel i r a.2))

theorem dispatch_law (coin : Bits c → P.Coins) (Z : Player P h (Wide.count m q h) b State)
    (tag : P.PK) (p : P.PK × P.SK) (f : Pairs P h) (g : (Bits b → ℝ) → ℝ) :
    (𝔼 t, g (dispatch i r coin Z tag p f t)) =
    𝔼 u, g (chosen coin Z tag p.1 r f p.2 u) := by
  let a := Z.plan tag r
  exact channel_law i r a.2 (fun t ↦ g (Z.run a.1 (pubs f) p.1 (deliver coin r f p.2 a.2 t)))

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {m q h : ℕ} (S : Setup P bits) (z : ℕ)
    (hh : 0 < h) (i : Wide.Slot q)

abbrev Front (S : Setup P bits) (z m q h : ℕ) := Earlier m q h (S.pairs z).length
abbrev Back (S : Setup P bits) (z m q h : ℕ) :=
  Later m q h (S.pairs z).length (S.coins z).length

def pool (a : Front S z m q h) : Pairs (P z) (Wide.count m q h) := pair S z ∘ a.2
def line (u : Back S z m q h) : Pairs (P z) h := pair S z ∘ u.2.1

variable (w : Trial S z m q h) (a : Front S z m q h) (d : ℕ) (u : Back S z m q h)

def plant : Trial S z m q h := late i (early i w a) (align m q h _ _ d u)

def sheet := world S z (plant S z i w a d u).1

theorem sheet_tag :
    Wide.Derived.tags (sheet S z i w a d u) i = (pair S z a.1).1 := by
  simp [Wide.Derived.tags, sheet, world, sample, plant, late, early]

theorem sheet_old (x : Address m q h) (ok : old i x) :
    (sheet S z i w a d u).1 x = pool S z a (Wide.code m q h x) := by
  rcases x with x | ⟨j,l⟩ | ⟨j,l⟩
  · rfl
  · rfl
  · have away : j ≠ i := (show j < i from ok).ne
    simp only [sheet, world, sample, plant, late, early, atFocus, away, ↓reduceIte, pool,
      Function.comp_apply, Wide.focus]

theorem sheet_prior :
    Wide.prior i (Wide.table (sheet S z i w a d u)) = Wide.prior i (oldTable (pool S z a)) := by
  funext j
  exact congrArg Prod.fst (sheet_old S z i w a d u _ (limit_old _ _))

theorem sheet_recipient (p : (P z).PK) :
    recipient i (Wide.table (sheet S z i w a d u)) p = recipient i (oldTable (pool S z a)) p := by
  simp only [recipient, Wide.lookup, sheet_prior]

theorem sheet_fresh (j : ℕ) :
    fresh S z i (plant S z i w a d u).1 j =
      pair S z (atDepth (align m q h _ _ d u) j) := by
  by_cases small : j < h <;>
    simp only [fresh, atDepth, small, ↓reduceDIte, plant, late, Wide.focus, atFocus, ↓reduceIte]

theorem sheet_root (ok : d ≤ h) :
    fresh S z i (plant S z i w a d u).1 d = pair S z u.1 := by
  rw [sheet_fresh, at_root _ ok]

theorem sheet_member (ok : d ≤ h) {j : ℕ} (small : j < d) :
    fresh S z i (plant S z i w a d u).1 j =
    line S z u ⟨j+(h-d), by omega⟩ := by
  rw [sheet_fresh, before_root _ ok small]
  rfl

def actual := Wide.tape hh (sheet S z i w a d u) i

theorem sheet_coin (ok : d ≤ h) {j : ℕ} (small : j < d)
    (k : Index m q h) (prior : old i ((Wide.code m q h).symm k)) :
    (actual S z hh i w a d u).coins (j+1) (pubs (pool S z a) k) =
    coin S z (u.2.2 (⟨j+(h-d), by omega⟩,pay i (pool S z a) k)) := by
  rw [pay_old i _ k prior, ← coins_at u ok small]
  simp only [actual, Wide.tape, Nat.add_sub_cancel, small.trans_le ok, ↓reduceDIte, sheet_recipient]
  simp only [sheet, world, sample, plant, late, ↓reduceIte, Function.comp_apply]

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

section
variable {P : Suite} {X : Type} {h N : ℕ}

def field (f : Fin h → X) (p : X) (d j : ℕ) : X :=
  if x : j+(h-d) < h then f ⟨j+(h-d),x⟩ else p

def publicLayer (r : Pairs P N) (f : Fin h → P.PK) (p : P.PK)
    (C : Fin N → P.CT) (d j : ℕ) (L : List (Fin N)) : Version P :=
  ⟨field f p d (j+1), field f p d j, L.map (fun k ↦ (pubs r k, C k))⟩

def rebuild (r : Pairs P N) (f : Fin h → P.PK) (p : P.PK)
    (C : Fin N → P.CT) (d : ℕ) (L : Fin d → List (Fin N)) : Patch P :=
  ⟨field f p d 0,(List.ofFn fun j ↦ publicLayer r f p C d j.val (L j)).reverse⟩
end

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {m q h : ℕ} (S : Setup P bits) (z : ℕ)
    (hh : 0 < h) (i : Wide.Slot q)
    (w : Trial S z m q h) (a : Front S z m q h) (d : ℕ) (u : Back S z m q h)

def boxes (v : Index m q h → Fin h) :=
  deliver (coin S z) (pool S z a) (line S z u) (pair S z u.1).2 v
    (u.2.2 ∘ channel i (pool S z a) v)

theorem actual_public (ok : d ≤ h) {j : ℕ} (used : j ≤ d) :
    (actual S z hh i w a d u).key j =
    field (pubs (line S z u)) (pair S z u.1).1 d j := by
  have key := fresh_key S z hh i (plant S z i w a d u).1 j
  refine key.symm.trans ?_
  rcases used.eq_or_lt with rfl | small
  · rw [sheet_root S z i w a _ u ok, field, dite_eq_right (by omega)]
  · rw [sheet_member S z i w a d u ok small, field, dite_eq_left (by omega)]
    rfl

theorem actual_secret (ok : d ≤ h) (j : Fin d) :
    (S.K z).sk ((actual S z hh i w a d u).key j.val) =
    (line S z u ⟨j.val+(h-d), by omega⟩).2 := by
  rw [actual_public S z hh i w a d u ok j.isLt.le, field, dite_eq_left (by omega)]
  exact S.pointwise z _

theorem actual_message (ok : d ≤ h) (j : Fin d) :
    (S.K z).sk ((actual S z hh i w a d u).key (j.val+1)) =
    if small : (j.val+(h-d))+1 < h then
      (line S z u ⟨j.val+(h-d)+1,small⟩).2 else (pair S z u.1).2 := by
  rw [actual_public S z hh i w a d u ok j.isLt, field]
  split
  · rw [dite_eq_left (by omega)]
    have eq : j.val+1+(h-d) = j.val+(h-d)+1 := by omega
    simp only [eq]
    exact S.pointwise z _
  · rw [dite_eq_right (by omega)]
    exact S.pointwise z _

theorem actual_box (ok : d ≤ h) (j : Fin d) (v : Index m q h → Fin h) (k : Index m q h)
    (valid : old i ((Wide.code m q h).symm k)) (chosen : v k = ⟨j.val+(h-d), by omega⟩) :
    let τ := actual S z hh i w a d u
    let p := pubs (pool S z a) k
    (P z).enc ((P z).share p ((S.K z).sk (τ.key j.val)))
      ((S.K z).sk (τ.key (j.val+1))) (τ.coins (j.val+1) p) =
    boxes S z i a u v k := by
  dsimp only [boxes, deliver, Function.comp_apply, channel]
  rw [actual_secret S z hh i w a d u ok j, actual_message S z hh i w a d u ok j,
    sheet_coin S z hh i w a d u ok j.isLt k valid, chosen]

variable (actor : User m) (t : Tree (User m) (P z))
    (v : Index m q h → Fin h) (L : Fin d → List (Index m q h))

def peers (a : Front S z m q h) (actor : User m) (t : Tree (User m) (P z))
    (j : Fin h) :=
  Wide.targets (oldTable (pool S z a)) i actor t j

theorem actual_peers (ok : d ≤ h) (j : Fin d) :
    layerPeers t actor (actual S z hh i w a d u) j.val =
    peers S z i a actor t ⟨j.val, by omega⟩ := by
  simp only [layerPeers, peers, Wide.targets, actual, Wide.tape, dummyAt, Nat.add_sub_cancel,
    j.isLt.trans_le ok, ↓reduceDIte]
  rw [Wide.table, sheet_old S z i w a d u (spare i _) (by trivial)]
  rfl

structure Admission (ok : d ≤ h) : Prop where
  names : ∀ j : Fin d, (L j).map (pubs (pool S z a)) =
    peers S z i a actor t ⟨j.val, by omega⟩
  prior : ∀ j k, k ∈ L j → old i ((Wide.code m q h).symm k)
  assigned : ∀ j k, k ∈ L j → v k = ⟨j.val + (h-d), by omega⟩

theorem actual_layer (ok : d ≤ h) (adm : Admission S z i a d actor t v L ok) (j : Fin d) :
    let τ := actual S z hh i w a d u
    Version.wrap (τ.key j.val) ((S.K z).sk (τ.key j.val))
      (τ.key (j.val+1)) ((S.K z).sk (τ.key (j.val+1)))
      (layerPeers t actor τ j.val) (τ.coins (j.val+1)) =
    publicLayer (pool S z a) (pubs (line S z u)) (pair S z u.1).1 (boxes S z i a u v)
      d j.val (L j) := by
  dsimp only [Version.wrap, publicLayer]
  rw [actual_peers S z hh i w a d u actor t ok j, ← adm.names j, List.map_map]
  congr 1
  · exact actual_public S z hh i w a d u ok j.isLt
  · exact actual_public S z hh i w a d u ok j.isLt.le
  · refine List.map_congr_left fun k mem ↦ ?_
    exact congrArg (Prod.mk _) (actual_box S z hh i w a d u ok j v k
      (adm.prior j k mem) (adm.assigned j k mem))

theorem actual_patch (ok : d ≤ h) (perfect : t.Perfect) (depth : t.depth = d)
    (adm : Admission S z i a d actor t v L ok) :
    (t.plan (S.K z) actor (actual S z hh i w a d u)).path =
    rebuild (pool S z a) (pubs (line S z u)) (pair S z u.1).1 (boxes S z i a u v) d L := by
  have parts : ∀ x y : Patch (P z), x.personal = y.personal → x.layers = y.layers → x = y := by
    rintro ⟨p,l⟩ ⟨p',l'⟩ a₁ a₂
    exact congrArg₂ Patch.mk a₁ a₂
  refine parts _ _ ?_ ?_
  · rw [Tree.plan_personal]
    exact actual_public S z hh i w a d u ok (Nat.zero_le _)
  · simp only [rebuild]
    apply List.reverse_inj.mp
    rw [List.reverse_reverse]
    apply List.ext_getElem?
    intro j
    by_cases small : j < d
    · rw [plan_layer perfect _ _ _ (depth.symm ▸ small), List.getElem?_ofFn, dite_eq_left small]
      exact congrArg some (actual_layer S z hh i w a d u actor t v L ok adm ⟨j,small⟩)
    · rw [List.getElem?_eq_none (by simp [Tree.plan_length perfect, depth]; omega),
        List.getElem?_eq_none (by simp; omega)]

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Original
open IdealSecret Live Live.Wide MeasureTheory SingleChallenge Batch.Path Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 560000

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {State : Type} (S : Setup P bits)
section
variable {m q h : ℕ} (z : ℕ) (hh : 0 < h)
    (A : Wide.Derived.Tagged (P z) (bits z) m q) (k : ℕ) (i : Wide.Slot q)

theorem no_score (queries : ∀ a, Game.QueryBound (A a) (q+1))
    (w : Trial S z m q h) (miss : hit S z hh A k i w = none) (y : Bits (bits z)) :
    score S z hh A k i w y = 0 := by
  let I := inputs S z hh w.1
  let B := Original.actor S z A w.1
  let d := (I.tree B k).fill (output S z hh w.1)
  let t := Position.extend w.2 (S.pad z)
  have value : d.value i.val t = none := by
    dsimp only [d, t]
    rw [Public.Program.locate_value,
      locate_other i w.2 (S.pad z) (output S z hh w.1) (other S z hh i w.1)
        (I.tree_slot k (queries _) i) (other_eq S z hh i w.1)]
    exact congrArg (Option.map (output S z hh w.1)) miss
  have none : d.probe i.val t = Option.none := by
    unfold ReadTree.value at value
    exact Option.map_eq_none_iff.mp value
  have same : d.probe i.val (Position.extend w.2 y) = d.probe i.val t :=
    ReadTree.probe_prefix _ fun j hj ↦ by simp [t, Position.extend, hj.trans i.isLt]
  apply ite_eq_right
  intro used
  have prob := (result_iff S z hh A k i queries w y false).mp used
  change Position.observe (Game.Accept k true) false y (d.probe i.val (Position.extend w.2 y)) at prob
  rw [same, none] at prob
  exact prob

variable (w : Trial S z m q h) (a : Front S z m q h) (d : ℕ) (u : Back S z m q h)

def label (a : Front S z m q h) := (pair S z a.1).1

theorem gain_at (queries : ∀ a, Game.QueryBound (A a) (q+1)) (ok : d ≤ h)
    (depth : ∀ p, hit S z hh A k i (plant S z i w a d u) = some p → p.tree.depth = d) :
    gain S z hh A k i (plant S z i w a d u) =
    contrast (S.enc z ((P z).share (label S z a) (pair S z u.1).2))
      (score S z hh A k i (plant S z i w a d u)) := by
  unfold gain contrast
  congr 1
  cases loc : hit S z hh A k i (plant S z i w a d u) with
  | none =>
    rw [no_score S z hh A k i queries _ loc, no_score S z hh A k i queries _ loc]
  | some p =>
    rw [challenge, loc, Option.map_some, Option.getD_some, real, depth p loc,
      sheet_root S z i w a d u ok]
    rw [show world S z (plant S z i w a d u).1 = sheet S z i w a d u from rfl, sheet_tag]
    rfl

abbrev Scheme (P : Suite) (h m q b : ℕ) (State : Type) :=
  Player P h (Wide.count m q h) b State

def observedRow (Z : Scheme (P z) h m q (bits z) State) :=
  dispatch i (pool S z a) (coin S z) Z (label S z a) (pair S z u.1) (line S z u) u.2.2

def Replay (Z : Scheme (P z) h m q (bits z) State) : Prop :=
  ∀ x : Front S z m q h, ∃ j ≤ h, ∀ t : Back S z m q h,
    (∀ p, hit S z hh A k i (plant S z i w x j t) = some p → p.tree.depth = j) ∧
    ∀ y, score S z hh A k i (plant S z i w x j t) y = observedRow S z i x t Z y

variable (Z : Scheme (P z) h m q (bits z) State)

theorem replay_back (queries : ∀ a, Game.QueryBound (A a) (q+1))
    (sim : Replay S z hh A k i w Z) :
    (𝔼 t, gain S z hh A k i (late i (early i w a) t)) =
    𝔼 t, contrast (S.enc z ((P z).share (label S z a) (pair S z t.1).2))
      (observedRow S z i a t Z) := by
  obtain ⟨j, ok, active⟩ := sim a
  symm
  refine Fintype.expect_equiv (align m q h _ _ j) _ _ fun t ↦ ?_
  exact (congrArg (contrast _) (funext (active t).2).symm).trans
    (gain_at S z hh A k i w a j t queries ok (active t).1).symm

theorem replay_front (queries : ∀ a, Game.QueryBound (A a) (q+1))
    (sim : Replay S z hh A k i w Z) :
    (𝔼 x, 𝔼 t, gain S z hh A k i (late i (early i w x) t)) =
      𝔼 g, 𝔼 p, selected (S.key z) (pair S z) (coin S z) Z
        (pair S z g).1 (pair S z p).1 (pair S z p).2 := by
  simp_rw [replay_back S z hh A k i w _ Z queries sim]
  rw [uniform_product]
  refine expect_congr rfl fun g _ ↦ ?_
  simp_rw [uniform_product (A := Bits (S.pairs z).length)
    (B := Tail h (S.pairs z).length × Coins h (Wide.count m q h) (S.coins z).length)]
  rw [expect_comm]
  refine expect_congr rfl fun p _ ↦ expect_congr rfl fun x _ ↦ ?_
  rw [uniform_product]
  refine expect_congr rfl fun f _ ↦ ?_
  exact dispatch_law i (pool S z (g,x)) (coin S z) Z (pair S z g).1 (pair S z p)
    (pair S z ∘ f) (contrast (S.enc z ((P z).share (pair S z g).1 (pair S z p).2)))

theorem one (queries : ∀ a, Game.QueryBound (A a) (q+1))
    (Z : Trial S z m q h → Scheme (P z) h m q (bits z) State)
    (sim : ∀ x, Replay S z hh A k i x (Z x)) :
    (𝔼 x, gain S z hh A k i x) =
    𝔼 x, 𝔼 g, 𝔼 p, selected (S.key z) (pair S z) (coin S z) (Z x)
      (pair S z g).1 (pair S z p).1 (pair S z p).2 := by
  rw [two_stage i]
  exact expect_congr rfl fun x _ ↦ replay_front S z hh A k i x (Z x) queries (sim x)

end

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {m q h r : ℕ → ℕ} {σ : ℕ → Type}
    (hh : ∀ z, 0 < h z) (T : Phase.Private.Tagged P bits m q σ r) (z k : ℕ)

theorem total_replay
    (Z : Bits (r z) → Wide.Slot (q z) → Trial S z (m z) (q z) (h z) →
      Scheme (P z) (h z) (m z) (q z) (bits z) State)
    (sim : ∀ a i w, Replay S z (hh z) (localActor T z a) k i w (Z a i w)) :
    Phase.Private.totalFlex hh S T z k =
    𝔼 a, ∑ i, 𝔼 w, 𝔼 g, 𝔼 p, selected (S.key z) (pair S z) (coin S z) (Z a i w)
      (pair S z g).1 (pair S z p).1 (pair S z p).2 := by
  rw [total S hh T z k]
  refine expect_congr rfl fun a _ ↦ sum_congr rfl fun i _ ↦ ?_
  exact one S z (hh z) (localActor T z a) k i
    (Select.Meter.Actor.select_queries _) (Z a i) (sim a i)

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Original

end
