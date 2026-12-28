import Proofs.BeeKEM.PPT.Frontier.MachineFinal
import Proofs.BeeKEM.Security.ScoreIdentity

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.PassClosure

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Phase.Private Phase.Private.Window
open TreeStack (size_pair size_unary unary_time)
open MeasureTheory
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {a : Driver}

def driver (q : Nat → Nat) (a : Driver) : Driver where
  boot x := pair (encUnary (q (Inspect.qTag x) + 1)) (a.boot x)
  move x :=
    if (left x).length = 0 then (true,true,[])
    else
      let act := a.move (right x)
      if act.1 then (true,true,[]) else act
  resume x := pair (encUnary ((left x.1).length - 1)) (a.resume (right x.1,x.2))

theorem time (hq : ComputableInPolyTime q encUnary encUnary) (ht : a.Time) :
    (driver q a).Time where
  boot := pair_time (unary_time (unary_add' (hq.comp (Inspect.qTag_time id')) (.const 1))) ht.boot
  move := by
    have st := ComputableInPolyTime.id' (encIn := encBits)
    have ex := (length_bits.comp (left_time st)).decide_eq' (.const 0)
    have act := ht.move.comp (right_time st)
    have done : ComputableInPolyTime (fun _ ↦ (true,true,([] : Word)))
        encBits (encProd encBool (encProd encBool encBits)) := .const _
    exact ex.ite_decide done (act.fst'.ite done act)
  resume := by
    have st := ComputableInPolyTime.fst encBits encBits
    have y := ComputableInPolyTime.snd encBits encBits
    have rem := unary_sub' (length_bits.comp (left_time st)) (.const 1)
    exact pair_time (unary_time rem) (ht.resume.comp ((right_time st).prod y))

section
variable {X R τ : Type} {V : Actor X R τ} {z n i : Nat} {tape tags : Word}
    {s : Nat × τ} {req : Request X → Word} {reply : R → Word} {e : τ → Word}
    {bound : Nat → Nat}

def start (z : Nat) (tape tags : Word) (reply : R → Word) (y : R) :=
  clientInput z tape tags (reply y)

theorem limited (go : Limited (Compile.Track.wrap V (q z+1))
    (start z tape tags reply) reply n i s) :
    Limited V (start z tape tags reply) reply n i s.2 ∧ s.1 ≤ q z+1 ∧ z ≤ n := by
  induction go with
  | boot y short =>
    simp only [start,clientInput,size_pair,size_unary] at short
    exact ⟨.boot y (by simpa only [start,clientInput,size_pair,size_unary] using short),
      le_rfl,by omega⟩
  | after _ asked y short ih =>
    exact ⟨.after ih.1 (Compile.Track.request V asked) y short,
      (Nat.sub_le _ _).trans ih.2.1,ih.2.2⟩

def space (bound : Nat → Nat) (c d n : Nat) :=
  2 * (c * (n+1)^d + 1) + 1 + bound n

theorem poly (hb : PolynomiallyBounded bound) (c d : Nat) :
    PolynomiallyBounded (space bound c d) := by
  unfold space
  fun_prop

theorem acts {c d : Nat} (le : ∀ j, q j ≤ c * (j+1)^d)
    (ok : Acts a V req (start z tape tags reply) reply e (q z+1) bound) :
    Acts (driver q a) (Compile.Track.wrap V (q z+1)) req (start z tape tags reply)
      reply (fun s ↦ pair (encUnary s.1) (e s.2)) (q z+1) (space bound c d) where
  boot y := by
    simp only [driver,Inspect.qTag,ok.boot,Compile.Track.wrap]
    simp only [start,clientInput,left_pair,size_unary]
  move i s go hi := by
    simp only [driver,left_pair,right_pair,size_unary,
      ok.move i s.2 (Compile.Track.reached V go) hi,Compile.Track.wrap,Compile.Track.move]
    split
    · rfl
    · cases (V.move s.2).value <;> rfl
  resume i s go hi r asked y := by
    simp only [driver,left_pair,right_pair,size_unary,Compile.Track.wrap,
      ok.resume i s.2 (Compile.Track.reached V go) hi r (Compile.Track.request V asked) y]
  size n i s go hi := by
    obtain ⟨orig,rem,zn⟩ := limited go
    have sz := ok.size n i s.2 orig hi
    have qn : q z ≤ c * (n+1)^d := (le z).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.succ_le_succ zn) d))
    simp only [size_pair,size_unary,space]
    omega

end

theorem program (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary) (a₀ : Machine.Program) :
    ∃ a₁ : Machine.Program, ∀ {R : Type} (z : Nat) (t g : Word) (reply : R → Word),
      (Machine.policy a₁ (m z) (start z t g reply) reply).player (q z+1) =
        Mass.track ((Machine.policy a₀ (m z) (start z t g reply) reply).player (q z+1)) := by
  obtain ⟨c,d,le⟩ := polynomiallyBounded_iff_le.mp hq.polynomiallyBounded
  obtain ⟨C,D,cap⟩ := polynomiallyBounded_iff_le.mp (poly (Machine.space_poly a₀) c d)
  let a₁ : Machine.Program :=
    ⟨driver q (Machine.drive a₀ m),time hq (Machine.drive_time a₀ hm),C,D⟩
  refine ⟨a₁,?_⟩
  intro R z t g reply
  have ok := acts (z := z) (tape := t) (tags := g) le
    (Machine.acts a₀ m z t g reply (q z+1))
  exact (Machine.represents (a := a₁) ok cap).trans (Compile.Track.track _ _)

variable (p : Inputs S W m q r) (a₀ : Machine.Program)
include p in
theorem both_program :
    ∃ a₁ : Machine.Program,
      (∀ i z, rawPlayer q (Machine.raw a₁ (channel S W m) r) i z =
        Mass.track (rawPlayer q (Machine.raw a₀ (channel S W m) r) i z)) ∧
      (∀ i z, flexPlayer (Machine.tagged a₁ (channel S W m) W q r) i z =
        Mass.tracked (flexPlayer (Machine.tagged a₀ (channel S W m) W q r) i z)) := by
  obtain ⟨a₁,same⟩ := program p.size.members p.size.queries a₀
  refine ⟨a₁,?_,?_⟩
  · intro i z
    let t : Fin (Phase.Private.count r z) :=
      ⟨i % Phase.Private.count r z,Nat.mod_lt i (Phase.Private.positive r z)⟩
    exact same z (toss t) [] ((channel S W m).response z)
  · intro i z
    funext ids
    let t : Fin (Phase.Private.count r z) :=
      ⟨i % Phase.Private.count r z,Nat.mod_lt i (Phase.Private.positive r z)⟩
    exact same z (toss t) (publicCode W z ids) ((channel S W m).response z)

variable {D : Phase.Private.Original P bits m σ r} {T : Phase.Private.Tagged P bits m q σ r}

open IdealSecret (Bits)
open Lottery.AddressSampler (rank)

variable {τ : Nat → Type} {D' : Phase.Private.Original P bits m τ r}
    {T' : Phase.Private.Tagged P bits m q τ r} (hh : ∀ z, 0 < h z)

theorem raw_run (same : ∀ i z, rawPlayer q D' i z = Mass.track (rawPlayer q D i z))
    (z k : Nat) (w : Nat → Bool) (x : Phase.Private.Sample P bits m q h r z) :
    let G := rawGame S hh m q r z
    G.run (rawActor D' q z) k w x = Mass.positive (G.run (rawActor D q z) k w x) := by
  have play (u : Bits (r z)) :
      (Phase.Private.read D' z u).value.player (q z+1) =
        Mass.track ((Phase.Private.read D z u).value.player (q z+1)) := by
    rw [read_value,read_value]
    exact same ((rank _) u).val z
  simp only [rawGame,rawActor,Phase.Private.run,play,Mass.run]

theorem flex_run (same : ∀ i z, flexPlayer T' i z = Mass.tracked (flexPlayer T i z))
    (z k : Nat) (w : Nat → Bool) (x : Phase.Private.Sample P bits m q h r z) :
    let G := flexGame S hh m q r z
    G.run (flexActor T' z) k w x = Mass.positive (G.run (flexActor T z) k w x) := by
  have play (u : Bits (r z)) :
      Actor.select (Phase.Private.read T' z u).value =
        Mass.tracked (Actor.select (Phase.Private.read T z u).value) := by
    rw [read_value,read_value]
    exact same ((rank _) u).val z
  simp only [flexGame,flexActor,Phase.Private.run,SingleChallenge.Source.compiled_run,
    play,Mass.tracked,Mass.run]

section
variable {U Ω Y R : Type} [MeasurableSpace Ω]

noncomputable def gap (G : Game U Ω Y R) (μ : Measure Ω) (A : Game.Player U R) (k : Nat) :=
  ENNReal.ofReal |G.safeProb μ A k true - G.safeProb μ A k false|

theorem gap_eq {G : Game U Ω Y R} {A A' : Game.Player U R} {k : Nat} {μ : Measure Ω}
    (same : ∀ w x, G.run A' k w x = Mass.positive (G.run A k w x)) :
    gap G μ A k = ENNReal.ofReal (G.ki μ A' k) := by
  simp only [gap,Game.ki,Game.outputProb,Game.safeProb,same,Mass.positive,Game.Accept,and_true]

end

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

include p in
theorem raw_small
    (all : ∀ a : Machine.Program, UniformSmall (rawKI S hh (Machine.raw a (channel S W m) r) q)) :
    UniformSmall (fun z k ↦ gap (rawGame S hh m q r z) (distribution S m q h r z)
      (rawActor (Machine.raw a₀ (channel S W m) r) q z) k) := by
  obtain ⟨a₁,same,_⟩ := both_program p a₀
  apply (all a₁).mono
  intro z k _
  exact (gap_eq (G := rawGame S hh m q r z) (μ := distribution S m q h r z)
    (A := rawActor (Machine.raw a₀ (channel S W m) r) q z)
    (A' := rawActor (Machine.raw a₁ (channel S W m) r) q z) (k := k)
    (raw_run (S := S) hh same z k)).le

include p in
theorem flex_small
    (all : ∀ a : Machine.Program, UniformSmall (flexKI S hh (Machine.tagged a (channel S W m) W q r))) :
    UniformSmall (fun z k ↦ gap (flexGame S hh m q r z) (distribution S m q h r z)
      (flexActor (Machine.tagged a₀ (channel S W m) W q r) z) k) := by
  obtain ⟨a₁,_,same⟩ := both_program p a₀
  apply (all a₁).mono
  intro z k _
  exact (gap_eq (G := flexGame S hh m q r z) (μ := distribution S m q h r z)
    (A := flexActor (Machine.tagged a₀ (channel S W m) W q r) z)
    (A' := flexActor (Machine.tagged a₁ (channel S W m) W q r) z) (k := k)
    (flex_run (S := S) hh same z k)).le

private theorem ratio_aux {p₁ p₀ s₁ s₀ : ℝ} (h₁ : 0 < s₁) (h₀ : 0 < s₀)
    (lo : 0 ≤ p₀) (hi : p₀ ≤ s₀) :
    |p₁/s₁ - p₀/s₀| ≤ (|p₁-p₀|+|s₁-s₀|)/s₁ := by
  have eq : p₁/s₁ - p₀/s₀ = ((p₁-p₀) - (s₁-s₀)*(p₀/s₀))/s₁ := by
    field_simp
    ring
  rw [eq,abs_div,abs_of_pos h₁]
  apply div_le_div_of_nonneg_right _ h₁.le
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul,abs_of_nonneg (div_nonneg lo h₀.le)]
  exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one h₀).mpr hi)

theorem ratio {p₁ p₀ s₁ s₀ : ℝ} (h₁ : 0 < s₁) (h₀ : 0 < s₀)
    (lo₁ : 0 ≤ p₁) (hi₁ : p₁ ≤ s₁) (lo₀ : 0 ≤ p₀) (hi₀ : p₀ ≤ s₀) :
    |p₁/s₁ - p₀/s₀| ≤ (|p₁-p₀|+|s₁-s₀|)/max s₀ s₁ := by
  rcases le_total s₀ s₁ with h|h
  · rw [max_eq_right h]
    exact ratio_aux h₁ h₀ lo₀ hi₀
  · rw [max_eq_left h,abs_sub_comm (p₁/s₁),abs_sub_comm p₁,abs_sub_comm s₁]
    exact ratio_aux h₀ h₁ lo₁ hi₁

theorem conditional_small {p₁ p₀ s₁ s₀ : Nat → Nat → ℝ}
    (bounds : ∀ z k, 1 ≤ k → 0 ≤ p₁ z k ∧ p₁ z k ≤ s₁ z k ∧ 0 ≤ p₀ z k ∧ p₀ z k ≤ s₀ z k)
    (hp : UniformSmall (fun z k ↦ ENNReal.ofReal |p₁ z k - p₀ z k|))
    (hs : UniformSmall (fun z k ↦ ENNReal.ofReal |s₁ z k - s₀ z k|))
    (lower : ∃ c N : Nat, ∀ z ≥ N, ∀ k, 1 ≤ k → 1 ≤ (z : ℝ)^c * max (s₀ z k) (s₁ z k)) :
    (∃ N : Nat, ∀ z ≥ N, ∀ k, 1 ≤ k → 0 < s₁ z k ∧ 0 < s₀ z k) ∧
    UniformSmall (fun z k ↦ ENNReal.ofReal |p₁ z k/s₁ z k - p₀ z k/s₀ z k|) := by
  obtain ⟨c,N,low⟩ := lower
  obtain ⟨I,small⟩ := (hs.accuracy (c+1)).half
  have pos (z : Nat) (hz : max N I ≤ z) (k : Nat) (hk : 1 ≤ k) :
      0 < s₁ z k ∧ 0 < s₀ z k := by
    obtain ⟨hN,hI⟩ := max_le_iff.mp hz
    have half : (z : ℝ)^c * |s₁ z k - s₀ z k| ≤ 1/2 := by
      apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 1/2)).mp
      rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_natCast,ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_one,
        ENNReal.ofReal_ofNat]
      exact small z hI k hk
    have strict : |s₁ z k - s₀ z k| < max (s₀ z k) (s₁ z k) := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ (z : ℝ)^c by positivity)
      exact lt_of_le_of_lt half (lt_of_lt_of_le (by norm_num) (low z hN k hk))
    rcases lt_max_iff.mp strict with gt|gt
    · constructor <;> linarith [neg_le_abs (s₁ z k - s₀ z k),abs_nonneg (s₁ z k - s₀ z k)]
    · constructor <;> linarith [le_abs_self (s₁ z k - s₀ z k),abs_nonneg (s₁ z k - s₀ z k)]
  refine ⟨⟨_,pos⟩, UniformSmall.iff_accuracy.mpr ?_⟩
  intro d
  have polyPow : PolyBound (fun z ↦ z^c) := ⟨c,0,fun _ _ ↦ le_rfl⟩
  obtain ⟨J,sj⟩ := ((hp.add hs).mul_poly polyPow).accuracy d
  refine ⟨max (max N I) J,fun z hz k hk ↦ ?_⟩
  obtain ⟨hNI,hJ⟩ := max_le_iff.mp hz
  obtain ⟨h₁,h₀⟩ := pos z hNI k hk
  obtain ⟨lo₁,hi₁,lo₀,hi₀⟩ := bounds z k hk
  have inv : 1 / max (s₀ z k) (s₁ z k) ≤ (z : ℝ)^c :=
    (div_le_iff₀ (lt_max_of_lt_left h₀)).mpr (low z (max_le_iff.mp hNI).1 k hk)
  have le : |p₁ z k/s₁ z k - p₀ z k/s₀ z k| ≤
      (z : ℝ)^c * (|p₁ z k-p₀ z k|+|s₁ z k-s₀ z k|) := by
    refine (ratio h₁ h₀ lo₁ hi₁ lo₀ hi₀).trans ?_
    rw [div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_right (by simpa using inv) (by positivity)
  have real := ENNReal.ofReal_le_ofReal le
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast,ENNReal.ofReal_add (by positivity) (by positivity)] at real
  have bound := sj z hJ k hk
  simp only [Nat.cast_pow] at bound
  exact (mul_le_mul_right real _).trans bound

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.PassClosure
