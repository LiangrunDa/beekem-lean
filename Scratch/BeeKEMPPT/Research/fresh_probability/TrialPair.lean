import Scratch.BeeKEMPPT.Research.fresh_probability.TrialDirections

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open scoped BigOperators Classical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 720000

section Cells
variable {P : Suite} {D N : ℕ}

abbrev Source (P : Suite) (D N : ℕ) := ScalarTransfer.Seed P D N

def number (s : Source P D N) (j : Fin D) (i : Fin N) : ℕ :=
  j.val * N + (Record.first (Record.pubs s.old) i).val

def birth (s : Source P D N) (m : P.SK) (j : Fin D) : P.SK :=
  if h : j.val + 1 < D then (s.focus ⟨j.val+1,h⟩).2 else m

def update (s : Source P D N) (u : Fin D → Fin N → P.DK) (m pad : P.SK)
    (n : ℕ) (mid : Bool) : Packet P D N where
  old := s.old
  focus j := (s.focus j).1
  cells j i :=
    let r := number s j i
    let a := (s.old i).1
    let k := if r < n ∨ (r = n ∧ mid = true) then u j (Record.first (Record.pubs s.old) i)
             else P.share a (s.focus j).2
    P.enc k (if r < n then pad else birth s m j) (s.coin j a)

theorem number_lt (s : Source P D N) (j : Fin D) (i : Fin N) :
    number s j i < D*N := by
  calc
    _ < j.val*N + N := Nat.add_lt_add_left (Record.first _ i).isLt _
    _ = (j.val+1)*N := (Nat.succ_mul _ _).symm
    _ ≤ D*N := Nat.mul_le_mul_right _ j.isLt

theorem number_same {j l : Fin D} {i w : Fin N}
    (h : j.val*N+i.val = l.val*N+w.val) : j = l ∧ i = w := by
  have div : ∀ {j l : Fin D} {i w : Fin N},
      j.val*N+i.val = l.val*N+w.val → j.val ≤ l.val := by
    intro x y b c eq
    by_contra! hy
    have a := Nat.mul_le_mul_right N (show y.val + 1 ≤ x.val from hy)
    rw [Nat.succ_mul] at a
    omega
  have eq : j = l := Fin.ext (le_antisymm (div h) (div h.symm))
  subst l
  exact ⟨rfl,Fin.ext (Nat.add_left_cancel h)⟩

theorem update_start (s : Source P D N) (u : Fin D → Fin N → P.DK) (m pad : P.SK) :
    update s u m pad 0 false = row s m := by
  simp [update,row,birth]

theorem update_finish (s : Source P D N) (u : Fin D → Fin N → P.DK) (x b pad : P.SK) :
    update s u x pad (D*N) false = update s u b pad (D*N) false := by
  simp [update,number_lt]

theorem update_reuse (s : Source P D N) (u : Fin D → Fin N → P.DK) (m pad : P.SK)
    (n : ℕ) (t : Bool) (j : Fin D) {i w : Fin N} (h : (s.old i).1 = (s.old w).1) :
    (update s u m pad n t).cells j i = (update s u m pad n t).cells j w := by
  have h' := (Record.first_iff (Record.pubs s.old) i w).mpr h
  simp only [update,number,h,h']
  rfl

theorem change_key (s : Source P D N) (u : Fin D → Fin N → P.DK)
    (m pad : P.SK) (n : ℕ) (t : Bool) (l : Fin D) (w : Fin N)
    (h : (update s u m pad n t).cells l w ≠ (update s u m pad n (!t)).cells l w) :
    number s l w = n := by
  by_contra hn
  apply h
  simp only [update,hn,false_and,or_false]

theorem change_message (s : Source P D N) (u : Fin D → Fin N → P.DK)
    (x b pad : P.SK) (n : ℕ) (t : Bool) (l : Fin D) (w : Fin N)
    (h : (update s u x pad n t).cells l w ≠ (update s u b pad n t).cells l w) :
    l.val + 1 = D ∧ n ≤ number s l w := by
  have h1 : ¬ l.val + 1 < D := by
    intro hlt
    apply h
    simp only [update,birth,hlt,↓reduceDIte]
  refine ⟨le_antisymm l.isLt (not_lt.mp h1),?_⟩
  by_contra! hn
  apply h
  simp only [update,hn,↓reduceIte]

theorem one_cipher (s : Source P D N) (u : Fin D → Fin N → P.DK)
    (m pad : P.SK) (n : ℕ) (l : Fin D) (w : Fin N)
    (h : (update s u m pad n true).cells l w ≠ (update s u m pad (n+1) false).cells l w) :
    number s l w = n := by
  by_contra hn
  apply h
  have e : number s l w ≤ n ↔ number s l w < n := by omega
  simp [update,e,hn]

theorem one_address (s : Source P D N) {j l : Fin D} {v w : Fin N}
    (h : number s l w = j.val*N + v.val) :
    l = j ∧ Record.first (Record.pubs s.old) w = v ∧ (s.old w).1 = (s.old v).1 := by
  obtain ⟨e,e'⟩ := number_same (j := l) (i := Record.first (Record.pubs s.old) w)
    (l := j) (w := v) h
  refine ⟨e,e',?_⟩
  rw [← e']
  exact (Record.at_first (Record.pubs s.old) w).symm

def grid (s : Source P D N) (u : Fin D → Fin N → P.DK) (x b pad : P.SK)
    (enc : P.CT → Word) (n : ℕ) : CellGrid D N :=
  fun t a l w => enc ((update s u (if a then x else b) pad n (!t)).cells l w)

theorem grid_current (s : Source P D N) (u : Fin D → Fin N → P.DK) (x b pad : P.SK)
    (enc : P.CT → Word) (j : Fin D) (v : Fin N)
    (single : ∀ w, (s.old w).1 = (s.old v).1 → w = v) :
    Isolated (grid s u x b pad enc (j.val*N+v.val)) j v := by
  intro t a l w h
  have hc := change_key s u (if a then x else b) pad (j.val*N+v.val) (!t) l w
    (mt (congrArg enc) h)
  obtain ⟨ej,_,eh⟩ := one_address (j := j) (v := v) (l := l) (w := w) s hc
  exact ⟨ej,single w eh⟩

theorem grid_last (s : Source P D N) (u : Fin D → Fin N → P.DK) (x b pad : P.SK)
    (enc : P.CT → Word) (n : ℕ) :
    LastOnly (grid s u x b pad enc n) := by
  intro t a l w h
  exact (change_message s u (if a then x else b) (if !a then x else b) pad n (!t) l w
    (mt (congrArg enc) h)).1
end Cells

structure Run (P : ℕ → Suite) (bits : ℕ → ℕ) (σ : Type) where
  S : Setup P bits
  W : Wire P
  D : ℕ → ℕ
  N : ℕ → ℕ
  q : ℕ → ℕ
  L : ℕ → ℕ
  A : Indexed.Family σ
  z : ℕ
  k : ℕ

namespace Run
variable {P : ℕ → Suite} {bits : ℕ → ℕ} {σ : Type} (g : Run P bits σ)

abbrev PairSeed := TrialTrace.Seed g.S g.z

abbrev Fixed :=
  g.PairSeed × Bits (g.L g.z) × g.PairSeed × g.PairSeed × Bits (bits g.z)

abbrev Sample := Bits (tapeLength g.S g.D g.N g.z)

abbrev Fresh := Fin (g.D g.z) → Fin (g.N g.z) → Bits (bits g.z)

abbrev slots := g.D g.z * g.N g.z

def packetScore (p : g.Fixed) (packet : Packet (P g.z) (g.D g.z) (g.N g.z)) : ℝ :=
  let x := ((g.S.pairs g.z).run p.1).value
  let label := ((g.S.pairs g.z).run p.2.2.2.1).value.1
  let key := (g.S.key g.z) ((P g.z).share label x.2)
  let f := fun (i : Wide.Slot (g.q g.z)) (u : Bits (bits g.z)) =>
    Projection.score (g.A g.k i.val) g.z (g.D g.z) (g.N g.z) (List.ofFn p.2.1)
      (g.W.pk g.z label,g.W.pk g.z x.1,Record.Machine.write g.S g.W g.z packet,List.ofFn u)
  ∑ i, Indexed.diff (f i key,f i p.2.2.2.2)

def signed (p : g.Fixed) (t : g.Sample) : ℝ :=
  let play := fun b => arm g.S g.W g.D g.N g.q g.A g.z g.k (List.ofFn p.2.1)
    p.1 b p.2.2.2.1 t p.2.2.2.2
  play p.1 - play p.2.2.1

abbrev source (t : g.Sample) :=
  Record.Machine.source g.S g.z (g.D g.z) (g.N g.z) t

abbrev keys (u : g.Fresh) := fun j i => (g.S.key g.z).symm (u j i)

abbrev secret (x : g.PairSeed) := ((g.S.pairs g.z).run x).value.2

def relative (p : g.Fixed) (t : g.Sample) (u : g.Fresh) (n : ℕ) (mid : Bool) : ℝ :=
  let play := fun x => g.packetScore p
    (update (g.source t) (g.keys u) (g.secret x) (g.S.fill g.z) n mid)
  play p.1 - play p.2.2.1

theorem before (p : g.Fixed) (t : g.Sample) (u : g.Fresh) :
    g.relative p t u 0 false = g.signed p t := by
  simp only [relative,update_start]
  rfl

theorem after (p : g.Fixed) (t : g.Sample) (u : g.Fresh) :
    g.relative p t u g.slots false = 0 := by
  unfold relative
  dsimp only
  rw [update_finish (g.source t) (g.keys u) (g.secret p.1) (g.secret p.2.2.1)]
  exact sub_self _

def pressure : ℝ := 𝔼 p, (𝔼 t, g.signed p t)^2

theorem mean_eq :
    (𝔼 p, 𝔼 t, g.signed p t) =
      remainder g.S g.W g.D g.N g.q g.L g.A (fun _ _ _ _ _ _ => 1) g.z g.k := by
  simp only [uniform_product,signed,remainder,avg,one_mul]
  refine expect_congr rfl fun x _ => expect_congr rfl fun ω _ => expect_congr rfl fun b _ => ?_
  simp only [← expect_sub_distrib]
  conv_rhs => rw [expect_comm]
  exact expect_congr rfl fun _ _ => expect_comm _ _ _

theorem pressure_bounds :
    (remainder g.S g.W g.D g.N g.q g.L g.A (fun _ _ _ _ _ _ => 1) g.z g.k)^2 ≤ g.pressure := by
  rw [← mean_eq,pressure]
  exact mean_sq _

def keyChange (p : g.Fixed) (t : g.Sample) (u : g.Fresh) (n : ℕ) : ℝ :=
  g.relative p t u n false - g.relative p t u n true

def cipherChange (p : g.Fixed) (t : g.Sample) (u : g.Fresh) (n : ℕ) : ℝ :=
  g.relative p t u n true - g.relative p t u (n+1) false

theorem signed_eq (p : g.Fixed) (t : g.Sample) (u : g.Fresh) :
    g.signed p t = ∑ n ∈ range g.slots, (g.keyChange p t u n + g.cipherChange p t u n) := by
  simp only [keyChange,cipherChange,sub_add_sub_cancel]
  rw [sum_range_sub' (fun n => g.relative p t u n false),g.before,g.after,sub_zero]

def test (cost : g.Fixed → g.Sample → g.Fresh → ℕ → ℝ) (n : ℕ) : ℝ :=
  𝔼 p, 𝔼 a, 𝔼 t, 𝔼 u, g.signed p a * cost p t u n

theorem pressure_eq :
    g.pressure = ∑ n ∈ range g.slots, (g.test g.keyChange n + g.test g.cipherChange n) := by
  have eq : g.pressure = 𝔼 p, 𝔼 a, 𝔼 t, 𝔼 _ : g.Fresh, g.signed p a * g.signed p t := by
    simp only [pressure,pow_two,Fintype.expect_const,expect_mul]
    simp only [mul_expect]
  rw [eq]
  simp only [test,← expect_add_distrib,← expect_sum_comm,← mul_add,← mul_sum]
  exact expect_congr rfl fun p _ => expect_congr rfl fun a _ =>
    expect_congr rfl fun t _ => expect_congr rfl fun u _ => congrArg _ (g.signed_eq p t u)

theorem diagonal_bound :
    (diagonal g.S g.W g.D g.N g.q g.L g.A g.z g.k)^2 ≤
      2 * mixed g.S g.W g.D g.N g.q g.L g.A g.z g.k +
        2 * ∑ n ∈ range g.slots, (g.test g.keyChange n + g.test g.cipherChange n) := by
  let x := diagonal g.S g.W g.D g.N g.q g.L g.A g.z g.k
  let y := remainder g.S g.W g.D g.N g.q g.L g.A (fun _ _ _ _ _ _ => 1) g.z g.k
  have hb := rem_sq g.S g.W g.D g.N g.q g.L g.A (fun _ _ _ _ _ _ => 1) g.z g.k 1
    (fun _ _ _ _ => by norm_num)
  rw [Nat.cast_one,one_pow,one_mul] at hb
  rw [← pressure_eq]
  nlinarith only [hb,g.pressure_bounds,sq_nonneg (x-2*y)]

abbrev player (i : Wide.Slot (g.q g.z)) := g.A g.k i.val

abbrev coins (p : g.Fixed) := List.ofFn p.2.1

abbrev labelKey (p : g.Fixed) := ((g.S.pairs g.z).run p.2.2.2.1).value.1

abbrev label (p : g.Fixed) := g.W.pk g.z (g.labelKey p)

abbrev root (p : g.Fixed) := g.W.pk g.z ((g.S.pairs g.z).run p.1).value.1

abbrev actualKey (p : g.Fixed) := List.ofFn
  ((g.S.key g.z) ((P g.z).share (g.labelKey p) (g.secret p.1)))

abbrev idealKey (p : g.Fixed) := List.ofFn p.2.2.2.2

abbrev old (t : g.Sample) := Fields.arr (fun i => Fields.pairCode g.S g.W g.z ((g.source t).old i))

abbrev focus (t : g.Sample) := Fields.publicCode g.W g.z (fun j => ((g.source t).focus j).1)

abbrev table (p : g.Fixed) (t : g.Sample) (u : g.Fresh) (n : ℕ) :=
  grid (g.source t) (g.keys u) (g.secret p.1) (g.secret p.2.2.1)
    (g.S.fill g.z) (g.W.ct g.z) n

def slotChange (p : g.Fixed) (t : g.Sample) (u : g.Fresh) (n : ℕ)
    (i : Wide.Slot (g.q g.z)) : ℝ :=
  piece (g.player i) g.z (g.coins p) (g.label p) (g.old t) (g.root p) (g.focus t)
    (g.actualKey p) (g.idealKey p) (g.table p t u n)

def slotScore (p : g.Fixed) (t : g.Sample) (u : g.Fresh) (n : ℕ)
    (i : Wide.Slot (g.q g.z)) (y : Word) : Bool → Bool → ℝ :=
  response (g.player i) g.z (g.coins p) (g.label p) (g.old t) (g.root p) (g.focus t) y
    (g.table p t u n)

theorem keyChange_eq (p : g.Fixed) (t : g.Sample) (u : g.Fresh) (n : ℕ) :
    g.keyChange p t u n = ∑ i, g.slotChange p t u n i := by
  let e (i : Wide.Slot (g.q g.z)) a b :=
    g.slotScore p t u n i (g.actualKey p) a b - g.slotScore p t u n i (g.idealKey p) a b
  change ((∑ i, e i true true) - ∑ i, e i true false) -
    ((∑ i, e i false true) - ∑ i, e i false false) = _
  rw [← sum_sub_distrib,← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  change e i true true - e i true false - (e i false true - e i false false) =
    corner (g.slotScore p t u n i (g.actualKey p)) -
      corner (g.slotScore p t u n i (g.idealKey p))
  unfold corner e
  ring

abbrev plan (p : g.Fixed) (t : g.Sample) (hd : 0 < g.N g.z → 0 < g.D g.z)
    (i : Wide.Slot (g.q g.z)) :=
  pickLayer (g.player i) g.z (g.coins p) (g.label p) (g.old t) hd

theorem keyChange_contact (p : g.Fixed) (t : g.Sample) (u : g.Fresh)
    (j : Fin (g.D g.z)) (v : Fin (g.N g.z))
    (hd : 0 < g.N g.z → 0 < g.D g.z)
    (single : ∀ w, ((g.source t).old w).1 = ((g.source t).old v).1 → w = v)
    (h : g.keyChange p t u (j.val * g.N g.z + v.val) ≠ 0) :
    let n := j.val * g.N g.z + v.val
    let c := g.table p t u n
    ∃ i y a b w, (y = g.actualKey p ∨ y = g.idealKey p) ∧
      corner (g.slotScore p t u n i y) ≠ 0 ∧
      g.plan p t hd i v = j ∧ c a b j v ≠ c (!a) b j v ∧
      (g.plan p t hd i w).val + 1 = g.D g.z ∧
      c a b (g.plan p t hd i w) w ≠ c a (!b) (g.plan p t hd i w) w ∧
      (j.val + 1 < g.D g.z → w ≠ v) := by
  intro n c
  rw [g.keyChange_eq] at h
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero h
  have hy : ∃ y, (y = g.actualKey p ∨ y = g.idealKey p) ∧
      corner (g.slotScore p t u n i y) ≠ 0 := by
    by_cases hu : corner (g.slotScore p t u n i (g.actualKey p)) = 0
    · refine ⟨g.idealKey p,Or.inr rfl,fun hv => hi ?_⟩
      change corner (g.slotScore p t u n i (g.actualKey p)) -
        corner (g.slotScore p t u n i (g.idealKey p)) = 0
      rw [hu,hv,sub_self]
    exact ⟨g.actualKey p,Or.inl rfl,hu⟩
  obtain ⟨y,hchoice,hc⟩ := hy
  obtain ⟨a,b,w,hits⟩ := touches_both (g.player i) g.z (g.coins p) (g.label p) (g.old t)
    (g.root p) (g.focus t) y hd
    (grid_current (g.source t) (g.keys u) (g.secret p.1) (g.secret p.2.2.1)
      (g.S.fill g.z) (g.W.ct g.z) j v single)
    (grid_last _ _ _ _ _ _ _) hc
  exact ⟨i,y,a,b,w,hchoice,hc,hits⟩

theorem keyChange_sum (p : g.Fixed) (t : Fin (g.D g.z) → g.Sample)
    (u : Fin (g.D g.z) → g.Fresh) (v : Fin (g.N g.z)) (o : Word)
    (hd : 0 < g.N g.z → 0 < g.D g.z)
    (hold : ∀ j, g.old (t j) = o)
    (single : ∀ j w, ((g.source (t j)).old w).1 = ((g.source (t j)).old v).1 → w = v) :
    (∑ j, |g.keyChange p (t j) (u j) (j.val * g.N g.z + v.val)|) ≤
      ((g.q g.z + 1 : ℕ) : ℝ) * 4 := by
  let pieceAt (i : Wide.Slot (g.q g.z)) (j : Fin (g.D g.z)) :=
    g.slotChange p (t j) (u j) (j.val * g.N g.z + v.val) i
  have each (i : Wide.Slot (g.q g.z)) : ∑ j, |pieceAt i j| ≤ 4 := by
    simp only [pieceAt,slotChange,hold]
    exact piece_sum (g.player i) g.z (g.coins p) (g.label p) o (g.root p)
      (g.actualKey p) (g.idealKey p) hd v (fun j => g.focus (t j))
      (fun j => g.table p (t j) (u j) (j.val * g.N g.z + v.val))
      (fun j => grid_current _ _ _ _ _ _ j v (single j))
  calc
    _ ≤ ∑ j, ∑ i, |pieceAt i j| := by
      refine sum_le_sum fun j _ => ?_
      rw [g.keyChange_eq]
      exact abs_sum_le_sum_abs _ _
    _ = ∑ i, ∑ j, |pieceAt i j| := sum_comm
    _ ≤ ∑ _ : Wide.Slot (g.q g.z), (4:ℝ) := sum_le_sum fun i _ => each i
    _ = _ := by simp [Wide.Slot]

theorem packetScore_abs (p : g.Fixed) (r : Packet (P g.z) (g.D g.z) (g.N g.z)) :
    |g.packetScore p r| ≤ ((g.q g.z + 1 : ℕ) : ℝ) := by
  have one (b : Bool × Bool) : |Indexed.diff b| ≤ 1 := by
    rcases b with ⟨a,c⟩
    cases a <;> cases c <;> norm_num [Indexed.diff,Indexed.value]
  unfold packetScore
  dsimp only
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun i _ => one _)).trans ?_
  simp [Wide.Slot]

theorem signed_abs (p : g.Fixed) (t : g.Sample) :
    |g.signed p t| ≤ 2 * ((g.q g.z + 1 : ℕ) : ℝ) := by
  let a := row (g.source t) (g.secret p.1)
  let b := row (g.source t) (g.secret p.2.2.1)
  change |g.packetScore p a - g.packetScore p b| ≤ _
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (g.packetScore_abs p a) (g.packetScore_abs p b))

theorem weighted_sum (p : g.Fixed) (a : g.Sample) (t : Fin (g.D g.z) → g.Sample)
    (u : Fin (g.D g.z) → g.Fresh) (v : Fin (g.N g.z)) (o : Word)
    (hd : 0 < g.N g.z → 0 < g.D g.z)
    (hold : ∀ j, g.old (t j) = o)
    (single : ∀ j w, ((g.source (t j)).old w).1 = ((g.source (t j)).old v).1 → w = v) :
    (∑ j, |g.signed p a * g.keyChange p (t j) (u j) (j.val * g.N g.z + v.val)|) ≤
      8 * ((g.q g.z + 1 : ℕ) : ℝ)^2 := by
  simp only [abs_mul,← mul_sum]
  refine (mul_le_mul (g.signed_abs p a) (g.keyChange_sum p t u v o hd hold single)
    (sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end Run

section Plug
variable {P : Suite} {D N : ℕ}

def plug (s : Source P D N) (u : Fin D → Fin N → P.DK) (m pad : P.SK)
    (n : ℕ) (ct : P.CT) : Packet P D N where
  old := s.old
  focus j := (s.focus j).1
  cells l w := if number s l w = n then ct else (update s u m pad n false).cells l w

theorem plug_actual (s : Source P D N) (u : Fin D → Fin N → P.DK)
    (m pad : P.SK) (j : Fin D) (v : Fin N) :
    let n := j.val*N+v.val
    plug s u m pad n
      (P.enc (P.share (s.old v).1 (s.focus j).2) (birth s m j) (s.coin j (s.old v).1)) =
      update s u m pad n false := by
  intro n
  unfold plug update
  congr 1
  funext l w
  split
  · rename_i h
    obtain ⟨rfl,_,ha⟩ := one_address (j := j) (v := v) (l := l) (w := w) s h
    simp [h,ha]
  rfl

theorem plug_uniform (s : Source P D N) (u : Fin D → Fin N → P.DK)
    (m pad : P.SK) (j : Fin D) (v : Fin N) :
    let n := j.val*N+v.val
    plug s u m pad n (P.enc (u j v) (birth s m j) (s.coin j (s.old v).1)) =
      update s u m pad n true := by
  intro n
  unfold plug update
  congr 1
  funext l w
  split
  · rename_i h
    obtain ⟨rfl,hv,ha⟩ := one_address (j := j) (v := v) (l := l) (w := w) s h
    simp [h,hv,ha]
  rename_i h
  exact not_not.mp fun bad => h (change_key s u m pad n false l w bad)

theorem plug_pad (s : Source P D N) (u : Fin D → Fin N → P.DK)
    (m pad : P.SK) (j : Fin D) (v : Fin N) :
    let n := j.val*N+v.val
    plug s u m pad n (P.enc (u j v) pad (s.coin j (s.old v).1)) =
      update s u m pad (n+1) false := by
  intro n
  unfold plug update
  congr 1
  funext l w
  split
  · rename_i h
    obtain ⟨rfl,hv,ha⟩ := one_address (j := j) (v := v) (l := l) (w := w) s h
    simp [h,hv,ha]
  rename_i h
  exact (not_not.mp fun bad => h (change_key s u m pad n false l w bad)).trans
    (not_not.mp fun bad => h (one_cipher s u m pad n l w bad))

theorem plug_nonrep (s : Source P D N) (u : Fin D → Fin N → P.DK)
    (m pad : P.SK) (j : Fin D) (v : Fin N) (ct : P.CT)
    (h : Record.first (Record.pubs s.old) v ≠ v) :
    let n := j.val*N+v.val
    plug s u m pad n ct = update s u m pad n false := by
  intro n
  unfold plug update
  congr 1
  funext l w
  split
  · rename_i hn
    obtain ⟨_,hv,ha⟩ := one_address (j := j) (v := v) (l := l) (w := w) s hn
    exact (h (((Record.first_iff (Record.pubs s.old) w v).mpr ha).symm.trans hv)).elim
  rfl

end Plug

#print axioms Run.diagonal_bound
#print axioms Run.pressure_eq
#print axioms Run.keyChange_contact
#print axioms Run.weighted_sum
#print axioms plug_actual
#print axioms plug_uniform
#print axioms plug_pad
#print axioms plug_nonrep

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired
