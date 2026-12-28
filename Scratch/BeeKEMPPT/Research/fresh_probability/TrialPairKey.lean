import Scratch.BeeKEMPPT.Research.fresh_probability.TrialPairCPA

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open scoped BigOperators Classical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 720000

section Missing
variable {P : Suite} {D N : ℕ}

def mask (s : Source P D N) (j : Fin D) (v : Fin N) (d : P.SK) : Source P D N where
  old w := ((s.old w).1, if w = v then d else (s.old w).2)
  focus l := ((s.focus l).1, if l = j then d else (s.focus l).2)
  coin := s.coin

theorem mask_number (s : Source P D N) (j : Fin D) (v : Fin N) (d : P.SK)
    (l : Fin D) (w : Fin N) : number (mask s j v d) l w = number s l w := rfl

theorem mask_birth (s : Source P D N) (j : Fin D) (v : Fin N) (d m : P.SK)
    (l : Fin D) (h : j.val ≤ l.val) : birth (mask s j v d) m l = birth s m l := by
  unfold birth mask
  split
  · rename_i hl
    have ne : (⟨l.val+1,hl⟩ : Fin D) ≠ j := fun eq =>
      (Nat.lt_of_le_of_lt h (Nat.lt_succ_self _)).ne' (congrArg Fin.val eq)
    exact ite_eq_right ne
  rfl

def exposed (s : Source P D N) (u : Fin D → Fin N → P.DK) (m pad : P.SK)
    (j : Fin D) (v : Fin N) (candidate : P.DK) (l : Fin D) (w : Fin N) : P.CT :=
  let r := number s l w
  let n := j.val*N+v.val
  let a := (s.old w).1
  let k := if r = n then candidate else if r < n then u l (Record.first (Record.pubs s.old) w)
    else if l = j then P.share (s.focus l).1 (s.old w).2 else P.share a (s.focus l).2
  P.enc k (if r < n then pad else birth s m l) (s.coin l a)

theorem exposed_eq (s : Source P D N) (u : Fin D → Fin N → P.DK) (m pad : P.SK)
    (j : Fin D) (v : Fin N) (candidate : P.DK)
    (hsym : ∀ l w, P.share (s.old w).1 (s.focus l).2 = P.share (s.focus l).1 (s.old w).2) :
    exposed (mask s j v pad) u m pad j v candidate =
      (plug s u m pad (j.val*N+v.val)
        (P.enc candidate (birth s m j) (s.coin j (s.old v).1))).cells := by
  funext l w
  simp only [exposed,plug,update,Bool.false_eq_true,and_false,or_false]
  by_cases hn : number s l w = j.val*N+v.val
  · obtain ⟨rfl,_,ha⟩ := one_address (j := j) (v := v) (l := l) (w := w) s hn
    have hn' : number (mask s l v pad) l w = l.val*N+v.val := hn
    simp only [hn',hn,lt_self_iff_false,↓reduceIte,mask_birth _ _ _ _ _ _ le_rfl]
    simp only [mask,ha]
  have hn' : number (mask s j v pad) l w ≠ j.val*N+v.val := hn
  simp only [hn,hn',↓reduceIte]
  by_cases hl : number s l w < j.val*N+v.val
  · have hl' : number (mask s j v pad) l w < j.val*N+v.val := hl
    simp only [hl,hl',↓reduceIte]
    rfl
  have hl' : ¬number (mask s j v pad) l w < j.val*N+v.val := hl
  simp only [hl,hl',↓reduceIte]
  have order : j.val ≤ l.val := by
    by_contra! alt
    have hmul := Nat.mul_le_mul_right N (show l.val+1 ≤ j.val from alt)
    rw [Nat.succ_mul] at hmul
    have hfirst := (Record.first (Record.pubs s.old) w).isLt
    unfold number at hl
    omega
  rw [mask_birth _ _ _ _ _ _ order]
  by_cases h : l = j
  · subst l
    have hw : w ≠ v := by
      rintro rfl
      have hf : (Record.first (Record.pubs s.old) w).val ≤ w.val := Record.first_le _ rfl
      unfold number at hn hl
      omega
    simp [mask,hw,hsym]
  simp [mask,h]

def supplied (s : Source P D N) (u : Fin D → Fin N → P.DK) (m pad : P.SK)
    (j : Fin D) (v : Fin N) (r : P.SK) (candidate : P.DK) : Packet P D N where
  old w := ((s.old w).1, if w = v then r else (s.old w).2)
  focus l := (s.focus l).1
  cells := exposed s u m pad j v candidate

theorem supplied_eq (s : Source P D N) (u : Fin D → Fin N → P.DK) (m pad : P.SK)
    (j : Fin D) (v : Fin N) (candidate : P.DK)
    (hsym : ∀ l w, P.share (s.old w).1 (s.focus l).2 = P.share (s.focus l).1 (s.old w).2) :
    supplied (mask s j v pad) u m pad j v (s.old v).2 candidate =
      plug s u m pad (j.val*N+v.val)
        (P.enc candidate (birth s m j) (s.coin j (s.old v).1)) := by
  unfold supplied
  rw [exposed_eq s u m pad j v candidate hsym]
  unfold plug
  congr 1
  funext w
  by_cases h : w = v
  · subst w
    simp [mask]
  simp [mask,h]

theorem supplied_off (s : Source P D N) {u u' : Fin D → Fin N → P.DK} (m pad : P.SK)
    (j : Fin D) (v : Fin N) (r : P.SK) (candidate : P.DK)
    (hu : ∀ l w, (l,w) ≠ (j,v) → u l w = u' l w) :
    supplied s u m pad j v r candidate = supplied s u' m pad j v r candidate := by
  unfold supplied
  congr 1
  funext l w
  by_cases h : number s l w = j.val*N+v.val
  · simp only [exposed,h,↓reduceIte]
  have ne : (l,Record.first (Record.pubs s.old) w) ≠ (j,v) := by
    rintro he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    exact h (by rw [number,h₁,h₂])
  simp only [exposed,hu _ _ ne]
end Missing

namespace Run
variable {P : ℕ → Suite} {bits : ℕ → ℕ} {σ : Type} (g : Run P bits σ)

theorem source_symm (t : g.Sample) (l : Fin (g.D g.z)) (w : Fin (g.N g.z)) :
    (P g.z).share ((g.source t).old w).1 ((g.source t).focus l).2 =
      (P g.z).share ((g.source t).focus l).1 ((g.source t).old w).2 := by
  let a := (g.unpack t).1 w
  let b := (g.unpack t).2.1 l
  change (P g.z).share (g.pairAt a).1 (g.pairAt b).2 =
    (P g.z).share (g.pairAt b).1 (g.pairAt a).2
  unfold pairAt
  rw [← g.S.pointwise g.z a,← g.S.pointwise g.z b,(g.S.K g.z).symmetry]

theorem old_same (t : g.Sample) (v w : Fin (g.N g.z))
    (h : ((g.source t).old v).1 = ((g.source t).old w).1) :
    ((g.source t).old v).2 = ((g.source t).old w).2 := by
  let a := (g.unpack t).1 v
  let b := (g.unpack t).1 w
  change (g.pairAt a).2 = (g.pairAt b).2
  change (g.pairAt a).1 = (g.pairAt b).1 at h
  unfold pairAt at h ⊢
  rw [← g.S.pointwise g.z a,← g.S.pointwise g.z b,h]

def readCandidate (p : g.Fixed) (s : Source (P g.z) (g.D g.z) (g.N g.z))
    (u : g.Fresh) (j : Fin (g.D g.z)) (v : Fin (g.N g.z))
    (r : (P g.z).SK) (k : (P g.z).DK) : ℝ :=
  let read := fun x => g.packetScore p (supplied s (g.keys u) (g.secret x)
    (g.S.fill g.z) j v r k)
  read p.1 - read p.2.2.1

def readAt (p : g.Fixed) (t : g.Sample) (u : g.Fresh)
    (j : Fin (g.D g.z)) (v : Fin (g.N g.z)) (k : (P g.z).DK) : ℝ :=
  g.readCandidate p (mask (g.source t) j v (g.S.fill g.z)) u j v ((g.source t).old v).2 k

abbrev shared (t : g.Sample) (j : Fin (g.D g.z)) (v : Fin (g.N g.z)) :=
  (P g.z).share ((g.source t).old v).1 ((g.source t).focus j).2

theorem key_identity (p : g.Fixed) (t : g.Sample) (u : g.Fresh)
    (j : Fin (g.D g.z)) (v : Fin (g.N g.z)) :
    g.keyChange p t u (j.val*g.N g.z+v.val) =
      g.readAt p t u j v (g.shared t j v) - g.readAt p t u j v (g.keys u j v) := by
  simp only [readAt,readCandidate,supplied_eq _ _ _ _ _ _ _ (g.source_symm t),shared,
    plug_actual,plug_uniform,keyChange,relative]

theorem readAt_off (p : g.Fixed) (t : g.Sample)
    (j : Fin (g.D g.z)) (v : Fin (g.N g.z)) (k : (P g.z).DK)
    {u u' : Record.Coins (g.D g.z) (g.N g.z) (bits g.z)}
    (hu : ∀ a, a ≠ (j,v) → u a = u' a) :
    g.readAt p t (g.curry u) j v k = g.readAt p t (g.curry u') j v k := by
  have good : ∀ l w, (l,w) ≠ (j,v) → g.keys (g.curry u) l w = g.keys (g.curry u') l w :=
    fun l w h => congrArg g.randomKey (hu (l,w) h)
  simp only [readAt,readCandidate,supplied_off _ _ _ _ _ _ _ good]

theorem fresh_candidate (p : g.Fixed) (t : g.Sample)
    (j : Fin (g.D g.z)) (v : Fin (g.N g.z)) :
    (𝔼 u, g.keyChange p t u (j.val*g.N g.z+v.val)) =
      𝔼 u, 𝔼 k, (g.readAt p t u j v (g.shared t j v) -
        g.readAt p t u j v (g.randomKey k)) := by
  simp only [g.key_identity p t _ j v,expect_sub_distrib,Fintype.expect_const]
  congr 1
  let F := fun u k => g.readAt p t (g.curry u) j v (g.randomKey k)
  calc
    _ = 𝔼 u, F u (u (j,v)) := (Fintype.expect_equiv g.curry _ _ fun _ => rfl).symm
    _ = 𝔼 u, 𝔼 k, F u k := fresh_slot (j,v) F fun _ _ h _ => g.readAt_off p t j v _ h
    _ = _ := Fintype.expect_equiv g.curry _ _ fun _ => rfl

abbrev Old := Tail (g.N g.z) (g.S.pairs g.z).length
abbrev Focus := Tail (g.D g.z) (g.S.pairs g.z).length
abbrev CoinTable := Record.Coins (g.D g.z) (g.N g.z) (g.S.coins g.z).length

def prepared (o : g.Old) (f : g.Focus) (t : g.CoinTable)
    (j : Fin (g.D g.z)) (v : Fin (g.N g.z)) (a b : (P g.z).PK) :
    Source (P g.z) (g.D g.z) (g.N g.z) :=
  Record.make g.coinsAt
    (Function.update (g.pairAt ∘ o) v (a,g.S.fill g.z))
    (Function.update (g.pairAt ∘ f) j (b,g.S.fill g.z)) t

theorem prepared_mask (o : g.Old) (f : g.Focus) (t : g.CoinTable)
    (j : Fin (g.D g.z)) (v : Fin (g.N g.z)) :
    g.prepared o f t j v (g.pairAt (o v)).1 (g.pairAt (f j)).1 =
      mask (Record.make g.coinsAt (g.pairAt ∘ o) (g.pairAt ∘ f) t) j v (g.S.fill g.z) := by
  have ho : Function.update (g.pairAt ∘ o) v ((g.pairAt (o v)).1,g.S.fill g.z) =
      fun w => ((g.pairAt (o w)).1, if w = v then g.S.fill g.z else (g.pairAt (o w)).2) := by
    funext w
    by_cases h : w = v <;> simp [h]
  have hf : Function.update (g.pairAt ∘ f) j ((g.pairAt (f j)).1,g.S.fill g.z) =
      fun l => ((g.pairAt (f l)).1, if l = j then g.S.fill g.z else (g.pairAt (f l)).2) := by
    funext l
    by_cases h : l = j <;> simp [h]
  rw [prepared,ho,hf]
  rfl

def observation (p : g.Fixed) (o : g.Old) (f : g.Focus) (t : g.CoinTable)
    (u : g.Fresh) (j : Fin (g.D g.z)) (v : Fin (g.N g.z))
    (a b : (P g.z).PK) (r : (P g.z).SK) (k : (P g.z).DK) :=
  g.readCandidate p (g.prepared o f t j v a b) u j v r k

def ordered (p : g.Fixed) (o : g.Old) (f : g.Focus) (t : g.CoinTable)
    (u : g.Fresh) (j : Fin (g.D g.z)) (v : Fin (g.N g.z))
    (a b : g.PairSeed) (k : Bits (bits g.z)) : ℝ :=
  let obs := g.observation p o f t u j v (g.pairAt a).1 (g.pairAt b).1 (g.secret a)
  obs ((P g.z).share (g.pairAt a).1 (g.secret b)) - obs (g.randomKey k)

end Run

#print axioms exposed_eq
#print axioms supplied_eq
#print axioms Run.old_same
#print axioms Run.key_identity
#print axioms Run.fresh_candidate
#print axioms Run.prepared_mask

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired
