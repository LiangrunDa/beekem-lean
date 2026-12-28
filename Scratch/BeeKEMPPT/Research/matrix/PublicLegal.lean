import Scratch.BeeKEMPPT.Research.matrix.PublicFrame

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Public

open IdealSecret Live Live.Wide Live.Wide.Select PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Record.Machine (tapeLength)
open Lottery.AddressSampler (rank)
open scoped BigOperators NNReal Classical

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 1000000

variable {P : ℕ → Suite} {bits m q r D N L : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {σ : Type} {s : σ ↪ Word} {A : Indexed.Family σ}

variable (g : Run P bits σ)

abbrev Extra := Bits (g.slots * bits g.z)

def prepare (t : g.Sample) (j : Fin (g.D g.z)) (v : Fin (g.N g.z))
    (a b : (P g.z).PK) :=
  g.prepared (g.unpack t).1 (g.unpack t).2.1 (g.unpack t).2.2 j v a b

abbrev legal (t : g.Sample) (u : Extra g) (j : Fin (g.D g.z)) (v : Fin (g.N g.z))
    (a b : (P g.z).PK) (x : (P g.z).SK) (k : (P g.z).DK) : Frame :=
  ⟨g.z, g.D g.z, g.N g.z, (g.S.pairs g.z).length, (g.S.coins g.z).length, bits g.z,
   j.val, v.val, message g.S g.z (g.S.fill g.z), g.W.pk g.z a, g.W.pk g.z b,
   List.ofFn (g.S.key g.z k), message g.S g.z x, List.ofFn t, List.ofFn u⟩

abbrev expanded (u : Extra g) := uniform (g.D g.z) (g.N g.z) (bits g.z) u

section Values
variable (p : Inputs g.S g.W m q r) (t : g.Sample) (u : Extra g)
    (j : Fin (g.D g.z)) (v : Fin (g.N g.z)) (a b : (P g.z).PK)
    (x : (P g.z).SK) (k : (P g.z).DK)

local notation "f" => legal g t u j v a b x k
local notation "s₀" => prepare g t j v a b

theorem prior_value (w : Fin (g.N g.z)) :
    (f).prior p.program w.val =
      (g.W.pk g.z (g.pairAt ((g.unpack t).1 w)).1,message g.S g.z (g.secret ((g.unpack t).1 w))) :=
  Record.Machine.old_value p g.z (g.D g.z) (g.N g.z) w t

theorem prev_value (w : Fin (g.N g.z)) :
    (f).prev p.program w.val =
      (g.W.pk g.z ((s₀).old w).1,message g.S g.z ((s₀).old w).2) := by
  rw [Frame.prev,prior_value g p t u j v a b x k w]
  by_cases h : w = v
  · subst w
    simp [prepare,Run.prepared,Record.make]
  · have ne : w.val ≠ (f).v := fun he ↦ h (Fin.ext he)
    rw [ite_eq_right ne]
    simp only [prepare,Run.prepared,Record.make,Function.update_of_ne h]
    rfl

theorem main_value (l : Fin (g.D g.z)) :
    (f).main p.program l.val =
      (g.W.pk g.z ((s₀).focus l).1,message g.S g.z ((s₀).focus l).2) := by
  rw [Frame.main]
  by_cases h : l = j
  · subst l
    simp [prepare,Run.prepared,Record.make]
  · have ne : l.val ≠ (f).j := fun he ↦ h (Fin.ext he)
    rw [ite_eq_right ne]
    simp only [prepare,Run.prepared,Record.make,Function.update_of_ne h]
    exact Record.Machine.fresh_value p g.z (g.D g.z) (g.N g.z) l t

theorem fallback_value :
    (f).fallback p.program = message g.S g.z (g.proxy (g.unpack t).1 a) := by
  let found := fun w ↦ decide (((f).prior p.program w).1 = (f).a)
  let hits := univ.filter (fun w ↦ (g.pairAt ((g.unpack t).1 w)).1 = a)
  have hf (w : Fin (g.N g.z)) : found w.val = true ↔ w ∈ hits := by
    dsimp only [found]
    rw [prior_value g p t u j v a b x k w]
    simp only [decide_eq_true_eq,(g.W.pk g.z).injective.eq_iff,hits,mem_filter,mem_univ,
      true_and]
  let result := ((List.range (g.N g.z)).find? found).getD (g.N g.z)
  change (if result < g.N g.z then ((f).prior p.program result).2 else (f).pad) = _
  unfold Run.proxy
  dsimp only
  by_cases he : hits.Nonempty
  · let i := hits.min' he
    have hh : (List.range (g.N g.z)).find? found = some i.val := by
      refine List.find?_range_eq_some.mpr
        ⟨(hf i).mpr (hits.min'_mem he), List.mem_range.mpr i.isLt, ?_⟩
      intro y hy
      let w : Fin (g.N g.z) := ⟨y,hy.trans i.isLt⟩
      have hne : found w.val ≠ true :=
        fun hw ↦ (not_le.mpr hy) (Fin.le_def.mp (hits.min'_le w ((hf w).mp hw)))
      simpa using hne
    have hh' : result = i.val := by simp only [result,hh,Option.getD_some]
    rw [hh',ite_eq_left i.isLt,prior_value g p t u j v a b x k i,dite_eq_left he]
  · have hh : (List.range (g.N g.z)).find? found = none := by
      refine List.find?_eq_none.mpr ?_
      intro y hy
      let w : Fin (g.N g.z) := ⟨y,List.mem_range.mp hy⟩
      exact fun hw ↦ he ⟨w,(hf w).mp hw⟩
    have hh' : result = g.N g.z := by simp only [result,hh,Option.getD_none]
    rw [hh',ite_eq_right (lt_irrefl _),dite_eq_right he]

theorem address_value (w : Fin (g.N g.z)) :
    (f).address p.program w.val = (Record.first (Record.pubs (s₀).old) w).val := by
  let key := fun i ↦ ((f).prev p.program i).1
  have hh := Record.Machine.scan (g.W.pk g.z) (Record.pubs (s₀).old) key w
    (fun i ↦ congrArg Prod.fst (prev_value g p t u j v a b x k i))
  exact congrArg (fun o ↦ o.getD w.val) hh

theorem birth_value (l : Fin (g.D g.z)) :
    (f).birthWord p.program l.val = message g.S g.z (birth s₀ x l) := by
  unfold Frame.birthWord birth
  dsimp only [legal]
  by_cases he : l.val+1 < g.D g.z
  · rw [ite_eq_left he,dite_eq_left he]
    exact congrArg Prod.snd (main_value g p t u j v a b x k ⟨l.val+1,he⟩)
  rw [ite_eq_right he,dite_eq_right he]

theorem coin_value (l : Fin (g.D g.z)) (w : Fin (g.N g.z)) :
    let i := Record.first (Record.pubs (s₀).old) w
    g.coinsAt ((g.unpack t).2.2 (l,i)) = (s₀).coin l ((s₀).old w).1 :=
  congrArg g.coinsAt (Record.pick_old (Record.pubs (s₀).old) (g.unpack t).2.2 l w).symm

theorem fill_value (l : Fin (g.D g.z)) (w : Fin (g.N g.z)) :
    (f).fill p.program l.val w.val = g.W.ct g.z
      (exposed s₀ (g.keys (expanded g u)) x (g.S.fill g.z) j v k l w) := by
  let i := Record.first (Record.pubs (s₀).old) w
  have hcoin := coin_value g t j v a b l w
  have hd : Record.Machine.draw (f).d (f).n (f).l (f).c l.val i.val (f).t =
      List.ofFn ((g.unpack t).2.2 (l,i)) := Record.Machine.draw_value t l i
  have hu : keyRead (f).n (f).h l.val i.val (f).u =
      List.ofFn (expanded g u l i) := keyRead_uniform _ _ _ _ _ _
  dsimp (config := {instances := true}) only [Frame.fill,exposed,number]
  rw [address_value g p t u j v a b x k w,hd,hu,prev_value g p t u j v a b x k w,
    main_value g p t u j v a b x k l,birth_value g p t u j v a b x k l]
  simp (config := {instances := true}) only [← Fin.ext_iff,← hcoin,Run.keys,Run.coinsAt,i]
  split_ifs <;> simp only [p.good.share g.z,Setup.enc,p.good.encrypt g.z,Equiv.symm_apply_apply]

theorem pack_value :
    (f).pack p.program = Record.Machine.write g.S g.W g.z
      (supplied s₀ (g.keys (expanded g u)) x (g.S.fill g.z) j v
        (g.proxy (g.unpack t).1 a) k) := by
  dsimp only [Frame.pack,Record.Machine.write,publicCode,cipherCode]
  refine congrArg₂ pair (congrArg₂ pair (tab_eq fun w ↦ ?_) (tab_eq fun l ↦ ?_))
    (tab_eq fun l ↦ tab_eq fun w ↦ fill_value g p t u j v a b x k l w)
  · rw [prev_value g p t u j v a b x k w,fallback_value g p t u j v a b x k]
    simp only [pairCode,supplied,Fin.ext_iff,apply_ite (message g.S g.z)]
  · exact congrArg Prod.fst (main_value g p t u j v a b x k l)

end Values

#print axioms pack_value

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialTrace.Paired.Public
