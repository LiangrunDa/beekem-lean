module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceFixed

@[expose] public section

namespace BeeKEMVariants.Dynamic.Space

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {Q M n : ℕ} {P S W A : Type} (tr : Stage.Trace Q M P S W A)

open Maintained
variable {g : Variants.C1.History (Fin M)} {s : View} {z : Site M} {x y : Fin M}
  {f : ℕ → ℕ} {ids : Finset (Fin M)} {m : ℕ}

def grantTo : Variants.C1.Event (Fin M) → Fin M
  | .grant _ u => u
  | a => a.author

def invitees (g : Variants.C1.History (Fin M)) (x : Fin M) :=
  ((g.inbox x).filter fun i ↦ (g.event i).author = x ∧
    Policy.invited (grantTo (g.event i)) (g.event i)).image
    fun i ↦ grantTo (g.event i)

theorem invites_le : (invitees g x).card ≤ (g.inbox x).card :=
  Finset.card_image_le.trans (Finset.card_le_card (Finset.filter_subset _ _))

structure Extra (ids grants : Finset (Fin M)) where
  first : Bool
  pending : Bool
  joins : ↥ids → ℕ
  last : ↥grants → Option Permit.Stamp

variable {grants : Finset (Fin M)}

def extra (c : Permit.Home (Fin M)) (ids grants : Finset (Fin M)) : Extra ids grants :=
  ⟨c.first,c.pending,fun u ↦ (c.tally.get u.val).joins,fun u ↦ c.last u.val⟩

def Extra.home (b : Extra ids grants) (src : CatchUp.Source M) : Permit.Home (Fin M) :=
  ⟨b.first,b.pending,⟨src.index.n,fun u ↦
    ⟨if h : u ∈ ids then b.joins ⟨u,h⟩ else 0,src.count u⟩⟩,
    fun u ↦ if h : u ∈ grants then b.last ⟨u,h⟩ else none⟩

variable {c : Permit.Home (Fin M)} {owner : Option (Fin M)}

theorem miss_grant (ok : Permit.Fits owner g x c) (absent : y ∉ invitees g x) :
    c.last y = none := by
  have last := ok.last y
  cases eq : c.last y with
  | none => rfl
  | some t =>
    rw [eq,Permit.Last] at last
    obtain ⟨i,hi,hit,_⟩ := last
    have mine := g.mine i hi
    rw [hit,Event.author] at mine
    exact False.elim (absent (Finset.mem_image.mpr
      ⟨i,Finset.mem_filter.mpr ⟨mine,by simp [hit,Event.author,Policy.invited,grantTo]⟩,by rw [hit]; rfl⟩))

theorem miss_join (ok : Permit.Fits owner g x c) (absent : y ∉ persons g (g.inbox x)) :
    (c.tally.get y).joins = 0 := by
  rw [ok.tally]
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  obtain ⟨mem,hit⟩ := Finset.mem_filter.mp hi
  exact absent (Finset.mem_union_left _ (Finset.mem_image.mpr
    ⟨i,mem,by rw [Policy.joined_iff.mp hit]; rfl⟩))

theorem shared_count (ok : Permit.Fits owner g x c) (good : Good z g (g.inbox x) x f) :
    c.tally.size = z.source.index.n ∧
    ∀ u, (c.tally.get u).drops = z.source.count u := by
  rw [ok.tally,good.index.count,good.count]
  refine ⟨rfl,fun u ↦ ?_⟩
  dsimp only [Permit.totals,Permit.count,HotRoster.drops,Threshold.removals]
  apply congrArg Finset.card
  exact Finset.filter_congr fun _ _ ↦ Policy.removed_iff.trans Boundary.target_eq.symm

theorem home_exact (ok : Permit.Fits owner g x c) (good : Good z g (g.inbox x) x f) :
    (extra c (persons g (g.inbox x)) (invitees g x)).home z.source = c := by
  obtain ⟨size,counts⟩ := shared_count ok good
  have vals : (fun u ↦ Permit.Count.mk
      (if _ : u ∈ persons g (g.inbox x) then (c.tally.get u).joins else 0)
      (z.source.count u)) = c.tally.get := by
    funext u
    rw [← counts u]
    by_cases h : u ∈ persons g (g.inbox x)
    · rw [dite_eq_left h]
    rw [dite_eq_right h,← miss_join ok h]
  have ls : (fun u ↦ if _ : u ∈ invitees g x then c.last u else none) = c.last := by
    funext u
    by_cases h : u ∈ invitees g x
    · rw [dite_eq_left h]
    rw [dite_eq_right h,miss_grant ok h]
  simp only [extra,Extra.home,← size,vals,ls]

end BeeKEMVariants.Dynamic.Space
