module

public import Proofs.BeeKEM.Security.SelectLevelsReceiptMachine

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Receipt

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

open Instant (Exact Strict PrivateTips)
open Collect (Bag)

variable {p : Instant.Rule U} {C : Actor U (Packet U P n) σ}
    {l : Bag P} {st : Stage U P n σ}

def Valid (C : Actor U (Packet U P n) σ) (q : Nat) (st : Stage U P n σ) :=
  ∃ i, C.Reached i st.2.1 ∧ i + st.1 = q ∧
    ∀ x y, st.2.2 = some (x,y) → ∃ r, (C.move st.2.1).value = .inr r

theorem done {s : σ} {r : Request U} (h : C.Reached d s) (left : d + (j+1) = q)
    (go : (C.move s).value = .inr r) (z : Packet U P n) :
    Valid C q (respond C s j z).value :=
  ⟨d+1,.after h go z,by change d+1+j = q; omega,fun _ _ eq ↦ nomatch eq⟩

theorem valid_step (ok : Valid C q st) (z : Response U P n) :
    Valid C q (advance p C st z).value := by
  rcases st with ⟨_|j,s,_|⟨x,y⟩⟩
  · exact ok
  · exact ok
  · obtain ⟨i,h,left,rest⟩ := ok
    rw [advance]
    cases go : (C.move s).value with
    | inl => exact ⟨i,h,left,rest⟩
    | inr r =>
      dsimp only
      cases Instant.pending p (clean r) z with
      | none => exact done h left go (z,[])
      | some t => exact ⟨i,h,left,fun _ _ _ ↦ ⟨_,go⟩⟩
  · obtain ⟨_,h,left,rest⟩ := ok
    obtain ⟨r,go⟩ := rest x y rfl
    exact done h left go (y,Collect.learn [] z)

theorem valid (seen : (machine p C q l).Reached d st) : Valid C q st := by
  induction seen with
  | start y => exact ⟨0,.start (y,l.reverse),Nat.zero_add q,fun _ _ h ↦ nomatch h⟩
  | after _ _ z ih => exact valid_step ih z

theorem advance_cost (old : C.Within q u) (ok : Valid C q st) (z : Response U P n) :
    (advance p C st z).steps ≤ u := by
  obtain ⟨i,h,left,rest⟩ := ok
  rcases st with ⟨_|j,s,_|⟨x,y⟩⟩
  · exact Nat.zero_le _
  · exact Nat.zero_le _
  · dsimp only at left
    rw [advance]
    cases go : (C.move s).value with
    | inl => exact Nat.zero_le _
    | inr r =>
      dsimp only
      cases Instant.pending p (clean r) z with
      | none => exact old.resume i s r h (by omega) go (z,[])
      | some => exact Nat.zero_le _
  · obtain ⟨r,go⟩ := rest x y rfl
    dsimp only at left
    exact old.resume i s r h (by omega) go (y,Collect.learn [] z)

def price (L u : Nat) := u+u+Cost.scanBound L 2+40

theorem price_poly {L u : Nat → Nat} (hL : PolyBound L) (hu : PolyBound u) :
    PolyBound (fun z ↦ price (L z) (u z)) :=
  ((hu.add hu).add (Cost.scan_poly hL (PolyBound.const 2))).add (PolyBound.const 40)

theorem priced (old : C.Within q u) (size : l.length ≤ v) :
    (machine p C q l).Within (2*q) (price v u) := by
  constructor
  · intro y
    have h := old.boot (y,l.reverse)
    have lim := Cost.scan_mono size (le_rfl : 2 ≤ 2)
    simp only [machine,price]
    omega
  · intro i s path _
    obtain ⟨j,h,left,_⟩ := valid path
    have lim := old.move j _ h (by omega)
    simp only [machine,price]
    omega
  intro i s r path _ _ z
  have adv := advance_cost (p := p) old (valid path) z
  obtain ⟨j,h,left,_⟩ := valid path
  have lim := old.move j _ h (by omega)
  simp only [machine,price]
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Receipt
