module

public import Proofs.BeeKEM.Security.CommonPackLabelFit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

variable {α β γ : Type} {m q B k n : Nat} {S : Labeling α m q B}

inductive Location (m q B : Nat) where
  | initial (i : Fin B) (u : User m)
  | row (i : Fin B) (s : Slot q) (xs : List (Query (User m)))

variable {l : Location m q B}

def Marked (S : Labeling α m q B) : Location m q B → Prop
  | .initial i u => S.Initial i u
  | .row i s xs => S.Demand i s xs

inductive Age (S : Labeling α m q B) : Location m q B → Nat → Prop
  | initial (a : α) (x : User m) (z : View) (leak : Query.compromise x z ∈ (S.trace a).log) :
      Age S (.initial (S.group a) x)
        (Scan.later (S.trace a).log z x (Scan.lastAdd (S.trace a).log z x))
  | row (a : α) (x : User m) (z : View) (s : Slot q)
      (leak : Query.compromise x z ∈ (S.trace a).log) (seen : s.val+1 ∈ z)
      (up : Query.update x (s.val+1) ∈ (S.trace a).log) :
      Age S (.row (S.group a) s (S.view a s))
        (Scan.issuedAfter (S.trace a).log z x (s.val+1))

theorem clear_iff_age :
    S.Clear k ↔ ∀ l, S.Marked l → ∀ n, S.Age l n → k ≤ n := by
  constructor
  · intro clear loc bit d age
    cases age with
    | initial a x z leak => exact (clear a x z leak).1 ((S.user_iff a x).mpr bit)
    | row a x z j leak seen up =>
      exact (clear a x z leak).2 j ((S.row_iff a j).mpr bit) seen up
  intro paid a x z leak
  exact ⟨fun on ↦ paid (.initial (S.group a) x) ((S.user_iff a x).mp on) _ (.initial a x z leak),
    fun j on seen up ↦ paid (.row (S.group a) j (S.view a j)) ((S.row_iff a j).mp on) _ (.row a x z j leak seen up)⟩

theorem Marked.of_sample {f : β → α} (must : (S.sample f).Marked l) : S.Marked l := by
  cases l with
  | row => exact Demand.of_sample must
  | initial =>
    obtain ⟨b,rfl,j,need,edge⟩ := must
    exact ⟨f b,rfl,j,need.of_sample,edge⟩

theorem Marked.enlarge {f : β → α} {g : γ → α} (must : (S.sample f).Marked l)
    (sub : ∀ b, ∃ c, g c = f b) : (S.sample g).Marked l := by
  choose r eq using sub
  apply Marked.of_sample (f := r)
  change (S.sample (g ∘ r)).Marked l
  rw [show g ∘ r = f from funext eq]
  exact must

theorem Age.enlarge {f : β → α} {g : γ → α} (a : (S.sample f).Age l n)
    (sub : ∀ b, ∃ c, g c = f b) : (S.sample g).Age l n := by
  cases a with
  | initial b x z leak =>
    obtain ⟨c,eq⟩ := sub b
    have same : (S.sample g).trace c = (S.sample f).trace b := congrArg S.trace eq
    simpa only [same,show (S.sample g).group c = (S.sample f).group b from congrArg S.group eq]
      using Age.initial (S := S.sample g) c x z (by rw [same]; exact leak)
  | row b x z j leak seen up =>
    obtain ⟨c,eq⟩ := sub b
    have same : (S.sample g).trace c = (S.sample f).trace b := congrArg S.trace eq
    have v : (S.sample g).view c j = (S.sample f).view b j := congrArg (fun a ↦ S.view a j) eq
    simpa only [same,v,show (S.sample g).group c = (S.sample f).group b from congrArg S.group eq]
      using Age.row (S := S.sample g) c x z j (by rw [same]; exact leak) seen
        (by rw [same]; exact up)

structure Represents (S : Labeling α m q B) (f : β → α) : Prop where
  marked : ∀ l, S.Marked l → (S.sample f).Marked l
  age : ∀ l, S.Marked l → ∀ n, S.Age l n → ∃ d ≤ n, (S.sample f).Age l d

variable {f : β → α}

theorem Represents.smallest (rep : S.Represents f) : (S.sample f).smallest = S.smallest := by
  classical
  have iff (l : Location m q B) : (S.sample f).Marked l ↔ S.Marked l :=
    ⟨Marked.of_sample,rep.marked l⟩
  refine congrArg₂ Online.mk ?_ ?_
  · funext a x
    rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
    exact iff (.initial a x)
  funext a j ys
  rw [Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  exact iff (.row a j ys)

theorem Represents.clear (rep : S.Represents f) : (S.sample f).Clear k ↔ S.Clear k := by
  refine ⟨fun ok ↦ clear_iff_age.mpr ?_,fun ok ↦ ok.sample f⟩
  intro l bit n age
  obtain ⟨d,le,age'⟩ := rep.age l bit n age
  exact (clear_iff_age.mp ok l (rep.marked l bit) d age').trans le

theorem Represents.check {f : Fin n → α} (rep : S.Represents f) :
    (S.sample f).check k = true ↔ ∃ D, S.Covers D k :=
  ((S.sample f).check_iff k).trans (rep.clear.trans clear_iff)

theorem Represents.covers {f : Fin n → α} (rep : S.Represents f)
    (checked : (S.sample f).check k = true) : S.Covers (S.sample f).train.online k := by
  rw [train_eq,rep.smallest]
  exact (rep.clear.mp (((S.sample f).check_iff k).mp checked)).covers

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
