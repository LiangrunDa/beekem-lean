module

public import Proofs.BeeKEM.Security.LiveWaveRoom

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wave.Room

variable {U : Type} {P : Suite} {m n k r : Nat}

def spare (m : Nat) := 2 ^ Nat.clog 2 (m+2) - (m+2)

theorem room (m : Nat) : m+2+spare m = 2 ^ Nat.clog 2 (m+2) :=
  Nat.add_sub_of_le (Nat.le_pow_clog (by decide) _)

def Allowed : Request U → Prop
  | .add .. => True
  | req => Wave.Allowed req

def charge : Request U → Nat
  | .add .. => 1
  | _ => 0

def Within (r : Nat) : Strategy U (Response U P n) → Prop
  | .stop _ => True
  | .ask req next => Allowed req ∧ charge req ≤ r ∧ ∀ y, Within (r - charge req) (next y)

def Policy (m : Nat) (tail : Tail U P n) : Prop := ∀ h, Within (spare m) (tail h)

theorem of_policy {tail : Tail U P n} (ok : Wave.Policy tail) (m : Nat) : Policy m tail := by
  suffices ∀ a : Strategy U (Response U P n), Admissible a → ∀ r, Within r a from
    fun h ↦ this _ (ok h) _
  intro a h
  induction a with
  | stop => exact fun _ ↦ trivial
  | ask req _ ih =>
    intro r
    refine ⟨?_, ?_, fun y ↦ ih y (h.2 y) _⟩
    · cases req with
      | add => trivial
      | _ => exact h.1
    · cases req with
      | add => exact False.elim h.1
      | _ => exact Nat.zero_le _

variable [DecidableEq U]

def cost : Option (Public.Group U P) → Request U → Nat
  | some g, .add a x =>
    if ((g.tree a).key a).isSome && ((g.tree a).key x).isNone then 1 else 0
  | _, _ => 0

def Limited (I : Public.Inputs U P) (k : Nat) (s : Public.State U P) (r : Nat) :
    Strategy U (Response U P n) → Prop
  | .stop _ => True
  | .ask req next => Allowed req ∧ cost s.1 req ≤ r ∧
      ∀ y, Limited I k (I.plain k s req).state (r - cost s.1 req) (next y)

def Active (m r : Nat) (s : Option (Public.Group U P)) : Prop :=
  ∃ g v, s = some g ∧ Ready v m r g

variable {I : Public.Inputs U P} {s : Public.State U P}
    {a : Strategy U (Response U P n)} {req : Request U}

theorem cost_le (s : Option (Public.Group U P)) (req : Request U) :
    cost s req ≤ charge req := by
  cases s <;> cases req <;> simp [cost, charge]
  split <;> decide

theorem Within.limited (h : Within r a) {b : Nat} (le : r ≤ b)
    (I : Public.Inputs U P) (k : Nat) (s : Public.State U P) : Limited I k s b a := by
  induction a generalizing r b s with
  | stop => trivial
  | ask req _ ih =>
    have bound := cost_le s.1 req
    exact ⟨h.1, bound.trans (h.2.1.trans le), fun y ↦ ih y (h.2.2 y)
      (by omega) _⟩

namespace Active

variable (h : Active m r s.1)
include h

theorem admits (ok : Allowed req) :
    Public.Admits (fun p ↦ p.tree.depth = Nat.clog 2 (m+2)) s.1 req := by
  obtain ⟨g, _, eq, ready⟩ := h
  rw [eq]
  cases req with
  | update u => exact fun _ ↦ ready.depth u
  | _ => first | contradiction | trivial

theorem step (ok : Allowed req) (enough : cost s.1 req ≤ r)
    (I : Public.Inputs U P) (k : Nat) :
    Active m (r - cost s.1 req) (I.plain k s req).state.1 := by
  obtain ⟨g, v, eq, ready⟩ := h
  cases req with
  | challenge | reveal =>
    exact ⟨g, v, eq, ready.mono (Nat.sub_le _ _)⟩
  | add u x =>
    change Active m _ (I.process k s.1 (.add u x)).state
    rw [eq, cost] at enough ⊢
    rw [Public.Inputs.process]
    split
    · rename_i allowed
      rw [ite_eq_left allowed] at enough
      exact ⟨_, v, rfl, ready.publish u (.add x (I.initial x))
        (by change 1 + (r - 1) ≤ r; omega)⟩
    · exact ⟨g, v, rfl, ready⟩
  | update u =>
    change Active m _ (I.process k s.1 (.update u)).state
    simp only [eq, cost, Public.Inputs.process]
    split
    · exact ⟨_, v, rfl, ready.publish u
        (.update u (I.patch u g.rank (g.tree u)) ((g.tree u).direct u)) (Nat.zero_add _).le⟩
    · exact ⟨g, v, rfl, ready⟩
  | remove u x =>
    change Active m _ (I.process k s.1 (.remove u x)).state
    simp only [eq, cost, Public.Inputs.process]
    split
    · exact ⟨_, v, rfl, ready.publish u (.remove x ((g.tree u).direct x)) (Nat.zero_add _).le⟩
    · exact ⟨g, v, rfl, ready⟩
  | deliver u c x =>
    change Active m _ (I.process k s.1 (.deliver u c x)).state
    simp only [eq, cost, Public.Inputs.process]
    unfold Public.Group.deliver
    split
    · exact ⟨g, v, rfl, ready⟩
    · split
      · split
        · rename_i i _ hi _
          exact ⟨_, v, rfl, ready.receive x i hi⟩
        · exact ⟨g, v, rfl, ready⟩
      · exact ⟨g, v, rfl, ready⟩
  | _ => contradiction

theorem follows (ok : Limited I k s r a) :
    I.FollowsRoots k (fun p ↦ p.tree.depth = Nat.clog 2 (m+2)) s a := by
  induction a generalizing s r with
  | stop => trivial
  | ask req next ih =>
    exact ⟨h.admits ok.1, fun y ↦ ih y (h.step ok.1 ok.2.1 I k) (ok.2.2 y)⟩

end Active

variable (J : Public.Inputs (Fin (m+1)) P) (k : Nat) {tail : Tail (Fin (m+1)) P n}

theorem start : Active m (spare m) (feed J k (none, ∅) (setup 0 (guests m))).1 := by
  obtain ⟨g, eq, _, ready⟩ := Wave.start J k
  have order := setup_span J k (nodup m)
  rw [eq, size] at order
  have le : addCountOn g.net g.seen ≤ m := by
    apply (Finset.card_filter_le _ _).trans
    rw [show g.seen = Finset.Ico 1 (m+1) from order.1, Nat.card_Ico, Nat.add_sub_cancel]
  rw [eq]
  refine ⟨g, g.seen, rfl, ready.size, ready.received,
    ⟨Finset.Subset.refl _, fun _ hi ne ↦ False.elim (ne hi)⟩, ?_⟩
  exact (Nat.add_le_add_right (Nat.add_le_add_right le 2) _).trans_eq (room m)

theorem multi_limited
    (ok : ∀ h, Limited J k (feed J k (none, ∅) (setup 0 (guests m))) (spare m) (tail h)) :
    J.Multi k (player tail) (fun p ↦ p.tree.depth = Nat.clog 2 (m+2)) := by
  apply perform_follows (setup 0 (guests m)) (initial_setup _ _)
  intro h
  exact (start J k).follows (ok h)

theorem multi (ok : Policy m tail) :
    J.Multi k (player tail) (fun p ↦ p.tree.depth = Nat.clog 2 (m+2)) :=
  multi_limited J k fun h ↦ (ok h).limited le_rfl J k _

end Proofs.BeeKEM.Security.Live.Wave.Room
