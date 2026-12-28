module

public import Proofs.BeeKEM.Security.GeneralLevelReplay
public import Proofs.BeeKEM.Security.LiveMultiBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

variable {U Ω : Type} {P : Suite} {n : Nat} [DecidableEq U]

def ProvedPeerSources (D : Data U Ω P n) (x : Ω) (p : Public.Root U P) : Prop :=
  ∀ j < p.tree.depth, ∀ q ∈ layerPeers p.tree p.author (D.tape x p.author p.op) j,
    (∃ a, q = D.initial x a) ∨ q = (D.tape x p.author p.op).dummy (j+1) ∨
      ∃ a e l, 0 < e ∧ e < p.op ∧ l ≤ j ∧ q = (D.tape x a e).key l

namespace Wave

def Published (I : Public.Inputs U P) (t : Tree U P) (e : Nat) : Message U P → Prop
  | .add a q => q = I.initial a
  | .remove .. => True
  | .update a m _ => m = I.patch a e t

structure Authentic (I : Public.Inputs U P) (g : Public.Group U P) : Prop where
  initial : g.net.initial = I.initial g.net.creator
  history : ∀ e ∈ g.seen, 0 < e ∧
    Published I (g.net.materialize (g.net.dag.past e)) e (g.net.msg e)

def Issued (D : Data U Ω P n) (x : Ω) (s : View) (l : Nat) (q : P.PK) : Prop :=
  (∃ a, q = D.initial x a) ∨ ∃ a e, e ∈ s ∧ 0 < e ∧ q = (D.tape x a e).key l

variable {I : Public.Inputs U P} {g : Public.Group U P} {D : Data U Ω P n} {x : Ω}

theorem Authentic.create (I : Public.Inputs U P) (u : U) :
    Authentic I (Public.Group.create u (I.initial u)) :=
  ⟨rfl, fun _ he ↦ False.elim (Finset.notMem_empty _ he)⟩

theorem Authentic.publish (h : Authentic I g) (u : U) (msg : Message U P)
    (ok : Published I (g.tree u) g.rank msg) : Authentic I (g.publish u msg) := by
  have stable := g.unchanged u msg
  refine ⟨h.initial, ?_⟩
  intro e he
  let N := g.network u msg
  change 0 < e ∧ Published I (N.materialize (N.dag.past e)) e (N.msg e)
  rcases Finset.mem_insert.mp he with rfl | he
  · have past : N.dag.past g.rank = g.inbox u := parents_new _ _ _
    have current : N.msg g.rank = msg := ite_eq_left rfl
    rw [current, past, (stable.restrict (g.sub u)).materialize]
    exact ⟨Nat.succ_pos _, ok⟩
  · rw [stable.msg _ he, stable.past _ he, (stable.restrict (g.closed e he)).materialize]
    exact h.history _ he

theorem Authentic.deliver (h : Authentic I g) (u : U) (c : Nat) (a : U) :
    ∀ b, (g.deliver u c a).state = some b → Authentic I b := by
  unfold Public.Group.deliver
  split
  · exact fun _ eq ↦ Option.some.inj eq ▸ h
  · split
    · split
      · rename_i i _ hi _
        have same : Authentic I (g.receive a i hi) := ⟨h.initial, h.history⟩
        exact fun _ eq ↦ Option.some.inj eq ▸ same
      · exact fun _ eq ↦ Option.some.inj eq ▸ h
    · exact fun _ eq ↦ Option.some.inj eq ▸ h

theorem Authentic.levels (h : Authentic (D.publicInputs x) g) :
    LevelLog g.net g.seen (Issued D x g.seen) where
  initial := .inl ⟨g.net.creator, h.initial⟩
  add i hi a q eq := by
    have src := (h.history i hi).2
    rw [eq] at src
    exact .inl ⟨a, src⟩
  update i hi a m ds eq := by
    obtain ⟨pos, src⟩ := h.history i hi
    rw [eq, Published] at src
    subst m
    have pf := (materialize_fits g.net (g.net.dag.past i)).perfect
    refine ⟨PathLevels.plan (τ := D.tape x a i) pf (D.keys x) a ?_, Tree.plan_length pf a⟩
    exact fun _ _ ↦ .inr ⟨a, i, hi, pos, rfl⟩

theorem Authentic.sources (h : Authentic (D.publicInputs x) g) (u : U) :
    ProvedPeerSources D x ⟨u, g.rank, g.tree u⟩ := by
  have pf : (g.tree u).Perfect := (materialize_fits _ _).perfect
  have lev : Levels (Issued D x g.seen) (g.tree u) := h.levels.materialize (g.sub u)
  intro j lt q peer
  rcases lev.peers (u := u) (τ := D.tape x u g.rank) pf lt peer with
    dummy | ⟨l, le, init | ⟨a, e, he, pos, value⟩⟩
  · exact .inr (.inl dummy)
  · exact .inl init
  · exact .inr (.inr ⟨a, e, l, pos, lt_nextId he, le, value⟩)

end Wave
end Proofs.BeeKEM.Security.Live
