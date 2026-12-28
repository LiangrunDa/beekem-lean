module

public import Proofs.BeeKEM.Security.LiveSuccess

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

open IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n k i : Nat}
    {x : U} {g : Group U P} {y : Sample U P}

def tree (y : Sample U P) (i : Nat) := y.net.historical y.seen i

def output (y : Sample U P) (i : Nat) :=
  (y.ops i).output y.keys (y.net.materialize (y.net.dag.past i))

theorem unchanged {z : Sample U P} (h : Extends z y) (old : i ∈ z.seen) :
    tree z i = tree y i := by
  rw [tree,tree,Network.historical_next z.closed z.honest old,
    Network.historical_next y.closed y.honest (h.retained i old).1,
    h.op i old,h.tree i old,h.keys i old]

theorem in_history (h : Extends g.whole y) (hi : i ∈ g.inbox x) :
    g.whole.net.historical (g.inbox x) i = tree y i := by
  rw [← unchanged h (g.sub x hi),tree,Network.historical_eq (g.closed x) hi,
    Network.historical_eq g.whole.closed (g.sub x hi)]

def expected (g : Group U P) (y : Sample U P) (k : Nat) (x : U) (i : Nat) : Option P.SK :=
  ((tree y i).key x).bind fun p ↦
    if p ∈ g.whole.net.archive (g.inbox x) x (.last k) then output y i else none

theorem recover (h : Extends g.whole y) (ok : Checks y) (hi : i ∈ g.inbox x) :
    g.decrypt x i k = expected g y k x i := by
  rw [g.decrypt_expected x i k hi (h.back ok),Group.expected,expected,output]
  dsimp only
  rw [in_history h hi,h.output (g.sub x hi)]

theorem window (h : Extends g.whole y) (ok : Checks y) (hi : i ∈ g.inbox x)
    {u : U} {τ : Tape P} {b : Nat} (up : y.ops i = .update u τ)
    (member : (y.net.materialize (y.net.dag.past i)).Member x)
    (bound : g.whole.net.Bound (g.whole.net.dag.atEvent i) x b)
    (recent : ((g.whole.net.issued (g.inbox x) x).filter (b < ·)).card < k) :
    g.decrypt x i k = some (y.keys.sk (τ.key (y.net.materialize (y.net.dag.past i)).depth)) := by
  have old := g.sub x hi
  rw [h.op i old] at up
  rw [h.tree i old] at member ⊢
  rw [h.keys i old]
  exact Network.window_cuc (g.closed x) (g.localSample x).honest
    (g.check_local x (h.back ok)) hi up member bound recent

theorem kappa (h : Extends g.whole y) (ok : Checks y) (hi : i ∈ g.inbox x)
    {u : U} {τ : Tape P} {j : Nat} (up : y.ops i = .update u τ)
    (member : (y.net.materialize (y.net.dag.past i)).Member x)
    (seen : j ∈ y.net.dag.past i) (rot : (y.net.msg j).Rotates x)
    (same : ∀ l ∈ g.inbox x, j < l → ¬ (y.net.msg l).Adds x)
    (recent : (g.whole.net.rotationsAfter (g.inbox x) x j).card < k) :
    g.decrypt x i k = some (y.keys.sk (τ.key (y.net.materialize (y.net.dag.past i)).depth)) := by
  have old := g.sub x hi
  rw [h.past _ old] at seen
  rw [(h.retained j (g.whole.closed i old seen)).2] at rot
  rw [h.op i old] at up
  rw [h.tree i old] at member ⊢
  rw [h.keys i old]
  exact Network.kappa_cuc (g.closed x) (g.localSample x).honest
    (g.check_local x (h.back ok)) hi up member seen rot
    (fun l hl lt ↦ by rw [← (h.retained _ (g.sub x hl)).2]; exact same l hl lt) recent

theorem history_ids (g : Group U P) (x : U) :
    ((g.history x).map Entry.id).toFinset = g.inbox x := by
  ext j
  rw [List.mem_toFinset,List.mem_map]
  constructor
  · rintro ⟨e,mem,rfl⟩
    obtain ⟨i,hi,rfl⟩ := (g.mem_history x e).mp mem
    exact hi
  exact fun h ↦ ⟨_,(g.mem_history x (g.entry j)).mpr ⟨j,h,rfl⟩,rfl⟩

variable (D : Data U Ω P n) (k : Nat) (s : State U Ω P)

structure SnapshotOK (g : Group U P) (x : U) : Prop where
  history : (D.snapshot s k x).messages = g.history x
  replay : g.whole.net.receive ((D.snapshot s k x).messages.map Entry.id) = g.tree x
  pending : g.whole.net.issued (g.inbox x) x = ∅ →
    (D.snapshot s k x).publicTree = none ∧ (D.snapshot s k x).held = D.pending s.seed k x
  joined : (g.whole.net.issued (g.inbox x) x).Nonempty →
    (D.snapshot s k x).publicTree = some (g.tree x) ∧
    (D.snapshot s k x).held = g.whole.net.wallet g.whole.keys (g.inbox x) x (.last k)
  limit : (D.snapshot s k x).held.length ≤ k

theorem snapshot (hg : s.group = some g) (x : U) : SnapshotOK D k s g x := by
  have eq : (D.snapshot s k x).messages = g.history x := by simp [Data.snapshot,hg]
  refine ⟨eq,?_,?_,?_,D.snapshot_bound s k x⟩
  · rw [eq,Network.receive,history_ids]
    rfl
  · intro none
    simp [Data.snapshot,Data.personalKeys,hg,none]
  · intro used
    exact ⟨by simp [Data.snapshot,hg,used.ne_empty],D.snapshot_wallet s k x g hg used⟩

structure AtState (y : Sample U P) : Prop where
  retained : Extends (D.sample s) y
  global : (D.sample s).Correct
  localCorrect : ∀ g, s.group = some g → ∀ x, (g.localSample x).Correct
  snapshot : ∀ g, s.group = some g → ∀ x, SnapshotOK D k s g x
  historical : ∀ g, s.group = some g → ∀ x, ∀ i ∈ g.inbox x,
    g.whole.net.historical (g.inbox x) i = tree y i ∧ g.decrypt x i k = expected g y k x i

theorem state (h : Extends (D.sample s) y) (ok : Checks y) : AtState D k s y := by
  have ext (g : Group U P) (hg : s.group = some g) : Extends g.whole y := by
    simpa [Data.sample,hg] using h
  exact ⟨h,(h.back ok).correct,fun g hg x ↦ g.local_correct x ((ext g hg).back ok),
    fun _ hg ↦ snapshot D k s hg,fun g hg _ _ hi ↦
      ⟨in_history (ext g hg) hi,recover (ext g hg) ok hi⟩⟩

end Proofs.BeeKEM.Security.Live.Agreement
