module

public import Proofs.BeeKEM.Security.LayerShape
public import Proofs.BeeKEM.Security.Batch

@[expose] public section

namespace Proofs.BeeKEM.Security

variable {U W : Type} {P : Suite}

structure RealLayer (P : Suite) where
  focus : P.PK
  parent : P.PK
  peers : List P.PK
  source : P.SK
  message : P.SK
  coin : P.PK → P.Coins

namespace RealLayer

def ofPlan [DecidableEq U] (t : Tree U P) (K : Keys P) (u : U) (τ : Tape P) (j : Nat) :
    RealLayer P where
  focus := τ.key j
  parent := τ.key (j+1)
  peers := layerPeers t u τ j
  source := K.sk (τ.key j)
  message := K.sk (τ.key (j+1))
  coin := τ.coins (j+1)

variable (L : RealLayer P)

def count : Nat := L.peers.length

def publicView : Batch.Public P L.count := ⟨L.focus, L.peers.get⟩

def derived (i : Fin L.count) : P.DK := P.share (L.publicView.peer i) L.source

def coins (i : Fin L.count) : P.Coins := L.coin (L.publicView.peer i)

def version : Version P :=
  L.publicView.pack L.parent (Batch.encrypt (P := P) L.derived L.message L.coins)

def inputs (w : W) (sk : P.PK → P.SK) (ideal : Fin L.count → P.DK) :
    Batch.Tape P W L.count :=
  (w, ((L.focus, L.source), fun i ↦ (L.publicView.peer i, sk (L.publicView.peer i))),
    ideal, L.coins)

theorem inputs_version (w : W) (sk : P.PK → P.SK) (ideal : Fin L.count → P.DK) :
    let a := L.inputs w sk ideal
    (Batch.view a).pack L.parent
      (Batch.encrypt (P := P) (Batch.derived a true) L.message a.2.2.2) = L.version := rfl

theorem version_wrap :
    L.version = Version.wrap L.focus L.source L.parent L.message L.peers L.coin :=
  Batch.pack_wrap _ _ _ _ _ _

theorem boxes_length : L.version.boxes.length = L.count := by
  simp only [version, Batch.Public.pack, List.length_ofFn]

structure Aligned (D : Batch.Context P W) (a : Batch.Tape P W D.count) : Prop where
  parent : D.parent a.1 (Batch.view a) = L.parent
  focus : (Batch.view a).focus = L.focus
  peers : List.ofFn (Batch.view a).peer = L.peers
  message : D.message a.1 (Batch.view a) true = L.message
  keys : ∀ i, Batch.derived a true i = P.share ((Batch.view a).peer i) L.source
  coins : ∀ i, a.2.2.2 i = L.coin ((Batch.view a).peer i)

namespace Aligned

variable {L : RealLayer P} {D : Batch.Context P W} {a : Batch.Tape P W D.count}

theorem count (h : L.Aligned D a) : D.count = L.count := by
  simpa only [RealLayer.count, List.length_ofFn] using congrArg List.length h.peers

theorem version (h : L.Aligned D a) : D.version true true a = L.version := by
  rw [L.version_wrap]
  simp only [Batch.Context.version, Batch.Public.pack, Batch.encrypt, Version.wrap,
    h.parent, h.focus, h.message, h.keys, h.coins, ← h.peers, List.map_ofFn, Function.comp_def]

theorem accept (h : L.Aligned D a) :
    D.accept true true a = D.observe a.1 (Batch.view a) L.version := by
  rw [Batch.Context.accept, h.version]

end Aligned

variable [DecidableEq U] {t : Tree U P} {j : Nat}

theorem plan_version (ht : t.Perfect) (K : Keys P) (u : U) (τ : Tape P) (hj : j < t.depth) :
    (t.plan K u τ).path.layers.reverse[j]? = some (ofPlan t K u τ j).version := by
  rw [version_wrap]
  exact plan_layer ht K u τ hj

end RealLayer

namespace Challenged

variable [DecidableEq U] {tr : Transcript U} {k i j n : Nat} {N : Network U P} {K : Keys P}
  {ops : Nat → Action U P} {s : View} {patch : Patch P}

theorem real_layer (h : Challenged tr k N K ops s i patch) (budget : addCount tr.log ≤ n)
    (hj : j < patch.layers.length) :
    let t := N.materialize (N.dag.past i)
    ∃ u τ, ops i = .update u τ ∧ patch = (t.plan K u τ).path ∧
      let L := RealLayer.ofPlan t K u τ j
      1 ≤ L.count ∧ L.count ≤ n+1 ∧ patch.layers.reverse[j]? = some L.version := by
  have cap := h.layer_capacity budget hj
  obtain ⟨u, τ, hu, rfl⟩ := h.plan
  have ht := (materialize_fits N (N.dag.past i)).perfect
  rw [Tree.plan_length ht] at hj
  obtain ⟨pos, le⟩ := layerPeers_length ht u τ hj
  exact ⟨u, τ, hu, rfl, pos, le.trans cap, RealLayer.plan_version ht K u τ hj⟩

theorem batch_version (h : Challenged tr k N K ops s i patch) (budget : addCount tr.log ≤ n)
    (hj : j < patch.layers.length) {u : U} {τ : Tape P} (hu : ops i = .update u τ)
    {D : Batch.Context P W} {a : Batch.Tape P W D.count}
    (aligned : (RealLayer.ofPlan (N.materialize (N.dag.past i)) K u τ j).Aligned D a) :
    1 ≤ D.count ∧ D.count ≤ n+1 ∧ patch.layers.reverse[j]? = some (D.version true true a) := by
  obtain ⟨x, σ, hx, _, pos, le, he⟩ := h.real_layer budget hj
  cases hu.symm.trans hx
  rw [aligned.version]
  exact ⟨pos.trans_eq aligned.count.symm, aligned.count.trans_le le, he⟩

end Challenged
end Proofs.BeeKEM.Security
