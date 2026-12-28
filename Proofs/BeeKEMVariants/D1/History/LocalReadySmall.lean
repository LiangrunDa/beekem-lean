module

public import Proofs.BeeKEMVariants.D1.History.LocalReadyScene

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1LocalReady

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open BeeKEMVariants.Dynamic.TransportReview

variable {U : Type} [DecidableEq U] {o a b x y z : U} {g h f : History U} {s t : Ledger.State U}
    {i j k n m r w : ℕ} {K H F L : View} {R : Finset U} {e : Event U} {u : Fin w ↪ ℕ}

def Covers (g : History U) (K : View) : Prop :=
  ∀ i ∈ g.seen, ∀ x, g.event i = .join x → i ∈ K

def Small (g : History U) : Prop :=
  ∀ L, L ⊆ g.seen → g.dag.Closed L → (Roster.members g L).card ≤ 3

structure Front (g : History U) (K : View) (R : Finset U) : Prop extends Scene g K R where
  covers : Covers g K
  small : Small g

theorem from_old (closed : g.dag.Closed K) (fresh : i ∉ K) (past : g.dag.past i ⊆ K)
    (hit : In g (insert i K) x) : In g K x ∨ g.event i = .join x := by
  rw [In,Threshold.active_next closed fresh past] at hit
  split at hit
  · exact hit.1
  exact .inl hit

theorem from_covered (cover : Covers g K) (closed : g.dag.Closed K)
    (sub : K ⊆ L) (valid : L ⊆ g.seen) (complete : g.dag.Closed L) (hit : In g L x) :
    In g K x := by
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    by_cases eq : L ⊆ K
    · exact (Finset.Subset.antisymm eq sub) ▸ hit
    obtain ⟨j,mem,out⟩ := Finset.not_subset.mp eq
    have ne : (L \ K).Nonempty := ⟨j,Finset.mem_sdiff.mpr ⟨mem,out⟩⟩
    let i := (L \ K).max' ne
    have atMax : i ∈ L \ K := Finset.max'_mem _ _
    obtain ⟨m,nk⟩ := Finset.mem_sdiff.mp atMax
    have cl : g.dag.Closed (L.erase i) := by
      intro a ha b hb
      obtain ⟨_,al⟩ := Finset.mem_erase.mp ha
      refine Finset.mem_erase.mpr ⟨?_,complete _ al hb⟩
      rintro rfl
      have out : a ∉ K := fun bad ↦ nk (closed _ bad hb)
      exact (g.dag.ranked hb).not_ge (Finset.le_max' _ _ (Finset.mem_sdiff.mpr ⟨al,out⟩))
    have earlier : g.dag.past i ⊆ L.erase i := by
      intro k hk
      exact Finset.mem_erase.mpr ⟨(g.dag.ranked hk).ne,complete i m hk⟩
    have full : K ⊆ L.erase i := fun k hk ↦ Finset.mem_erase.mpr
      ⟨fun equal ↦ nk (equal ▸ hk),sub hk⟩
    have step : In g (insert i (L.erase i)) x := by rwa [Finset.insert_erase m]
    apply ih _ (Finset.erase_ssubset m) full ((Finset.erase_subset _ _).trans valid) cl
    exact (from_old cl (Finset.notMem_erase _ _) earlier step).resolve_right
      (fun add ↦ nk (cover _ (valid m) _ add))

theorem Small.publish (small : Small g) (e : Event U)
    (join : ∀ x, e = .join x →
      Covers g (g.inbox x) ∧ (Roster.members g (g.inbox x)).card ≤ 2) :
    Small (g.publish e) := by
  intro L sub closed
  let h := g.publish e
  let T := L.erase g.rank
  have old : T ⊆ g.seen := by
    intro i hi
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hi
    exact (Finset.mem_insert.mp (sub mem)).resolve_left ne
  have cl : g.dag.Closed T := by
    intro i hi j hj
    have now : j ∈ h.dag.past i := by rwa [(g.publish_extends e).past _ (old hi)]
    exact Finset.mem_erase.mpr ⟨(g.before (g.closed _ (old hi) hj)).ne,
      closed _ (Finset.mem_of_mem_erase hi) now⟩
  have ext := g.publish_extends e
  have cl' : h.dag.Closed T := by
    intro i hi
    rw [ext.past _ (old hi)]
    exact cl i hi
  by_cases mem : g.rank ∈ L
  · have past : h.dag.past g.rank ⊆ T := by
      intro i hi
      exact Finset.mem_erase.mpr ⟨(h.dag.ranked hi).ne,closed _ mem hi⟩
    have act (x : U) (hx : x ∈ Roster.members h L) :
        x ∈ Roster.members g T ∨ e = .join x := by
      have live : In h (insert g.rank T) x := by
        rw [show insert g.rank T = L from Finset.insert_erase mem]
        exact Roster.mem_members.mp hx
      have result := from_old cl' (Finset.notMem_erase _ _) past live
      rw [History.publish_event] at result
      exact result.imp_left (fun h ↦ Roster.mem_members.mpr ((ext.active old).mp h))
    by_cases new : ∃ x, e = .join x
    · obtain ⟨x,eq⟩ := new
      obtain ⟨cover,bound⟩ := join x eq
      have full : g.inbox x ⊆ T := by
        rw [History.publish_past,eq] at past
        exact past
      have sub' : Roster.members h L ⊆ insert x (Roster.members g (g.inbox x)) := by
        intro y hy
        rcases act y hy with was | now
        · exact Finset.mem_insert_of_mem (Roster.mem_members.mpr
            (from_covered cover (g.localClosed _) full old cl (Roster.mem_members.mp was)))
        exact Finset.mem_insert.mpr (.inl (Event.join.inj (now.symm.trans eq)))
      exact (Finset.card_le_card sub').trans
        ((Finset.card_insert_le ..).trans (Nat.succ_le_succ bound))
    exact (Finset.card_le_card (show Roster.members h L ⊆ Roster.members g T from
      fun x hx ↦ (act x hx).resolve_right (fun eq ↦ new ⟨x,eq⟩))).trans (small _ old cl)
  have eq : T = L := Finset.erase_eq_of_notMem mem
  have sub' : Roster.members h L ⊆ Roster.members g T := by
    intro x hx
    rw [← eq] at hx
    exact Roster.mem_members.mpr ((ext.active old).mp (Roster.mem_members.mp hx))
  exact (Finset.card_le_card sub').trans (small _ old cl)

theorem Small.pass (small : Small g) {e : Event U} (no : ∀ x, e ≠ .join x) :
    Small (g.publish e) := small.publish e (fun x eq ↦ (no x eq).elim)

theorem Small.earlier (small : Small h) (ext : g.Extends h) : Small g := by
  intro K sub cl
  have cl' : h.dag.Closed K := fun i hi ↦ by rw [ext.past _ (sub hi)]; exact cl _ hi
  have eq : Roster.members g K = Roster.members h K := by
    ext x
    rw [Roster.mem_members,Roster.mem_members,ext.active sub]
  rw [eq]
  exact small K (sub.trans ext.seen) cl'

theorem Front.receive (base : Front g K R) (x : U) (i : ℕ) : Front (g.receive x i) K R :=
  ⟨base.toScene.later (g.receive_extends x i),base.covers,base.small⟩

theorem Front.rotate (base : Front g K R) (x : U) : Front (g.publish (.update x)) K R := by
  refine ⟨base.toScene.later (g.publish_extends _),?_,base.small.pass (fun _ ↦ nofun)⟩
  intro i hi y eq
  rcases Finset.mem_insert.mp hi with rfl | old
  · rw [History.publish_event] at eq; contradiction
  rw [(g.publish_extends _).event _ old] at eq
  exact base.covers _ old _ eq

end BeeKEMVariants.Dynamic.D1LocalReady
