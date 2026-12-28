module

public import Proofs.BeeKEMVariants.D1.History.PaidProgress

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Paid

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Head.LocalName

variable {U Sig : Type} [DecidableEq U]
    {db : Cache U} {p : Packet U Sig} {v : Values U}
    {xs : List (Packet U Sig)} {pool : Packet U Sig → Prop}
    {mark next : Name U → Bool} {acc : Bits U}

def SoundBits (mark : Name U → Bool) (acc : Bits U) (v : Values U) : Prop :=
  ∀ k, acc k → ∀ a ∈ v k, mark a

omit [DecidableEq U] in
theorem blank (mark : Name U → Bool) (v : Values U) :
    SoundBits mark (fun _ ↦ false) v := by simp [SoundBits]

omit [DecidableEq U] in
theorem SoundBits.mono (ok : SoundBits mark acc v) (up : ∀ a, mark a → next a) :
    SoundBits next acc v :=
  fun k hit a mem ↦ up a (ok k hit a mem)

theorem SoundBits.refs (ok : SoundBits mark acc v) {rs : List (Ptr U)}
    (all : rs.all acc) : ∀ a ∈ gather v rs, mark a := by
  induction rs with
  | nil => simp [gather]
  | cons k ks ih =>
    obtain ⟨now,more⟩ := Bool.and_eq_true_iff.mp all
    intro a mem
    exact (Finset.mem_union.mp mem).elim (ok k now a) (ih more a)

def fire (mark : Name U → Bool) (acc : Bits U) (p : Packet U Sig) : Bits U :=
  Function.update acc p.id (acc p.id || (self mark p.id && p.refs.all acc))

theorem fire_keeps (mark : Name U → Bool) (p : Packet U Sig) (k : Ptr U) :
    acc k → fire mark acc p k := by
  by_cases eq : k = p.id
  · rw [eq,fire,Function.update_self,Bool.or_eq_true]
    exact Or.inl
  rw [fire,Function.update_of_ne eq]
  exact id

theorem SoundBits.fire (ok : SoundBits mark acc v) (good : Head.LocalName.Correct v p) :
    SoundBits mark (D1Paid.fire mark acc p) v := by
  intro k
  by_cases same : k = p.id
  · rw [same,D1Paid.fire,Function.update_self,Bool.or_eq_true,Bool.and_eq_true]
    rintro (old | ⟨own,refs⟩)
    · exact ok _ old
    have prior := ok.refs refs
    rw [good]
    cases e : p.id <;> rw [e] at own <;> simp [self,close] at own ⊢
    · exact ⟨own,fun a b ↦ prior (a,b)⟩
    exact fun a b ↦ prior (a,b)
  rw [D1Paid.fire,Function.update_of_ne same]
  exact ok _

theorem SoundBits.run (ok : SoundBits mark acc v)
    (source : ∀ p ∈ xs, Head.LocalName.Correct v p) :
    SoundBits mark (xs.foldl (D1Paid.fire mark) acc) v := by
  induction xs generalizing acc with
  | nil => exact ok
  | cons p xs ih =>
    exact ih (ok.fire (source _ (List.mem_cons_self ..)))
      (fun _ m ↦ source _ (List.mem_cons_of_mem _ m))

theorem fire_ge_put {seed : Bits U} (inc : ∀ k, seed k → acc k)
    (xs : List (Packet U Sig)) (mark : Name U → Bool) :
    ∀ k, xs.foldl (put mark) seed k → xs.foldl (fire mark) acc k := by
  induction xs generalizing seed acc with
  | nil => exact inc
  | cons p xs ih =>
    rw [List.foldl_cons,List.foldl_cons]
    apply ih
    intro k
    by_cases eq : k = p.id
    · rw [eq,put,fire,Function.update_self,Function.update_self,Bool.or_eq_true,
        Bool.and_eq_true,Bool.and_eq_true,List.all_eq_true,List.all_eq_true]
      exact fun h ↦ .inr ⟨h.1,fun a ha ↦ inc a (h.2 a ha)⟩
    rw [put,fire,Function.update_of_ne eq,Function.update_of_ne eq]
    exact inc k

variable {st : Ledger.State U} {sign : Head.Sign U Sig} {hs : List (Head.Decode.Header U)}
    {cert : U → Head.Archive U Sig}

theorem sources {old : Cache U} (path : Path pool old xs db) (mem : p ∈ xs) : pool p := by
  induction path with
  | nil => contradiction
  | cons good _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | back
    · exact good
    exact ih back

theorem settled (auth : Public sign st hs cert)
    (path : Path (Pool st hs cert) (fun _ ↦ none) xs db)
    (ok : SoundBits mark acc (expected st cert)) :
    Accurate mark db (xs.foldl (fire mark) acc) (expected st cert) := by
  have src : ∀ p ∈ xs, Head.LocalName.Correct (expected st cert) p := by
    exact fun _ mem ↦ auth.correct _ (sources path mem)
  intro k hk
  refine ⟨(ok.run src) k,fun all ↦ ?_⟩
  exact fire_ge_put (acc := acc) (seed := fun _ ↦ false) (by simp) xs mark k
    (((accurate auth path mark) k hk).mpr all)

def Idle (mark : Name U → Bool) (acc : Bits U) (xs : List (Packet U Sig)) : Prop :=
  ∀ p ∈ xs, self mark p.id → p.refs.all acc → acc p.id

theorem Idle.fixed (idle : Idle mark acc xs) : xs.foldl (fire mark) acc = acc := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    have same : fire mark acc p = acc := by
      funext k
      by_cases eq : k = p.id
      · rw [eq,fire,Function.update_self,Bool.eq_iff_iff,Bool.or_eq_true,Bool.and_eq_true]
        exact ⟨fun h ↦ h.elim id (fun ok ↦ idle _ (List.mem_cons_self ..) ok.1 ok.2),Or.inl⟩
      rw [fire,Function.update_of_ne eq]
    rw [List.foldl_cons,same]
    exact ih (fun _ mem ↦ idle _ (List.mem_cons_of_mem _ mem))

theorem quiescent (auth : Public sign st hs cert)
    (path : Path (Pool st hs cert) (fun _ ↦ none) xs db)
    (ok : SoundBits mark acc (expected st cert)) (idle : Idle mark acc xs) :
    Accurate mark db acc (expected st cert) := by
  have inv := settled auth path ok
  rw [idle.fixed] at inv
  exact inv

theorem query_eq (auth : Public sign st hs cert)
    (path : Path (Pool st hs cert) (fun _ ↦ none) xs db)
    (ready : Ready db p) (ok : Accurate mark db acc (expected st cert)) :
    query acc p = query (bits mark xs) p := by
  rw [Bool.eq_iff_iff,query,query,ok.refs ready,(accurate auth path mark).refs ready]

theorem replay_after (auth : Public sign st hs cert)
    (path : Path (Pool st hs cert) (fun _ ↦ none) xs db)
    (ready : Ready db p) {earlier : List (Packet U Sig)}
    (logged : ∀ a ∈ earlier, Pool st hs cert a) (up : ∀ a, mark a → next a) :
    query (xs.foldl (fire next) (earlier.foldl (fire mark) (fun _ ↦ false))) p =
      query (bits next xs) p :=
  query_eq auth path ready (settled auth path
    (((blank mark _).run (fun a mem ↦ auth.correct _ (logged a mem))).mono up))

end BeeKEMVariants.Dynamic.D1Paid
end
