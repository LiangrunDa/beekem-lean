module

public import Proofs.BeeKEM.Security.CommonPackRotationStep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Rotation

open IdealSecret Live.Wave Live.Growing

variable {U Ω : Type} [DecidableEq U] {P : Suite} {e n : Nat} {us : List U}
    {g : Public.Group U P} {count : U → Nat} {spent : Finset (U × Nat)}
    {a : U} {xs : List U} {jobs : List (Turn U)}

def SerialAt (d : DAG) (endAt : Nat) := ∀ i, 1 ≤ i → i < endAt → d.past i = past i

variable (I : Public.Inputs U P) (k : Nat)

theorem Sync.walk (h : Sync us count e g spent) (rs : List (Row U))
    (listed : ∀ r ∈ rs, r.author ∈ us) :
    ∃ z used, Run I k (some g,spent) (requests us count rs)
      (some z,used) (history us count e rs) ∧ Line z (e + rs.length) := by
  induction rs generalizing g spent count e with
  | nil => exact ⟨g,spent,Run.nil ..,h.toLine⟩
  | cons r rs ih =>
    have mem := listed r List.mem_cons_self
    obtain ⟨z,done,run,after⟩ := ih (h.next mem I) (fun _ ok ↦ listed _ (List.mem_cons_of_mem _ ok))
    rw [List.length_cons,show e+(rs.length+1) = e+1+rs.length by omega]
    exact ⟨z,done,(h.run mem I k).append run,after⟩

theorem run (good : (a :: xs).Nodup) (ok : Listed (a :: xs) jobs) :
    ∃ z used, Run I k (none,∅) (program a xs jobs) (some z,used) (trace a xs jobs) ∧
      SerialAt z.net.dag (xs.length+1+(rows a jobs).length) := by
  obtain ⟨d,first,ready⟩ := setup I k good
  obtain ⟨z,used,run,after⟩ := ready.walk I k _ (listed_rows ok)
  exact ⟨z,used,first.append run,fun i pos hi ↦ after.order i
    (after.seen.symm ▸ Finset.mem_Ico.mpr ⟨pos,hi⟩)⟩

def player (a : U) (xs : List U) (jobs : List (Turn U)) (judge : Round.Judge U P n) :=
  Growing.play (program a xs jobs) judge

structure Reached (a : U) (xs : List U) (jobs : List (Turn U)) (t : Transcript U) : Prop where
  order : SerialAt t.dag (xs.length+1+(rows a jobs).length)
  log : t.log = trace a xs jobs

variable (D : Data U Ω P n) (f : Transform Ω n) (x : Ω) (y : Nat → Bits n) (w : Nat → Bool)
    (good : (a :: xs).Nodup) (ok : Listed (a :: xs) jobs)

include good ok

theorem derived (judge : Round.Judge U P n) :
    let t := (D.derived f).game.run (player a xs jobs judge) k w (x,y)
    Reached a xs jobs t ∧
      t.guess = judge (.inl (.ready (D.initial x)) ::
        responses (D.publicInputs x) k (output D f x) y w (none,∅) 0 (program a xs jobs)) := by
  obtain ⟨z,used,walk,order⟩ := run (D.publicInputs x) k good ok
  intro t
  have eq := walk.derived y w D f x judge
  refine ⟨⟨?_,congrArg Transcript.log eq⟩,congrArg Transcript.guess eq⟩
  change SerialAt (Public.visible t).dag _
  rw [show Public.visible t = _ from eq]
  exact order

theorem original (judge : Round.Judge U P n) :
    Reached a xs jobs (D.controller.source.game.run (player a xs jobs judge) k w (x,y)) := by
  rw [← D.original]
  exact (derived k D Data.unchanged x y w good ok judge).1

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Rotation
