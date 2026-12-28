module

public import Proofs.BeeKEM.Security.CommonPackRotationFlag

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Rotation

variable {m q : Nat} {a : User m} {xs us : List (User m)}
    {jobs : List (Turn (User m))} {s : Slot q} {r : Row (User m)}

def Starts (pre : List (Query (User m))) (e : Nat) (rs : List (Row (User m))) : Prop :=
  ∀ i z, Here rs e i z → (z.kind = .opening ↔ i = e ∧ pre.foldl carry true = true)

theorem starts (jobs : List (Turn (User m))) :
    Starts (invitations a xs) (xs.length+1) (rows a jobs) := by
  intro i z hit
  rw [start_flag,and_iff_left rfl]
  constructor
  · intro first
    rcases List.mem_cons.mp hit with equal | later
    · exact (Prod.mk.inj equal).2
    have mem := (List.mem_zipIdx later).2.2
    have found : z ∈ jobs.flatMap page := mem.symm ▸ List.getElem_mem (l := jobs.flatMap page) _
    obtain ⟨c,_,inside⟩ := List.mem_flatMap.mp found
    rcases List.mem_append.mp inside with early | late
    · rw [(List.mem_replicate.mp early).2] at first
      contradiction
    rw [List.mem_singleton.mp late] at first
    contradiction
  · rintro rfl
    exact congrArg Row.kind (hit.unique (z := ⟨a,.opening⟩) List.mem_cons_self)

theorem flag_at {c : User m → Nat} {e : Nat} {pre : List (Query (User m))}
    {rs : List (Row (User m))} (serial : Serial 1 (pre ++ history us c e rs))
    (pattern : Starts pre e rs) (hit : Here rs e (s.val+1) r) :
    flag s (throughRow s (pre ++ history us c e rs)) = r.asked := by
  induction rs generalizing e c pre with
  | nil => contradiction
  | cons z rs ih =>
    rw [history] at serial ⊢
    rcases List.mem_cons.mp hit with same | tail
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
      exact from_row serial ((pattern _ _ List.mem_cons_self).trans (and_iff_right rfl))
    rw [← List.append_assoc] at serial ⊢
    refine ih serial ?_ tail
    intro i t inside
    have low := inside.bounds.1
    rw [pattern i t (List.mem_cons_of_mem _ inside),List.foldl_append,after_log]
    simp [show i ≠ e by omega]

def selected (q : Nat) (qs : List (Query (User m))) (s : Slot q) :=
  flag s (throughRow s qs)

theorem selected_eq (serial : Serial 1 (trace a xs jobs))
    (hit : Here (rows a jobs) (xs.length+1) (s.val+1) r) :
    selected q (trace a xs jobs) s = r.asked :=
  flag_at serial (starts jobs) hit

def online (m q : Nat) : Online m q 1 where
  initial _ _ := true
  read _ := flag

def table (m q : Nat) : Feature.Table m q 1 2 where
  initial := Vector.ofFn fun _ ↦ Vector.ofFn fun _ ↦ true
  bits := Vector.ofFn fun _ ↦ Vector.ofFn fun _ ↦ Vector.ofFn (fun b ↦ b == 1)

theorem compiled (m q : Nat) : (table m q).online (feature m q) = online m q := by
  unfold Feature.Table.online online
  refine congrArg₂ Online.mk ?_ ?_
  · funext i u
    simp only [table,Vector.getElem_ofFn]
  funext i z qs
  simp only [table,Vector.getElem_ofFn,Fin.eta,flag]

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Rotation
