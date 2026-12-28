module

public import Proofs.BeeKEM.Security.LiveRejoinDynamic

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Rejoin

open Live.Wave Wide Wide.Select IdealSecret Batch.Path

variable {U : Type} {P : Suite}

namespace Options

variable {m q n d L : Nat} {i : Wide.Slot q} {t : Transcript (User m)}

def join (T : Fin (d+1) → Interval.Offsets m L) : Interval.Offsets m ((d+1)*L) where
  person r :=
    let j : Fin (d+1) × Fin L := finProdFinEquiv.symm r
    (T j.1).person j.2
  gap r :=
    let j : Fin (d+1) × Fin L := finProdFinEquiv.symm r
    (T j.1).gap j.2
  fallback := finProdFinEquiv (0, (T 0).fallback)

theorem combined {T : Fin (d+1) → Interval.Offsets m L} {j : Fin (d+1)}
    (ok : (T j).AllowsGap i t) : (join T).AllowsGap i t := by
  obtain ⟨r, lo, recov, gap⟩ := ok
  refine ⟨finProdFinEquiv (j, r), lo, ?_, ?_⟩
  · simpa only [join, Equiv.symm_apply_apply] using recov
  · simpa only [Interval.Offsets.start, join, Equiv.symm_apply_apply] using gap

def roles (a b : User m) (more : Nat) (rounds : Fin (d+1) → Nat) :
    Interval.Offsets m ((d+1)*2) :=
  join (fun j ↦ Interval.Offsets.either a b (more+1+2*rounds j))

theorem allows {p r : Nat} {watch : Watch} {a b x y : User m} {xs : List (User m)}
    {rounds : Fin (d+1) → Nat} {j : Fin (d+1)}
    (trace : Reached a b xs p (rounds j) r watch t.dag t.log)
    (role : a = x ∨ a = y) {k : Nat} (score : Screen.Accept k i.val (Public.visible t)) :
    (roles x y xs.length rounds).AllowsGap i t :=
  combined (j := j) (trace.two (trace.marked rfl score) role)

end Options

namespace Family

variable {P : Nat → Suite} {bits m l d h q : Nat → Nat}

abbrev budget (m l d h : Nat → Nat) := fun z ↦ capacity (m z) (l z) (d z) (h z)

theorem polynomial (pm : PolyBound m) (pl : PolyBound l) (pd : PolyBound d) (ph : PolyBound h) :
    PolyBound (budget m l d h) := capacity_poly pm pl pd ph

abbrev Rounds (d : Nat → Nat) := ∀ z, Fin (d z+1) → Nat

def fixed (count : Nat → Nat) : Rounds (fun _ ↦ 0) := fun z _ ↦ count z
def varying (d : Nat → Nat) : Rounds d := fun _ j ↦ j.val
abbrev width (d : Nat → Nat) := fun z ↦ (d z+1)*2

theorem width_poly (pd : PolyBound d) : PolyBound (width d) :=
  (pd.add (PolyBound.const 1)).mul (PolyBound.const 2)

def options (m : Nat → Nat) (R : Rounds d) :
    Interval.Offsets.Grid (All.count m) (width d) :=
  fun z _ ↦ Options.roles 0 (All.second (m z)) (m z) (R z)

abbrev plans (m q : Nat → Nat) (R : Rounds d) : Strategies (All.count m) q (width d) :=
  Interval.Offsets.plans (options m R) q

abbrev pair (m q count : Nat → Nat) : Strategies (All.count m) q (fun _ ↦ 2) :=
  plans m q (fixed count)

open Recovery.Choice (lead)

abbrev plain (q : Nat → Nat) (A : Actors P bits (All.count m)) :
    Derived.Actors P bits (All.count m) q := fun z _ ↦ A z

structure Adaptive (m q : Nat → Nat) (R : Rounds d)
    (A : Derived.Actors P bits (All.count m) q) : Prop where
  limit : ∀ z tag, Game.QueryBound (A z tag) (q z + 1)
  behavior : ∀ z tag pk, ∃ (j : Fin 2) (u : Fin (d z+1)) (p r : Nat) (watch : Watch), ∃ guess,
    A z tag (.inl (.ready pk)) =
      player (lead 0 (All.second (m z)) j) (lead (All.second (m z)) 0 j)
        (All.guests (m z)) p (R z u) r watch guess (.inl (.ready pk))

abbrev Choices (P : Nat → Suite) (bits m l d h : Nat → Nat) :=
  ∀ z, Choose (All.People (m z)) (P z) (bits z) (l z) (d z) (h z)

abbrev TaggedChoices (P : Nat → Suite) (bits m l d h : Nat → Nat) :=
  ∀ z, (Wide.Slot (budget m l d h z) → (P z).PK) →
    Choose (All.People (m z)) (P z) (bits z) (l z) (d z) (h z)

def actors (pick : Choices P bits m l d h) : Actors P bits (All.count m) :=
  fun z ↦ dynamic 0 (All.second (m z)) (All.guests (m z)) (pick z)

def tagged (pick : TaggedChoices P bits m l d h) :
    Derived.Actors P bits (All.count m) (budget m l d h) :=
  fun z tag ↦ dynamic 0 (All.second (m z)) (All.guests (m z)) (pick z tag)

theorem adaptive (pick : Choices P bits m l d h) :
    Adaptive m (budget m l d h) (varying d) (plain _ (actors pick)) := by
  constructor
  · intro z _
    have lim := dynamic_bound 0 (All.second (m z)) (All.guests (m z)) (pick z)
    rw [All.size] at lim
    exact lim
  · intro z _ pk
    let s := pick z pk
    exact ⟨s.side, s.loops, s.p, s.r, s.watch, s.judge, rfl⟩

theorem adaptive_tag (pick : TaggedChoices P bits m l d h) :
    Adaptive m (budget m l d h) (varying d) (tagged pick) := by
  constructor
  · intro z t
    have lim := dynamic_bound 0 (All.second (m z)) (All.guests (m z)) (pick z t)
    rw [All.size] at lim
    exact lim
  · intro z t pk
    let s := pick z t pk
    exact ⟨s.side, s.loops, s.p, s.r, s.watch, s.judge, rfl⟩

open RepeatedRecovery.Family (Picks)

abbrev Tags (P : Nat → Suite) (bits m l d h : Nat → Nat) :=
  ∀ z, (Wide.Slot (budget m l d h z) → (P z).PK) →
    Pick (All.People (m z)) (P z) (bits z) (l z) (h z)

def steady (d : Nat → Nat) (pick : Picks P bits m l h) : Actors P bits (All.count m) :=
  actors (fun z ↦ fixedRounds (d z) (pick z))

def steadyTag (pick : Tags P bits m l d h) :
    Derived.Actors P bits (All.count m) (budget m l d h) :=
  tagged (fun z t ↦ fixedRounds (d z) (pick z t))

theorem known (d : Nat → Nat) (pick : Picks P bits m l h) :
    Adaptive m (budget m l d h) (fixed d) (plain _ (steady d pick)) := by
  refine ⟨(adaptive (fun z ↦ fixedRounds (d z) (pick z))).limit, ?_⟩
  intro z _ pk
  let s := pick z pk
  exact ⟨s.side, 0, s.p, s.r, s.watch, s.judge, rfl⟩

theorem known_tag (pick : Tags P bits m l d h) :
    Adaptive m (budget m l d h) (fixed d) (steadyTag pick) := by
  refine ⟨(adaptive_tag (fun z t ↦ fixedRounds (d z) (pick z t))).limit, ?_⟩
  intro z t pk
  let s := pick z t pk
  exact ⟨s.side, 0, s.p, s.r, s.watch, s.judge, rfl⟩

end Family

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Rejoin
