import Mathlib

open Finset

/-- Proper cumulative unions of consecutive blocks, ordered by deleting cuts. -/
abbrev SaganSundaramCutChain {α : Type*} [DecidableEq α] (d : ℕ) (s : Finset α) :=
  { c : (Finset (Finset α))ᵒᵈ //
    (∀ a ∈ (OrderDual.ofDual c), a.Nonempty ∧ a ⊂ s ∧ d ∣ a.card) ∧
    (∀ a ∈ (OrderDual.ofDual c), ∀ b ∈ (OrderDual.ofDual c), a ⊆ b ∨ b ⊆ a) }

instance {α : Type*} [DecidableEq α] {d : ℕ} {s : Finset α} :
    PartialOrder (SaganSundaramCutChain d s) :=
  inferInstanceAs (PartialOrder (Subtype _))

noncomputable instance {α : Type*} [DecidableEq α] {d : ℕ} {s : Finset α} :
    DecidableEq (SaganSundaramCutChain d s) :=
  Classical.decEq _

instance {α : Type*} [DecidableEq α] [Finite α] {d : ℕ} {s : Finset α} :
    Finite (SaganSundaramCutChain d s) := by
  let _ := Fintype.ofFinite α
  exact Finite.of_injective (fun c : SaganSundaramCutChain d s => OrderDual.ofDual c.val)
    (fun _ _ h => Subtype.ext h)

instance {α : Type*} [DecidableEq α] {d : ℕ} {s : Finset α} :
    OrderTop (SaganSundaramCutChain d s) where
  top := ⟨OrderDual.toDual (∅ : Finset (Finset α)), by simp⟩
  le_top _ := empty_subset _

/-- Unordered partitions use the refinement order of finite set partitions. -/
abbrev SaganSundaramDivisible {α : Type*} [DecidableEq α] (d : ℕ) (s : Finset α) :=
  {p : Finpartition s // ∀ b ∈ p.parts, d ∣ b.card}

noncomputable instance {α : Type*} [DecidableEq α] {d : ℕ} {s : Finset α} :
    DecidableEq (SaganSundaramDivisible d s) :=
  Classical.decEq _

instance {α : Type*} [DecidableEq α] [Fintype α] {d : ℕ} {s : Finset α} :
    Finite (SaganSundaramDivisible d s) :=
  inferInstanceAs (Finite (Subtype _))

def saganSundaramUnorderedTop {α : Type*} [DecidableEq α] {d : ℕ} {s : Finset α}
    (hs : s.Nonempty) (hd : d ∣ s.card) : SaganSundaramDivisible d s :=
  ⟨Finpartition.indiscrete hs.ne_empty, by simpa⟩

noncomputable local instance saganSundaramFreshFinite {P : Type*} [Finite P] :
    Finite (WithBot P) := by
  let _ := Fintype.ofFinite P
  exact Finite.of_injective (fun (x : WithBot P) => (show Option P from x)) (fun _ _ h => h)

noncomputable local instance saganSundaramFreshIntervals {P : Type*}
    [PartialOrder P] [Finite P] : LocallyFiniteOrder (WithBot P) :=
  .ofFiniteIcc (fun _ _ => Set.toFinite _)

/-- The empty ordered carrier has Möbius number one. -/
noncomputable def saganSundaramOrderedMobius {α : Type*} [DecidableEq α] [Fintype α]
    (d : ℕ) (s : Finset α) : ℤ :=
  if s.Nonempty then
    IncidenceAlgebra.mu ℤ (⊥ : WithBot (SaganSundaramCutChain d s)) (⊤ : SaganSundaramCutChain d s)
  else 1

noncomputable def saganSundaramUnorderedMobius {α : Type*} [DecidableEq α] [Fintype α]
    {d : ℕ} {s : Finset α} (hs : s.Nonempty) (hd : d ∣ s.card) : ℤ :=
  IncidenceAlgebra.mu ℤ (⊥ : WithBot (SaganSundaramDivisible d s))
    (saganSundaramUnorderedTop hs hd)

noncomputable def saganSundaramOrderedNumber (d m : ℕ) : ℤ :=
  saganSundaramOrderedMobius d (univ : Finset (Fin (d * m)))

noncomputable def saganSundaramUnorderedNumber (d m : ℕ) : ℤ :=
  if h : 0 < d * m then
    saganSundaramUnorderedMobius (d := d)
      (show (univ : Finset (Fin (d * m))).Nonempty from ⟨⟨0, h⟩, mem_univ _⟩)
      (by simp)
  else 0

/-- A descent at a one-based position between two entries. -/
def saganSundaramDescent {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) : Prop :=
  ∃ h : 0 < k ∧ k < n, p ⟨k, h.2⟩ < p ⟨k - 1, by omega⟩

def saganSundaramPattern (d m k : ℕ) : Prop :=
  0 < k ∧ k < d * m ∧ d ∣ k

def saganSundaramExact {n : ℕ} (d m : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ k, saganSundaramDescent p k ↔ saganSundaramPattern d m k

abbrev SaganSundaramWords (d m n : ℕ) :=
  {p : Equiv.Perm (Fin n) // saganSundaramExact d m p}

noncomputable instance (d m n : ℕ) : Fintype (SaganSundaramWords d m n) := by
  classical exact Fintype.ofFinite _

noncomputable def saganSundaramA (d m : ℕ) : ℕ :=
  Fintype.card (SaganSundaramWords d m (d * m))

noncomputable def saganSundaramB (d m : ℕ) : ℕ :=
  Fintype.card (SaganSundaramWords d m (d * m - 1))

/-- Sagan–Sundaram, arXiv:2506.23355v3, Question 2.5. -/
def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 0 < d →
    ((∀ m : ℕ, 0 < m →
        saganSundaramOrderedNumber d m = (-1 : ℤ) ^ m * (saganSundaramA d m : ℤ)) ↔
     (∀ m : ℕ, 0 < m →
        saganSundaramUnorderedNumber d m = (-1 : ℤ) ^ m * (saganSundaramB d m : ℤ)))
