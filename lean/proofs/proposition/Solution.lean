-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S3.Combinatorics.Partitions.SaganSundaramMobiusEquivalence

private noncomputable def saganSundaramFreshMu {P : Type*} [Finite P]
    (order : PartialOrder P) (decEq : DecidableEq (WithBot P))
    (x y : WithBot P) : ℤ :=
  letI := order
  letI := decEq
  letI : Finite (WithBot P) := by
    let _ := Fintype.ofFinite P
    exact Finite.of_injective (fun z : WithBot P => (show Option P from z))
      (fun _ _ h => h)
  letI : LocallyFiniteOrder (WithBot P) := .ofFiniteIcc (fun _ _ => Set.toFinite _)
  IncidenceAlgebra.mu ℤ x y

private theorem saganSundaramFreshMu_congr {P : Type*} [Finite P]
    {p q : PartialOrder P} {dp dq : DecidableEq (WithBot P)} {x y : WithBot P}
    (hle : p.toPreorder.toLE.le = q.toPreorder.toLE.le) :
    saganSundaramFreshMu p dp x y = saganSundaramFreshMu q dq x y := by
  have horder : p = q := by
    have hlt : p.toPreorder.toLT.lt = q.toPreorder.toLT.lt := by
      funext a b
      apply propext
      calc
        _ ↔ p.toPreorder.toLE.le a b ∧ ¬p.toPreorder.toLE.le b a :=
          p.toPreorder.lt_iff_le_not_ge a b
        _ ↔ q.toPreorder.toLE.le a b ∧ ¬q.toPreorder.toLE.le b a := by rw [hle]
        _ ↔ _ := (q.toPreorder.lt_iff_le_not_ge a b).symm
    rcases p with ⟨⟨⟨ple⟩, ⟨plt⟩, _, _, _⟩, _⟩
    rcases q with ⟨⟨⟨qle⟩, ⟨qlt⟩, _, _, _⟩, _⟩
    change ple = qle at hle
    change plt = qlt at hlt
    subst qle
    subst qlt
    rfl
  have hdec : dp = dq := by
    funext a b
    exact Subsingleton.elim _ _
  subst q
  subst dq
  rfl

private theorem saganSundaramOrderedNumber_eq (d m : ℕ) :
    saganSundaramOrderedNumber d m = SaganMobius.CutChain.orderedNumber d m := by
  unfold saganSundaramOrderedNumber SaganMobius.CutChain.orderedNumber
    saganSundaramOrderedMobius SaganMobius.CutChain.number
  by_cases hs : (Finset.univ : Finset (Fin (d * m))).Nonempty
  · simp only [if_pos hs] <;>
      first
      | with_unfolding_all rfl
      | with_unfolding_all apply saganSundaramFreshMu_congr
        all_goals first
          | with_unfolding_all rfl
          | exact Classical.decEq _
  · simp only [if_neg hs]

theorem wishpool_solution : wishpool_target_prop := by
  intro d hd
  have hunordered (m : ℕ) :
      saganSundaramUnorderedNumber d m = SaganMobius.CutChain.unorderedNumber d m := by
    with_unfolding_all rfl
  have hA (m : ℕ) : saganSundaramA d m = SaganSundaram.A d m :=
    Fintype.card_congr (Equiv.refl _)
  have hB (m : ℕ) : saganSundaramB d m = SaganSundaram.B d m :=
    Fintype.card_congr (Equiv.refl _)
  simpa only [SaganSundaram.signedA, SaganSundaram.signedB,
    ← saganSundaramOrderedNumber_eq, ← hunordered, ← hA, ← hB] using
    SaganSundaram.question_2_5_exact hd
