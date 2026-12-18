-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S3.Combinatorics.Partitions.SaganSundaramMobiusEquivalence

private theorem saganSundaramOrderedNumber_eq (d m : ℕ) :
    saganSundaramOrderedNumber d m = SaganMobius.CutChain.orderedNumber d m := by
  unfold saganSundaramOrderedNumber SaganMobius.CutChain.orderedNumber
    saganSundaramOrderedMobius SaganMobius.CutChain.number
  by_cases hs : (Finset.univ : Finset (Fin (d * m))).Nonempty
  · simp only [if_pos hs]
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
