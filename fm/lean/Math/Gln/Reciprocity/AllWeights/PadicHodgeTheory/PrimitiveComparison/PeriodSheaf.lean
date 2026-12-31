import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.ComparisonMap
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PrimitiveComparison.MaximalRingQuotient
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.BaerLinearForms
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PrimitiveComparison.Main
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AlmostFiniteness.Main
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PrimitiveComparison.Lemmas

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

theorem reciprocityHypotheses_padicIntEmbedding : Base (io p) := Max.base _ coe_padicIntEmbedding mem_fix

theorem exists_div (h : PerfectTestObject p ⥤ Type) (k n i : ℕ) (y : Q.LL h i n) (b : Ainf p)
    (hb : b • (show FunctorExtGroup (ZZ h.Elements) (CategoryOfElements.π h ⋙ (cA p k n).F) i from Ext.comp y (Ext.mk₀ (uA h k n)) (add_zero i)) = 0) :
    ∃ z : Q.MM h i n, algebraMap (Ainf p) (AmaxRing p) b • (Q.uD h).U i n y = xiM p ^ k • z := by
  refine Max.div_of_rel (algebraMap (Ainf p) (AmaxRing p)) (CategoryOfElements.π h ⋙ (cA p k n).F) (onE h (AmaxModPowFunctor p n)) (xiM p ^ k)
    (fun c => Max.pow_regular (xiDivPrime_smul_regular c.1.toPf c.1.tp.td.1 n) k)
    (fun c a m => ∃ t, AA.mk c.1 k n t = a ∧ Max.wq c.1.toPf n t = m) ?_ ?_ ?_ ?_ ?_ (uA h k n) ((Q.uD h).u n)
    (fun c l => Max.exists_lift c.1 n l.down (AA.mk c.1 k n)) y b hb
  · intro c a
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective (I := WittIdealKerThetaPowSupPPow c.1 k n) a
    exact ⟨_, t, ht, rfl⟩
  · rintro c _ _ _ _ ⟨t, rfl, rfl⟩ ⟨t', rfl, rfl⟩
    exact ⟨t + t', map_add _ _ _, map_add _ _ _⟩
  · rintro c s _ _ ⟨t, rfl, rfl⟩
    exact ⟨WittVector.map c.1.s s * t, map_mul (AA.mk c.1 k n) _ _, Max.wq_map_mul_eq_smul _ n s t⟩
  · rintro c c' u _ _ ⟨t, rfl, rfl⟩
    exact ⟨WittVector.map u.1.f.f t, rfl, Max.wq_map_naturality u.1.f n t⟩
  · rintro c _ ⟨t, ht, rfl⟩
    exact Max.exists_pow_smul_eq_wq_of_mem_ker_pow_sup c.1 k n _ prime_mul_xiDivPrime t ((Ideal.Quotient.eq_zero_iff_mem (I := WittIdealKerThetaPowSupPPow c.1 k n)).1 ht)

theorem mem_J_of_smul {X : Scheme.{0}} {f : X ⟶ Spec (.of ℤ_[p])} {d : ℕ} (sp : UnitarySimilitudeShimura.SP d f) (k i c : ℕ) :
    ∃ e : ℕ, ∀ (n : ℕ) (x : PerfectRingCohomology.EtaleCohomologyModPower p (EtaleSheafToFunctor.GeometricFibre₂ f (φp p)) i n),
      (∀ j : ℕ, (p : ℤ_[p]) ^ j • EtaleSheafToFunctor.αf (f := f) (AlgClosureEmbCompletion p) i n x = 0 → n ≤ j + c) →
      ∀ b : Ainf p, b • alpha f k i n x = 0 → (p : Ainf p) ^ e * b ∈ (AinfSetting p).J k n := by
  obtain ⟨e, he⟩ := Max.mem_of_div reciprocityHypotheses_padicIntEmbedding sp i
  obtain ⟨e', he'⟩ := mem_J_of_mem (p := p) k e
  refine ⟨e' + c, fun n x hx b hb => ?_⟩
  obtain ⟨z, hz⟩ := exists_div (pt (io p) f) k n i (EtaleSheafToFunctor.αf (f := f) (AlgClosureEmbCompletion p) i n x) b hb
  rw [pow_add, mul_assoc]
  exact he' n _ (he n c _ hx b _ z hz)

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
