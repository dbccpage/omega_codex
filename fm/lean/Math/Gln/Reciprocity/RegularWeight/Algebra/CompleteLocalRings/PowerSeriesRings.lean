import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.Regular.RegularSequence
import Gln.Reciprocity.RegularWeight.Families.PatchedFunctor.VariableIdeals
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPowerSeries

noncomputable section
namespace ReciprocityAssembly
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def powerSeriesVariableInclusion {q r h : ℕ} (e : Fin q ⊕ Fin r ⊕ Unit ≃ Fin h) : PS E q →ₐ[OE E] PS E h :=
  MvPowerSeries.rename (fun i => e (Sum.inl i))

namespace T
def PowerSeriesGeneratorsDense : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {q r h : ℕ} (e : Fin q ⊕ Fin r ⊕ Unit ≃ Fin h)
  (a : Fin r → OE E), FiniteDimensional ℚ_[l] E → (∀ i, ‖((a i : OE E) : Ql l)‖ < 1) →
  (∀ (x : PS E h) (K : ℕ), ∃ x' ∈ Algebra.adjoin (OE E)
      (Set.range (fun i : Fin q => (X (e (Sum.inl i)) : PS E h)) ∪
        Set.range (fun i : Fin r => (X (e (Sum.inr (Sum.inl i))) - C (a i) : PS E h)) ∪
        {(X (e (Sum.inr (Sum.inr ()))) : PS E h)}),
      x - x' ∈ maximalIdeal (PS E h) ^ K) ∧
  ∀ (s : PS E q) (K : ℕ), ∃ s' ∈ Algebra.adjoin (OE E) (Set.range (X : Fin q → PS E q)),
    s - s' ∈ maximalIdeal (PS E q) ^ K

def PowerSeriesUniversalProperty₂ : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} {q r h : ℕ} (e : Fin q ⊕ Fin r ⊕ Unit ≃ Fin h)
  (a : Fin r → OE E), FiniteDimensional ℚ_[l] E → (∀ i, ‖((a i : OE E) : Ql l)‖ < 1) →
  ∀ (B : CompleteNoetherianLocalAlgebra E) (φ : PS E q →ₐ[OE E] B.R) (σv : Fin r → B.R) (yv : B.R),
    (∀ i, σv i ∈ maximalIdeal B.R) → yv ∈ maximalIdeal B.R →
    ∃ ψ : PS E h →ₐ[OE E] B.R, ψ.comp (powerSeriesVariableInclusion e) = φ ∧
      (∀ i, ψ (X (e (Sum.inr (Sum.inl i))) - C (a i)) = σv i) ∧ ψ (X (e (Sum.inr (Sum.inr ())))) = yv

def PowerSeriesMapExistsUnique : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} (q : ℕ), FiniteDimensional ℚ_[l] E →
  ∀ B : CompleteNoetherianLocalAlgebra E, (∀ x : Fin q → maximalIdeal B.R, ∃ φ : PS E q →ₐ[OE E] B.R, ∀ i, φ (X i) = x i) ∧
    ∀ f f' : PS E q →ₐ[OE E] B.R, (∀ i, f (X i) = f' (X i)) → f = f'

def PowerSeriesCohenMacaulay : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} (q : ℕ), FiniteDimensional ℚ_[l] E →
  ∀ 𝔭 : Ideal (PS E q), 𝔭.IsPrime → ∃ s : List (PS E q), (∀ x ∈ s, x ∈ 𝔭) ∧
    (s.length : ℕ∞) = 𝔭.height ∧ RingTheory.Sequence.IsWeaklyRegular (PS E q) s

def VariablesIdealWeaklyRegular : Prop := ∀ {l : ℕ} [Fact l.Prime] {E : Cf l} (q : ℕ),
  ∃ s : List (PS E q), Ideal.ofList s = Ideal.span (Set.range (X : Fin q → PS E q)) ∧
    RingTheory.Sequence.IsWeaklyRegular (PS E q) s
end T
end ReciprocityAssembly
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPowerSeries LocalLiftingRing.A

noncomputable section
namespace ReciprocityAssembly
namespace PowerSeriesUniversalProperty
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {σ : Type} [Finite σ]

theorem uniq (fd : FiniteDimensional ℚ_[l] E) (A : CompleteNoetherianLocalAlgebra E)
    (f f' : MvPowerSeries σ (OE E) →ₐ[OE E] A.R) (h : ∀ i, f (X i) = f' (X i)) : f = f' := by
  refine AlgHom.ext fun (r : MvPowerSeries σ (OE E)) => haus_eq (I := maximalIdeal A.R) fun N => ?_
  have h1 := Ideal.pow_right_mono variableIdeal_le_maximalIdeal N (tail r N)
  let ι := IsScalarTower.toAlgHom (OE E) (MvPolynomial σ (OE E)) (MvPowerSeries σ (OE E))
  have h2 : AlgHom.comp f ι = AlgHom.comp f' ι := MvPolynomial.algHom_ext fun i => by
    have : ι (MvPolynomial.X i) = X i := MvPolynomial.coe_X i
    exact (congrArg f this).trans ((h i).trans (congrArg f' this).symm)
  have h3 := Ideal.le_comap_pow f N
    (Ideal.pow_right_mono (J := (maximalIdeal A.R).comap f) (fun _ => map_max (R := mvPowerSeriesCompleteLocal fd σ) f) N h1)
  have h4 := Ideal.le_comap_pow f' N
    (Ideal.pow_right_mono (J := (maximalIdeal A.R).comap f') (fun _ => map_max (R := mvPowerSeriesCompleteLocal fd σ) f') N h1)
  have h5 := sub_mem (Ideal.mem_comap.1 h3) (Ideal.mem_comap.1 h4)
  have h6 : f (algebraMap (MvPolynomial σ (OE E)) (MvPowerSeries σ (OE E)) (truncTotal N r)) =
    f' (algebraMap (MvPolynomial σ (OE E)) (MvPowerSeries σ (OE E)) (truncTotal N r)) :=
    AlgHom.congr_fun h2 _
  erw [map_sub f, map_sub f', h6] at h5
  simpa using h5

theorem exist (A : CompleteNoetherianLocalAlgebra E) (a : σ → A.R) (ha : ∀ i, a i ∈ maximalIdeal A.R) :
    ∃ f : MvPowerSeries σ (OE E) →ₐ[OE E] A.R, ∀ i, f (X i) = a i := by
  have := A.complete
  have hle : ∀ N, MvPolynomial.idealOfVars σ (OE E) ^ N ≤
      (maximalIdeal A.R ^ N).comap (MvPolynomial.aeval (R := OE E) a) := fun N =>
    le_trans (Ideal.pow_right_mono
      (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by simpa using ha i)) N)
      (Ideal.le_comap_pow _ N)
  let F : ∀ N, MvPowerSeries σ (OE E) →ₐ[OE E] A.R ⧸ maximalIdeal A.R ^ N := fun N =>
    (Ideal.quotientMapₐ _ _ (hle N)).comp ((truncTotalAlgHom σ (OE E) N).restrictScalars _)
  have hF : ∀ {m N : ℕ} (h : m ≤ N),
      (Ideal.Quotient.factorₐ (OE E) (Ideal.pow_le_pow_right h)).comp (F N) = F m :=
    fun {m N} h => AlgHom.ext fun p => Ideal.Quotient.eq.2 (by
      have := hle m (truncTotal_sub_truncTotal_mem_pow_idealOfVars h le_rfl p)
      simpa using this)
  refine ⟨IsAdicComplete.liftAlgHom _ F hF, fun i => haus_eq (I := maximalIdeal A.R) fun N => ?_⟩
  refine Ideal.Quotient.eq.1 ((IsAdicComplete.mk_liftAlgHom _ F hF N (X i)).trans ?_)
  have := (truncTotalAlgHom σ (OE E) N).commutes (MvPolynomial.X i)
  rw [alg_eq, MvPolynomial.coe_X] at this
  change Ideal.quotientMapₐ _ _ (hle N) (truncTotalAlgHom σ (OE E) N (X i)) = _
  rw [this]
  exact congrArg (Ideal.Quotient.mk _) (MvPolynomial.aeval_X a i)

theorem powerSeries_map_existsUnique_holds : T.PowerSeriesMapExistsUnique := fun _ fd B =>
  ⟨fun x => exist B (fun i => (x i : B.R)) fun i => (x i).2, uniq fd B⟩

theorem X_max (fd : FiniteDimensional ℚ_[l] E) (B : CompleteNoetherianLocalAlgebra E) (φ : MvPowerSeries σ (OE E) →ₐ[OE E] B.R) (i : σ) :
    φ (X i) ∈ maximalIdeal B.R :=
  map_max (R := mvPowerSeriesCompleteLocal fd σ) φ (mem_max.2 (by simp))

theorem auxiliary_property : T.PowerSeriesUniversalProperty₂ := by
  intro l _ E q r h e a fd ha B φ σv yv hσ hy
  let b : Fin h → B.R := fun j => Sum.elim (fun i => φ (X i))
    (Sum.elim (fun i => σv i + algebraMap (OE E) B.R (a i)) (fun _ => yv)) (e.symm j)
  have hb : ∀ j, b j ∈ maximalIdeal B.R := fun j => by
    rcases hj : e.symm j with i | i | u
    · simp only [b, hj, Sum.elim_inl]; exact X_max fd B φ i
    · simp only [b, hj, Sum.elim_inr, Sum.elim_inl]; exact add_mem (hσ i) (B.lam _ (ha i))
    · simp only [b, hj, Sum.elim_inr]; exact hy
  obtain ⟨ψ, hψ⟩ := exist B b hb
  have hC : ∀ o : OE E, ψ (C o) = algebraMap (OE E) B.R o := fun o => by
    simpa [MvPowerSeries.algebraMap_apply] using ψ.commutes o
  refine ⟨ψ, uniq fd B _ _ fun i => ?_, fun i => ?_, ?_⟩
  · simp [powerSeriesVariableInclusion, MvPowerSeries.rename_X, hψ, b]
  · rw [map_sub, hψ, hC]; simp [b]
  · rw [hψ]; simp [b]
end PowerSeriesUniversalProperty
end ReciprocityAssembly
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing MvPowerSeries LocalLiftingRing.A

noncomputable section
namespace ReciprocityAssembly
namespace PowerSeriesDensity
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {σ : Type} [Finite σ]

omit [Finite σ] in
theorem poly_mem (S : Subalgebra (OE E) (MvPowerSeries σ (OE E))) (hS : ∀ j, (X j : MvPowerSeries σ (OE E)) ∈ S)
    (p : MvPolynomial σ (OE E)) : (p : MvPowerSeries σ (OE E)) ∈ S := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.coe_C]
    simpa [MvPowerSeries.algebraMap_apply] using S.algebraMap_mem c
  | add p q hp hq => rw [MvPolynomial.coe_add]; exact S.add_mem hp hq
  | mul_X p j hp => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X]; exact S.mul_mem hp (hS j)

theorem dense (S : Subalgebra (OE E) (MvPowerSeries σ (OE E))) (hS : ∀ j, (X j : MvPowerSeries σ (OE E)) ∈ S)
    (x : MvPowerSeries σ (OE E)) (K : ℕ) : ∃ x' ∈ S, x - x' ∈ maximalIdeal (MvPowerSeries σ (OE E)) ^ K :=
  ⟨_, poly_mem S hS (truncTotal K x), Ideal.pow_right_mono variableIdeal_le_maximalIdeal K (by simpa [alg_eq] using tail x K)⟩

theorem powerSeries_generators_dense_holds : T.PowerSeriesGeneratorsDense := by
  intro l _ E q r h e a _ _
  refine ⟨fun x K => dense _ (fun j => ?_) x K, fun s K => dense _ (fun j => Algebra.subset_adjoin (Set.mem_range_self j)) s K⟩
  rcases hj : e.symm j with i | i | u
  · rw [← e.apply_symm_apply j, hj]; exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, rfl⟩))
  · rw [← e.apply_symm_apply j, hj, ← sub_add_cancel (X (e (Sum.inr (Sum.inl i)))) (C (a i))]
    refine Subalgebra.add_mem _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))) ?_
    convert Subalgebra.algebraMap_mem _ (a i) using 1
    simp [MvPowerSeries.algebraMap_apply]
  · rw [← e.apply_symm_apply j, hj]; exact Algebra.subset_adjoin (Or.inr rfl)

theorem variablesIdeal_weaklyRegular : T.VariablesIdealWeaklyRegular := by
  intro l _ E q
  refine ⟨(List.finRange q).map X, ?_, Classicality.VariablesWeaklyRegular.isWeaklyRegular_map_X _ fun i hi => ?_⟩
  · unfold Ideal.ofList
    congr 1
    ext x
    simp
  · simp only [List.length_finRange] at hi
    rw [List.getElem_finRange]
    intro hm
    rw [List.mem_take_iff_getElem] at hm
    obtain ⟨j, hj, hj'⟩ := hm
    rw [List.getElem_finRange] at hj'
    have := congrArg Fin.val hj'
    simp at this
    omega
end PowerSeriesDensity
end ReciprocityAssembly
end
end
