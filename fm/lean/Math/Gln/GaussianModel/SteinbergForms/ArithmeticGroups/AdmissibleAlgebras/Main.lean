import Gln.GaussianModel.SteinbergForms.Statement.Algebra
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.SimpleAlgebra
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.AdmissibleAlgebras.CyclicPresentation
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.AdmissibleAlgebras.AbelianFields

namespace SteinbergForms
open NumberField IsDedekindDomain Hasse
open GaussianFoundations.Ideles (Place)

namespace Hasse
variable [Base]

theorem exists_param : ∃ a : F, ∀ v : Place F, ((ℓ : 𝓞 F) ∉ v.asIdeal → IsNormAt M v a) ∧
    ((ℓ : 𝓞 F) ∈ v.asIdeal → ord (bar F • v) a = -ord v a ∧ (ord v a = -1 ∨ ord v a = 1)) := by
  classical
  have := generates.isCyclic
  have z := (Fact.out : ℓ.Prime).ne_zero
  have (T : Finset (Place F)) : ∃ a : F, a ≠ 0 ∧ (∀ v : Place F, (ℓ : 𝓞 F) ∉ v.asIdeal → IsNormAt M v a) ∧
      ∀ v : Place F, (ℓ : 𝓞 F) ∈ v.asIdeal → ord (bar F • v) a = -ord v a ∧ (ord v a = -1 ∨ ord v a = 1 ∨ ord v a = 0 ∧ v ∉ T) := by
    induction T using Finset.induction with
    | empty => exact ⟨1, by simp [IsNorm.one]⟩
    | insert v T _ ih =>
      obtain ⟨a, a0, norm, h⟩ := ih
      by_cases k : (ℓ : 𝓞 F) ∈ v.asIdeal ∧ ord v a = 0
      swap; exact ⟨a, a0, norm, fun u m => by have := h u m; clear h; grind⟩
      obtain ⟨b, x, y, rest⟩ := exists_quotient M (bar F) (isFrobenius.smul_ne k.1 bar_ne_one) z
      have b0 : b ≠ 0 := by rintro rfl; simp at x
      refine ⟨a * b, mul_ne_zero a0 b0, fun u m => (norm u m).mul (rest u (fun e => m (e ▸ k.1)) fun e => m (e ▸ nat_mem_smul.2 k.1)).1, fun u m => ?_⟩
      simp only [ord_mul a0 b0]
      obtain rfl | p := eq_or_ne u v
      · simp [(h u m).1, k, x, y]
      obtain rfl | q := eq_or_ne u (bar F • v)
      · simp [(h v k.1).1, k, x, y]
      rw [(rest u p q).2 m, (rest (bar F • u) (by rintro rfl; simp at q) (by simpa)).2 (nat_mem_smul.2 m)]
      simpa [p] using h u m
  obtain ⟨a, -, n, h⟩ := this (finite_over F z).toFinset
  exact ⟨a, fun v => ⟨n v, fun m => by simpa [m] using h v m⟩⟩

theorem exists_presentation : ∃ (D : Type) (_ : DivisionRing D) (_ : Algebra F D), Algebra.IsCentral F D ∧ Module.finrank F D = n ^ 2 ∧
    Nonempty (Statement.Presentation n ℓ F D) := by
  obtain ⟨a, h⟩ := exists_param
  choose norm opp ram using h
  obtain ⟨v, m, e⟩ : ∃ v : Place F, (ℓ : 𝓞 F) ∈ v.asIdeal ∧ ord v a = 1 :=
    have ⟨v, h⟩ := exists_over F ℓ
    (ram v h).elim (fun e => ⟨bar F • v, nat_mem_smul.2 h, by rw [opp v h, e]; rfl⟩) (⟨v, h, ·⟩)
  obtain ⟨D, _, _, _, rfl⟩ := exists_cyclic (fun v => (em' _).imp (norm v) fun m => ⟨m, ram v m⟩) m e
  have z := Cyclic.param_ne_zero (B := D)
  have z' := (map_ne_zero (bar F)).2 z
  refine ⟨D, _, _, inferInstance, Cyclic.finrank_eq, ⟨Fact.out, M, ofM, finrank_M, frob, orderOf_frob, frob_spec, _, _, Cyclic.gen_mul, Cyclic.gen_pow,
    fun v m => ?_, fun v m => (valuation_eq (mul_ne_zero z z')).trans ?_, fun v m => nonempty_splitting (Alg.equivOf (splits_iff.2 (norm v m)).some).symm.toAlgHom⟩⟩
  · rw [valuation_eq z]; obtain e | e := ram v m <;> simp only [e, neg_neg, true_or, or_true]
  · rw [ord_mul z z', ord_bar, opp v m]; simp

end Hasse

theorem Statement.exists_admissible {n ℓ N : ℕ} (h : 3 ≤ n) (p : ℓ.Prime) (z : N ≠ 0) (ω : DirichletCharacter ℂ N) (one : ω ℓ = 1) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : IsCMField F) (D : Type) (_ : DivisionRing D) (_ : Algebra F D),
      Admissible n F D ∧ Nonempty (Presentation n ℓ F D) ∧ ∀ᶠ v : HeightOneSpectrum (𝓞 F) in .cofinite, ω v.asIdeal.absNorm = 1 := by
  have := NeZero.mk z
  have := Fact.mk p
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨F, _, _, ab, imag, deg, ⟨I⟩, -, char⟩ := exists_fields ℓ m.succ_pos {ℓ} (by simpa) (by simp) ω (by simpa)
  have : IsTotallyComplex F := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.1 fun r => by
    obtain ⟨x, d, z, e⟩ := imag
    simpa [← map_pow, e, z] using sq_nonneg (InfinitePlace.embedding_of_isReal r x)⟩
  obtain ⟨D, _, a, c, d, P⟩ := @exists_presentation (I.base (by omega) imag (exists_over F ℓ).choose_spec)
  exact ⟨F, _, _, inferInstance, D, _, a, ⟨h, c, d, inferInstance, ab, imag, deg, ℓ, P⟩, P, (finite_over F z).eventually_cofinite_notMem.mono char⟩

end SteinbergForms
