import Gln.GaussianModel.Foundations.SlidingFunctions.Purity.Conjugates
import Gln.GaussianModel.Foundations.SlidingFunctions.IntegerTraces.Consequences

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Rankin
open GaussianFoundations.Motives Systems Polynomial Matrix
open scoped Classical

theorem exists_rep {G : Type} [Group G] {H : Subgroup G} [H.FiniteIndex] {f : G → ℂ} (h : IsChar H f) : ∃ (n : Type) (_ : Fintype n) (_ : DecidableEq n)
    (π : G →* Matrix n n ℂ) (Λ : Matrix n n ℂ →+ ℂ), (∀ σ, (π σ).trace = induce H ⊤ f σ) ∧ ∀ σ, Λ (π σ) = f σ := by
  have cl := h.mem_classes
  obtain ⟨d, ρ, rfl⟩ := h
  let E σ := if h : σ ∈ H then ρ ⟨σ, h⟩ else 0
  have tr (σ) : ∑ i, E σ i i = char ρ σ := by by_cases i : σ ∈ H <;> simp [E, char, i, trace]
  have R (σ) := existsUnique_reps (σ := σ) (relIndex_ne_zero H ⊤) trivial
  obtain ⟨o, ⟨mo, io⟩, -⟩ := R 1
  refine ⟨_, inferInstance, inferInstance, (compRingEquiv (reps H ⊤) (Fin d) ℂ).toMonoidHom.comp ⟨⟨fun σ => of fun a b => E (a.1⁻¹ * σ * b), ?_⟩, fun σ τ => ?_⟩,
    .mk' (fun A => ∑ i, A (⟨o, mo⟩, i) (⟨o, mo⟩, i)) fun _ _ => Finset.sum_add_distrib, fun σ => ?_,
    fun σ => (tr _).trans (congrFun (conjugate_of_mem cl (g := o) (by simpa using io)) σ)⟩
  · ext a b : 1
    obtain rfl | ne := eq_or_ne a b
    · simpa [E, -map_one] using! map_one ρ
    · have : a.1⁻¹ * b ∉ H := fun k => ne (Subtype.ext ((R b).unique ⟨a.2, k⟩ ⟨b.2, by simp⟩))
      simp [E, ne, this]
  · ext a c : 1
    obtain ⟨b, ⟨m, k⟩, u⟩ := R (σ⁻¹ * a)
    replace k : a.1⁻¹ * σ * b ∈ H := by simpa using inv_mem k
    rw [mul_apply, Fintype.sum_eq_single ⟨b, m⟩ fun b' ne => ?_]
    · have e : a.1⁻¹ * (σ * τ) * c = a.1⁻¹ * σ * b * (b⁻¹ * τ * c) := by simp [mul_assoc]
      simp only [of_apply, e]
      by_cases i : b⁻¹ * τ * c ∈ H <;> simp [E, H.mul_mem_cancel_left k, k, i, ← map_mul]
    · have : a.1⁻¹ * σ * b' ∉ H := fun k => ne (Subtype.ext (u _ ⟨b'.2, by simpa using inv_mem k⟩))
      simp [E, this]
  · rw [induce_apply, ← Finset.sum_coe_sort, trace, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => tr (a.1⁻¹ * σ * a)

theorem sum_coeff_eq_zero {H : Subgroup GalQ} [H.FiniteIndex] {f : GalQ → ℂ} (h : IsChar H f) {Q : ℤ[X]} {σ} (m : Q.Monic)
    (e : eigen (induce H ⊤ f) σ = Q.aroots ℂ) (a b) : ∑ j ∈ .range (Q.natDegree + 1), Q.coeff j • f (a * σ ^ j * b) = 0 := by
  obtain ⟨n, _, _, π, Λ, t, l⟩ := exists_rep h
  rw [eigen_eq (s := (π σ).charpoly.roots) fun j => by simpa [← t, aroots] using Arithmetic.trace_pow ℂ (π σ) j] at e
  have : aeval (π σ) Q = 0 := by
    rw [← aeval_map_algebraMap ℂ, (IsAlgClosed.splits _).eq_prod_roots_of_monic (m.map _), ← aroots, ← e,
      ← (IsAlgClosed.splits _).eq_prod_roots_of_monic (charpoly_monic _), aeval_self_charpoly]
  have := congrArg (fun A => Λ (π a * A * π b)) this
  simpa only [aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, map_sum, mul_smul_comm, smul_mul_assoc, map_zsmul, ← map_pow, ← map_mul, l,
    mul_zero, zero_mul, map_zero] using this

variable {k : IntermediateField ℚ Qbar} [NumberField k] {p ℓ : ℕ} [Fact ℓ.Prime] {ι : ℚ_[ℓ] →+* ℂ} {M : Coefs ℓ} {w : ℤ} {σ : GalQ}
  [Calculus] [IntegerFacts]

theorem exists_charpoly {S : System ⊥ ℓ} (ι) (g : S.Good p) :
    ∃ Q : ℤ[X], Q.Monic ∧ Q.natDegree = S.r ∧ ¬(ℓ : ℤ) ∣ Q.coeff 0 ∧ ∀ σ, IsFrobMod p σ → eigen (S.char ι) σ = Q.aroots ℂ := by
  have f := (isFrobenius_frobOf g.prime).mod
  have m : frobOf p ^ 1 ∈ (⊥ : IntermediateField ℚ Qbar).fixingSubgroup := by simp
  obtain ⟨Q, e, -⟩ := IntegerFacts.charpoly_pow g f m
  have mo : Q.Monic := monic_of_injective (RingHom.injective_int _) (e ▸ charpoly_monic _)
  refine ⟨Q, mo, by simp [← mo.natDegree_map (Int.castRingHom ℚ_[ℓ]), ← e], ?_, fun σ h => ?_⟩
  · have := Traces.norm_det (S := S) ⟨_, m⟩
    rw [det_eq_sign_charpoly_coeff, e] at this
    exact Padic.norm_intCast_lt_one_iff.not.1 (Eq.not_lt (by simpa using this))
  · rw [eigen_congr ((g.isGood ι).frob_pow (isSystem_top S ι).isChar.mem_classes h f), ← pow_one (frobOf p), S.eigen_char ι ⟨_, m⟩, e,
      Polynomial.map_map, Subsingleton.elim (ι.comp _) (algebraMap ℤ ℂ)]

variable [Relations] [Cancellation ℓ]

theorem norm_eigen {S : System ⊥ ℓ} (h : OfWeight (S.char ι) w) (g : S.Good p) (f : IsFrobMod p σ) : ∀ z ∈ eigen (S.char ι) σ, ‖z‖ = radius p w := by
  intro z e
  obtain ⟨u, m, e⟩ := Multiset.mem_bind.1 ((S.isChar ι).eigen_eq_bind (σ := σ) (by simp) ▸ e)
  simpa using norm_map_eigen (j := 1) (z := z) m (h.of_mem (S.isChar ι) m) g f (by simp) (by simpa) 1

theorem exists_pure {S : System k ℓ} (of : M.IsModuleOfSystem S) (h : OfWeight (S.char ι) w) : ∃ Q, M.Pure (k.fixingSubgroup.index * S.r) (w / 2) Q ∧
    ∀ p σ, S.Good p → IsFrobMod p σ → eigen (induce k.fixingSubgroup ⊤ (S.char ι)) σ = (Q p).aroots ℂ := by
  obtain ⟨S', e, r, good⟩ := exists_induced S ι
  have h' : OfWeight (S'.char ι) w := e ▸ h.induce
  choose! Q mo deg unit roots using fun p (g : S'.Good p) => exists_charpoly ι g
  have G {p} (g : M.Good p) := good ((Links.coefs_good of).1 g)
  refine ⟨Q, ⟨fun g => mo _ (G g), fun g => r ▸ deg _ (G g), fun g => unit _ (G g), fun g => ?_, fun {p σ} g f => ?_⟩,
    fun p σ g f => e ▸ roots p (good g) σ f⟩
  · have f := (isFrobenius_frobOf g.prime).mod
    exact roots _ (G g) _ f ▸ norm_eigen h' (G g) f
  refine toLin'.map_eq_zero_iff.1 (LinearMap.ext_on_range M.span_f fun b => M.faithful _ fun a => PadicInt.coe_eq_zero.1 (ι.injective ?_))
  have t (j : ℕ) : (M.type 0 ᵥ* M.act a ⬝ᵥ (M.act σ ^ j) *ᵥ M.act b *ᵥ M.f : ℤ_[ℓ]) = S.f (a * σ ^ j * b) := by
    rw [← of]; simp [Coefs.form, dotProduct_mulVec, mul_assoc]
  simp only [toLin'_apply, aeval_eq_sum_range, sum_mulVec, smul_mulVec, dotProduct_sum, dotProduct_smul]
  simp only [zsmul_eq_mul, PadicInt.coe_sum, PadicInt.coe_mul, PadicInt.coe_intCast, t]
  simpa [System.char] using sum_coeff_eq_zero (S.isChar ι) (mo p (G g)) (e ▸ roots p (G g) σ f.mod) a b

end GaussianFoundations.SlidingFunctions.Rankin
