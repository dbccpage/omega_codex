import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Torus
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Basic

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open GaussianFoundations.Motives Systems Filter Topology Set
variable {ℓ : ℕ} [prime : Fact ℓ.Prime]

theorem eq_of_pow_eq {O : Type} [CommRing O] [IsDomain O] [CharZero O] (h : ¬IsUnit (ℓ : O)) {n : ℕ} (pos : 0 < n) :
    InjOn (· ^ n) (MonoidHom.mker (Ideal.Quotient.mk (.span {(ℓ * ℓ : O)})) : Set O) := by
  induction n using induction_on_primes with
  | zero => cases pos
  | one => simp [InjOn]
  | prime_mul q n p ih =>
    intro a (i : _ = _) b (j : _ = _) e
    have e : a ^ q = b ^ q := ih (Nat.pos_of_mul_pos_left pos) (by simp [i]) (by simp [j]) (by simpa [pow_mul] using e)
    refine sub_eq_zero.1 ((mul_eq_zero.1 ((geom_sum₂_mul a b q).trans (sub_eq_zero.2 e))).resolve_left fun z => h ?_)
    have d : (ℓ * ℓ : O) ∣ q := (Ideal.Quotient.eq_zero_iff_dvd ..).1 (by simpa [i, j] using congr(Ideal.Quotient.mk (.span {(ℓ * ℓ : O)}) $z))
    obtain rfl | ne := eq_or_ne ℓ q
    · exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left (Nat.cast_ne_zero.2 p.ne_zero)).1 (by simpa using d))
    · exact (((Nat.coprime_primes prime.1 p).2 ne).cast (R := O)).isUnit_of_dvd (dvd_of_mul_left_dvd d)

theorem exists_neat_open_subgroup {ι : ℚ_[ℓ] →+* ℂ} {H f} (h : IsSystem ι H f) : ∃ N ≤ H, IsOpen (N : Set GalQ) ∧ N.Normal ∧
    ∃ A : Submonoid ℂ, HasNoRootOfUnityRatio A ∧ ∀ σ ∈ N, ∀ z ∈ eigen f σ, z ∈ A := by
  obtain ⟨k, _, S, rfl, rfl⟩ := h
  let _ : Algebra ℤ_[ℓ] ℂ := (ι.comp PadicInt.Coe.ringHom).toAlgebra
  have : FaithfulSMul ℤ_[ℓ] ℂ := (faithfulSMul_iff_algebraMap_injective ..).2 (ι.injective.comp Subtype.val_injective)
  let O := integralClosure ℤ_[ℓ] ℂ
  have nonunit : ¬IsUnit (ℓ : O) := fun h => PadicInt.p_nonunit (p := ℓ) (isUnit_of_map_unit (algebraMap _ O) _ (by simpa using h))
  have near : ∀ᶠ σ in 𝓝 1, ∀ i j, ‖(S.ρ σ - 1) i j / (ℓ * ℓ)‖ < 1 := eventually_all.2 fun i => eventually_all.2 fun j =>
    (((S.ρ.continuous.sub continuous_const).matrix_elem i j).div_const _).norm.continuousAt.eventually_lt_const (by simp)
  obtain ⟨E, _, _, sub⟩ := GalQ.exists_field (k.fixingSubgroup_isOpen.isOpenMap_subtype_val.image_mem_nhds near)
  refine ⟨E.fixingSubgroup, sub.trans (Subtype.coe_image_subset ..), E.fixingSubgroup_isOpen, inferInstance,
    (MonoidHom.mker (Ideal.Quotient.mk (.span {(ℓ * ℓ : O)}))).map O.val, ?_, fun σ m z e => ?_⟩
  · rintro n pos _ ⟨a, i, rfl⟩ _ ⟨b, j, rfl⟩ e
    rw [eq_of_pow_eq nonunit pos i j (Subtype.ext e)]
  obtain ⟨σ, small, rfl⟩ := sub m
  have ne := prime.1.ne_zero
  let B : Matrix (Fin S.r) (Fin S.r) ℤ_[ℓ] := .of fun i j => ⟨_, (small i j).le⟩
  have int : IsIntegral ℤ_[ℓ] ((z - 1) / (ℓ * ℓ)) := by
    have := (Polynomial.isRoot_of_mem_roots (S.eigen_char ι σ ▸ e)).eq_zero
    refine ⟨_, B.charpoly_monic, ?_⟩
    rw [← Polynomial.eval_map]
    rw [← Matrix.charpoly_map, Matrix.eval_charpoly] at this ⊢
    refine .trans (congrArg _ ?_) ((Matrix.det_smul _ (ℓ * ℓ : ℂ)⁻¹).trans (mul_eq_zero_of_right _ this))
    ext i j
    change _ - ι ((S.ρ σ - 1) i j / (ℓ * ℓ)) = _
    by_cases e : i = j <;> simp [e] <;> ring
  exact ⟨1 + ℓ * ℓ * ⟨_, int⟩, by simp [-map_natCast, -map_mul, map_mul _ (ℓ * ℓ : O)], by simp [mul_div_cancel₀, ne]⟩

end GaussianFoundations.SlidingFunctions.Packets
