import Gln.GaussianModel.SteinbergForms.Definite.FarClasses.Rank

noncomputable section
namespace SteinbergForms.Definite.Far
open GaussianFoundations Filter Topology Matrix Crossing Actual Module Submodule

theorem rank_ofReal_le {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) : (A.map Complex.ofReal).rank ≤ A.rank := by
  let b := finBasis ℝ A.mulVecLin.range
  have e : LinearMap.toMatrix b (Pi.basisFun ..) (Submodule.subtype _) * LinearMap.toMatrix (Pi.basisFun ..) b A.mulVecLin.rangeRestrict = A :=
    (LinearMap.toMatrix_comp ..).symm.trans (LinearMap.toMatrix'_toLin' A)
  refine le_of_eq_of_le (congrArg Matrix.rank ((congrArg (·.map Complex.ofRealHom) e.symm).trans Matrix.map_mul)) ((rank_mul_le_left ..).trans (rank_le_width _))

variable [Datum]
variable {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} {U : Wide} {H : Classes U C} {𝓘 : Pool U} {e : LeafGroup → ℝ} {Λ : LanglandsGroupTheory.Labels C.N F}

theorem Vectors.mem_range (V : Vectors H 𝓘) {ι : Type} [Fintype ι] [Nonempty ι] {k : ι → pairs U C} (one : ∀ i, (k i).1.1 = 1) {y} (fixed : ∀ i, toGroup (k i) • y = y) (u) :
    H.ρ u *ᵥ V.Z ((toGroup u)⁻¹ • y) ∈ (∑ i, H.ρ (k i)).mulVecLin.range := by
  have e (i) : H.ρ (k i) *ᵥ H.ρ u *ᵥ V.Z ((toGroup u)⁻¹ • y) = H.ρ u *ᵥ V.Z ((toGroup u)⁻¹ • y) := by
    rw [mulVec_mulVec, ← map_mul, ← mul_inv_cancel_left u (k i * u), map_mul, ← mulVec_mulVec, V.fixed _ (by simp [one])]; simp [mul_smul, fixed]
  refine (smul_mem_iff _ ((Nat.cast_ne_zero (R := ℂ)).2 (Fintype.card_ne_zero (α := ι)))).1 ⟨H.ρ u *ᵥ V.Z ((toGroup u)⁻¹ • y), ?_⟩
  simp only [mulVecLin_apply, sum_mulVec, e, Finset.sum_const, Nat.cast_smul_eq_nsmul, Finset.card_univ]

set_option maxHeartbeats 400000 in
theorem Vectors.Traces.exists_rank_le_of_mem {V : Vectors H 𝓘} (h : V.Traces e Λ) (seen : 𝓘.Seen e) (eq : Λ.group = weil C) {d r : ℕ} {K : Submodule ℂ (Fin H.r → ℂ)}
    (count : finrank ℂ K ≤ d * (r + 1))
    {x y : Fin (r + 1) → 𝓘.I} (dual : ∀ j, 𝓘.φ (x j) = act e (𝓘.φ (y j))) (indep : LinearIndependent ℂ fun j (g : NormOneGroup D FullAdeleRing) => act e (𝓘.φ (y j)) g)
    (within : ∀ j u, H.ρ u *ᵥ V.Z ((toGroup u)⁻¹ • y j) ∈ K) (lives : ∀ h ∈ U.group, ∃ g : NormOneGroup D FullAdeleRing, act e (𝓘.φ (y 0)) (g * h) ≠ 0)
    (low : ∀ j θ, Interpolates Λ θ (𝓘.a (y j)) → ∀ S : Subgroup Λ.group, IsOpen (S : Set Λ.group) → d ≤ finrank ℂ (span ℂ (.range fun g (x : S) => θ (g * x)))) :
    ∃ θ, Interpolates Λ θ (𝓘.a (y 0)) ∧ Actual.rank θ ≤ d := by
  have ne {j} (k : U.group) {g : NormOneGroup D FullAdeleRing} (z : act e (𝓘.φ (y j)) (g * k) ≠ 0) : 𝓘.gram e (k • x j) (k • y j) ≠ 0 := fun q =>
    (formMeanProduct_self_re_pos (seen.isForm _).continuous (seen.isForm _).left z).ne' (by simpa [Pool.gram, corr, 𝓘.φ_smul, seen.act_smul, dual] using congrArg Complex.re q)
  have this (j) : ∃ θ, Interpolates Λ θ (𝓘.a (y j)) := by
    obtain ⟨g, z⟩ := Function.ne_iff.1 (indep.ne_zero j)
    obtain ⟨θ, i, -⟩ := h ((1 : U.group) • x j) ((1 : U.group) • y j)
    have := interpolates_mul i (𝓘.gram e ((1 : U.group) • x j) ((1 : U.group) • y j))⁻¹
    simp only [mul_inv_cancel_right₀ (ne (j := j) (g := g) 1 (by simpa using z)), 𝓘.a_smul] at this
    exact ⟨_, this⟩
  choose θ int using this
  choose u lift using fun g : Λ.group => exists_lift U (Subgroup.inclusion eq.le g⁻¹)
  let R (j g) : K := ⟨_, within j (u g)⟩
  have key {v : pairs U C} {k : Λ.group} (o : v.1.1 = k.1⁻¹) (f j g) : V.l f (H.ρ v *ᵥ (R j g).1) = θ j (g * k) * 𝓘.gram e f (toGroup v • y j) := by
    obtain ⟨ψ, a, val⟩ := h f (toGroup v • y j)
    have b := interpolates_mul (int j) (𝓘.gram e f (toGroup v • y j))
    refine .trans (by simp [Vectors.val, R, smul_smul]) ((val (u := v * u g) (by simp [o, lift])).trans (eq_of_frobenius a.1 b.1 ?_ (g * k)))
    filter_upwards [a.all, b.all] with _ a b p u i
    rw [a p u i, b p u i, 𝓘.a_smul]
  clear_value R
  obtain ⟨N, pos, i, -, val, level⟩ := 𝓘.exists_level C
  let S := (toWeil C N).range.comap (Subgroup.inclusion eq.le)
  choose s mem using fun k : S => k⁻¹.2
  let A := of fun i j => 𝓘.gram e (x i) (y j)
  have inv : A⁻¹ * A = 1 := nonsing_inv_mul _ (Ne.isUnit (by simpa only [A, Pool.gram, dual] using det_meanProduct_ne_zero (fun j => seen.isForm (y j)) indep))
  let l (a) : K →ₗ[ℂ] S → ℂ := .pi fun k => ∑ b, A⁻¹ a b • V.l (x b) ∘ₗ mulVecLin (H.ρ (i (s k))) ∘ₗ K.subtype
  have diag (a j g) : l a (R j g) = fun k : S => θ j (g * k) * (1 : Matrix _ _ ℂ) a j := funext fun k => by
    simp only [l, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, mulVecLin_apply, subtype_apply,
      key (v := i (s k)) (k := k) (by rw [val]; exact congrArg Subtype.val (mem k)), level, ← inv, mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  have := finrank_span_le (d := d) count R l (fun _ _ _ z => by simp [diag, z, Pi.zero_def]) (fun j => by
    rw [show (l j <| R j ·) = fun g (k : S) => θ j (g * k) by simp [diag]]
    exact low j _ (int j) S ((isOpenMap_toWeil C pos).isOpen_range.preimage (continuous_inclusion eq.le)))
    (.pi fun k => (𝓘.gram e (toGroup (u k) • x 0) (toGroup (u k) • y 0))⁻¹ • V.l (toGroup (u k) • x 0) ∘ₗ mulVecLin (H.ρ (u k)) ∘ₗ K.subtype)
  refine ⟨_, int 0, le_of_eq_of_le (congrArg (fun f => finrank ℂ (span ℂ (.range f))) (funext₂ fun g k => ?_)) this⟩
  exact (eq_inv_mul_iff_mul_eq₀ (ne (toGroup (u k)) (lives _ (u k).2.2).choose_spec)).2 ((mul_comm ..).trans (key (k := k) (lift k) ..).symm)

end SteinbergForms.Definite.Far
