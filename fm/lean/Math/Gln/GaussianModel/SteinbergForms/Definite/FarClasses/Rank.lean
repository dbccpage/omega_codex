import Gln.GaussianModel.SteinbergForms.Definite.FarClasses.Frobenius

noncomputable section
namespace SteinbergForms.Definite.Far
open GaussianFoundations Filter Topology Matrix Crossing Actual Module Submodule MeasureTheory ComplexConjugate

theorem finrank_span_le {H W X Y : Type} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H] [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y] {d r : ℕ}
    (count : finrank ℂ H ≤ d * (r + 1)) (y : Fin (r + 1) → W → H) (l : Fin (r + 1) → H →ₗ[ℂ] X) (zero : ∀ i j g, i ≠ j → l i (y j g) = 0)
    (low : ∀ j, d ≤ finrank ℂ (span ℂ (.range (l j <| y j ·)))) (m : H →ₗ[ℂ] Y) : finrank ℂ (span ℂ (.range (m <| y 0 ·))) ≤ d := by
  let L := LinearMap.pi fun i : Fin r => l i.succ
  let V (i : Fin r) := span ℂ (.range (l i.succ <| y i.succ ·))
  have eq (i) : V i = (span ℂ (.range (y i.succ))).map (l i.succ) := by rw [map_span, ← Set.range_comp]; rfl
  have fin (i) : FiniteDimensional ℂ (V i) := eq i ▸ inferInstance
  have range : (LinearMap.piMap (V · |>.subtype)).range ≤ L.range := by
    rintro _ ⟨v, rfl⟩
    rw [← Finset.univ_sum_single (LinearMap.piMap _ v)]
    refine sum_mem fun i _ => (span_le (p := L.range.comap (.single ℂ (fun _ => X) i))).2 ?_ (v i).2
    rintro _ ⟨g, rfl⟩
    exact ⟨y i.succ g, funext fun j => by by_cases h : j = i <;> simp [L, h, zero]⟩
  replace range := finrank_mono range
  rw [LinearMap.finrank_range_of_inj (Function.Injective.piMap fun _ => Subtype.val_injective), finrank_pi_fintype] at range
  have sum := Finset.univ.card_nsmul_le_sum (fun i => finrank ℂ (V i)) d fun i _ => low _
  have ker := finrank_mono (show span ℂ (.range (y 0)) ≤ L.ker from span_le.2 (Set.range_subset_iff.2 fun g => funext fun i => zero _ _ g i.succ_ne_zero))
  have map := finrank_map_le m (span ℂ (.range (y 0)))
  rw [map_span, ← Set.range_comp] at map
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at sum
  exact map.trans (by linarith [L.finrank_range_add_finrank_ker])

variable [Datum]

theorem det_meanProduct_ne_zero {J : Type} [Fintype J] [DecidableEq J] {a φ : J → _} (f : ∀ j, IsForm (a j) (φ j)) (i : LinearIndependent ℂ fun j (g : NormOneGroup D FullAdeleRing) => φ j g) :
    (of fun i j => corr (φ i) (φ j) 1 1).det ≠ 0 := fun z => by
  obtain ⟨c, ne, z⟩ := exists_mulVec_eq_zero_iff.2 z
  have cont (j) := (f j).continuous
  refine ne (funext (Fintype.linearIndependent_iff.1 i c (funext fun x => by_contra fun ne => ?_)))
  refine (formMeanProduct_self_re_pos (φ := fun g => ∑ j, c j * φ j g) (x := x) (h := 1) (by fun_prop) (by simp [(f _).left]) (by simpa using ne)).ne' ((congrArg Complex.re ?_).trans Complex.zero_re)
  rw [← dotProduct_zero (star c), ← z]
  simp only [corr, dotProduct, mulVec, of_apply, map_sum, Finset.sum_mul_sum, ← integral_mul_const]
  simp only [Finset.mul_sum, ← integral_const_mul, ← Finset.sum_product']
  rw [integral_finsetSum _ fun _ _ => integrable_prob (by fun_prop)]
  congr! 3; simp; ring

variable {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} {U : Wide} {H : Classes U C} {𝓘 : Pool U} {e : LeafGroup → ℝ} {Λ : LanglandsGroupTheory.Labels C.N F}

theorem interpolates_mul {θ a} (h : Interpolates Λ θ a) (c : ℂ) : Interpolates Λ (θ · * c) (a · * c) :=
  have ⟨d, a, b, e⟩ := h.1.finite
  ⟨⟨h.1.continuous.mul_const c, d, a, (b · · * c), by simp [e, Finset.sum_mul, mul_assoc]⟩, h.2.mono fun _ h p => (h p).imp fun _ => .imp_right fun h g => congr($(h g) * c)⟩

set_option maxHeartbeats 400000 in
theorem Vectors.Traces.exists_rank_le {V : Vectors H 𝓘} (h : V.Traces e Λ) (seen : 𝓘.Seen e) (eq : Λ.group = weil C) {d r : ℕ} (count : H.r ≤ d * (r + 1))
    {x y : Fin (r + 1) → 𝓘.I} (dual : ∀ j, 𝓘.φ (x j) = act e (𝓘.φ (y j))) (indep : LinearIndependent ℂ fun j (g : NormOneGroup D FullAdeleRing) => act e (𝓘.φ (y j)) g)
    (lives : ∀ h ∈ U.group, ∃ g : NormOneGroup D FullAdeleRing, act e (𝓘.φ (y 0)) (g * h) ≠ 0)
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
  let R (j g) := H.ρ (u g) *ᵥ V.Z ((toGroup (u g))⁻¹ • y j)
  have key {v : pairs U C} {k : Λ.group} (o : v.1.1 = k.1⁻¹) (f j g) : V.l f (H.ρ v *ᵥ R j g) = θ j (g * k) * 𝓘.gram e f (toGroup v • y j) := by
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
  let l (a) : (Fin H.r → ℂ) →ₗ[ℂ] S → ℂ := .pi fun k => ∑ b, A⁻¹ a b • V.l (x b) ∘ₗ mulVecLin (H.ρ (i (s k)))
  have diag (a j g) : l a (R j g) = fun k : S => θ j (g * k) * (1 : Matrix _ _ ℂ) a j := funext fun k => by
    simp only [l, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, mulVecLin_apply,
      key (v := i (s k)) (k := k) (by rw [val]; exact congrArg Subtype.val (mem k)), level, ← inv, mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
  have := finrank_span_le (d := d) (by simpa using count) R l (fun _ _ _ z => by simp [diag, z, Pi.zero_def]) (fun j => by
    rw [show (l j <| R j ·) = fun g (k : S) => θ j (g * k) by simp [diag]]
    exact low j _ (int j) S ((isOpenMap_toWeil C pos).isOpen_range.preimage (continuous_inclusion eq.le)))
    (.pi fun k => (𝓘.gram e (toGroup (u k) • x 0) (toGroup (u k) • y 0))⁻¹ • V.l (toGroup (u k) • x 0) ∘ₗ mulVecLin (H.ρ (u k)))
  refine ⟨_, int 0, le_of_eq_of_le (congrArg (fun f => finrank ℂ (span ℂ (.range f))) (funext₂ fun g k => ?_)) this⟩
  exact (eq_inv_mul_iff_mul_eq₀ (ne (toGroup (u k)) (lives _ (u k).2.2).choose_spec)).2 ((mul_comm ..).trans (key (k := k) (lift k) ..).symm)

end SteinbergForms.Definite.Far
