import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.FixedLevelBounds
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Cosets
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Independence
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LevelsAndLattice

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {K : Lin} [Tensor K] [Complete K]
  (𝒜 : Adic σ F K) {z ζ : Fin 3 → F} {m : σ → ℕ} {w w' : ℝ} {A B : Addr → ℝ} {M N L : Set (Mark F K)} {μ ν : Mark F K} {Y Y' : K.Sub Unit}

section
variable {m' : σ → ℕ} {J : Type*} [Fintype J] (δ : Dˣ) (hz : LinearIndependent ℚ_[ℓ] z) (hm : IsLevel m) (hm' : IsLevel m')
  (ins : ∀ᶠ i in σ.𝒰, Inside (matL δ) (m' i) (m i)) (hw : 0 < w) {ε : ℝ}

omit [Fintype J] in
theorem countAt_range (μ : J → Mark F K) : countAt 𝒜 z m w (.range μ) = w ^ 3 * portion 𝒜 (fun a => (μ a).cond z m w) (fun a => (μ a).sub) .univ := by
  rw [countAt_eq_portion, ← Set.image_univ, portion_image]

include hz hm hm' ins hw

theorem exists_cut (hε : 0 < ε) {A : J → Addr → ℝ} (hA : ∀ j, IsThickness (A j)) :
    ∃ (n : σ → ℕ) (T : ∀ i, (Idx m w i → F) →ₗ[F] Idx m' ((w + ε) * ‖(matL δ.1).det‖) i × Fin (n i + 1) → F),
      HasSize (fun i => Idx m' ((w + ε) * ‖(matL δ.1).det‖) i × Fin (n i + 1)) (fun i => unitDeg m i ^ 3) ((w + ε) ^ 3) ∧
      σ.Poly (fun i => n i + 1) ∧ ∀ x, Moderate x → (Moderate fun i => T i (x i)) ∧ ((Adic.Null fun i => T i (x i)) → Adic.Null x) ∧ ∀ j ζ,
        let P (A) := Vanishes z m ζ A fun i => poly z i (x i)
        let Q (A : Addr → ℝ) := ∀ c : ∀ i, Fin (n i + 1),
          Vanishes (site z (matL δ)) m' ζ (fun u => A (u * addr δ)) fun i => poly (site z (matL δ)) i fun u => T i (x i) (u, c i)
        (P (A j) → Q fun u => A j u - ε) ∧ (Q (A j) → P fun u => A j u - ε) := by
  obtain ⟨B, b⟩ := exists_hasBoundedDistortion hz
  have d := det_matL_ne_zero δ
  have Δ := norm_pos_iff.2 d
  have lt : w * ‖(matL δ.1).det‖ < (w + ε) * ‖(matL δ.1).det‖ := by gcongr; linarith
  have V := eventually_all.2 fun j => (hA j).eventually_le hε
  obtain ⟨n, r⟩ := skolem.1 (ins.mp ((hm'.tendsto.eventually (eventually_represents δ
    (V.and ((continuous_neg.tendsto' 0 0 neg_zero).eventually V)))).mono fun i h => h (m i)))
  obtain ⟨a, r⟩ := skolem.1 r
  obtain ⟨m₀, cut⟩ := exists_isCut B d lt 0 0
  replace cut := (cut F hm.poly hm'.poly (hm'.tendsto.eventually_ge_atTop _) ins 1 one_pos).mono fun _ h => h z b
  have L : (0 : ℝ) < ℓ := Nat.cast_pos.2 (Fact.out : ℓ.Prime).pos
  have p : σ.Poly fun i => n i + 1 := ((Scale.Poly.const ⌈‖(matL δ.1).det‖⁻¹⌉₊).mul (hm.poly.pow 3)).pow 3 |>.mono <| r.mono fun i r => by
    rify; rw [r.1.card]; gcongr
    grw [← Nat.le_ceil, ← pow_mul', inv_mul_eq_div]; gcongr
    exact le_mul_of_one_le_right Δ.le (one_le_pow₀ (Nat.one_le_cast.2 (Fact.out : ℓ.Prime).pos))
  refine ⟨n, fun i => .pi fun u => .proj u.1 ∘ₗ cutMap z (matL δ) m' _ i (matL (a i u.2)), ?_, p, fun x t => ⟨?_, fun h => ?_, fun j ζ => ?_⟩⟩
  · have h := hasSize_idx hm'.poly (w := (w + ε) * ‖(matL δ.1).det‖) (by positivity)
    refine ⟨by simpa only [Fintype.card_prod, Fintype.card_fin] using h.poly.mul p, ?_⟩
    convert (h.tendsto.div_const (‖(matL δ.1).det‖ ^ 3)).congr' (r.mono fun i r => ?_) using 2
    · field_simp
    · have := σ.N_pos i
      simp only [Fintype.card_prod, Fintype.card_fin]
      generalize Fintype.card (Idx m' _ i) = c
      simp only [unitDeg]; push_cast; rw [r.1.card]; field_simp
  · refine t.mono 1 ?_
    filter_upwards [cut, r] with i cut r c p l u
    exact (norm_le_pi_norm _ u.1).trans ((cut.norm_le _ (r.1.mem u.2) _).trans (by gcongr; exact (pi_norm_le_iff_of_nonneg p.le).2 l))
  · refine h.mono 1 ?_
    filter_upwards [cut, r] with i cut r c p l u
    obtain ⟨L, k, e⟩ := cut.inverse _ r.1.mem r.1.cover
    grw [norm_le_pi_norm (x i), ← e (x i), k]; gcongr
    exact (pi_norm_le_iff_of_nonneg p.le).2 fun u => l u.swap
  have e (A) (c : ∀ i, Fin (n i + 1)) : (Vanishes (site z (matL δ)) m' ζ A fun i =>
      poly (site z (matL δ)) i (cutMap z (matL δ) m' ((w + ε) * ‖(matL δ.1).det‖) i (matL (a i (c i))) (x i))) ↔
      Vanishes (site z (matL δ)) m' ζ A fun i => shifted (site z (matL (a i (c i)))) (poly z i (x i)) := by
    have := (b.faint_cut d lt hm.poly hm' ins (r.mono fun i r => r.1.mem (c i)) t ζ).vanishes A
    exact ⟨fun h => by simpa using this.add h, fun h => by simpa using h.sub this⟩
  have sh (c a : D) (f : Pol F) : shifted (site (site z (matL δ)) (matL c) + ζ) (shifted (site z (matL a)) f) =
      shifted (site z (matL (c * δ + a)) + ζ) f := by rw [shifted_shifted, site_site, add_right_comm]; simp
  constructor
  · refine fun h c => (e _ c).2 (vanishes_iff.2 fun C => ?_)
    filter_upwards [vanishes_iff.1 h C, r, ins] with i h r ins q l k o
    rw [sh]
    refine h _ (by simpa using add_mem (ins.mul_mem l) (r.1.mem _)) k ?_
    grw [(r.2 (c i)).1 j, max_mul_of_nonneg _ _ (by positivity)] at o
    simpa using (lt_max_iff.1 o).resolve_right (by simp)
  · refine fun h => vanishes_iff.2 fun C => ?_
    have := (null_each (x := fun i (p : jetsOf (m' i) (σ.N i) (fun u => A j (u * addr δ)) × Fin (n i + 1)) =>
      (shifted (site z (matL (p.1.1.1 * δ + a i p.2)) + ζ) (poly z i (x i))).coeff p.1.1.2)).2 fun c => by
        simpa only [Vanishes, sh] using (e _ c).1 (h c)
    filter_upwards [this C, r] with i h r q l k o
    obtain ⟨s, c, l, e⟩ := r.1.cover _ l
    have := h (⟨((q - a i s) * δ⁻¹.1, k), ?_, ?_⟩, s)
    · simpa only [Units.inv_mul_cancel_right, sub_add_cancel] using this
    · rwa [map_mul, map_sub, e, add_sub_cancel_right, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
    · grw [(r.2 s).2 j, max_mul_of_nonneg _ _ (by positivity)] at o
      dsimp only
      rw [← map_mul, Units.inv_mul_cancel_right, map_sub, sub_eq_add_neg]
      exact (lt_max_iff.1 o).resolve_right (by simp)

theorem countAt_inside (hM : IsProblem M) :
    countAt 𝒜 (site z (matL δ)) m' (w * ‖(matL δ.1).det‖) ((fun μ => ⟨μ.shift, fun u => μ.thick (u * addr δ), μ.sub⟩) '' M) =
      countAt 𝒜 z m w M * ‖(matL δ.1).det‖ ^ 3 := by
  have := hM.finite.fintype
  have Δ := norm_pos_iff.2 (det_matL_ne_zero δ)
  have hz' := ((exists_hasBoundedDistortion hz).choose_spec.site (det_matL_ne_zero δ)).indep
  have hA (μ : M) := hM.thick μ μ.2
  let f (ε : ℝ) := countAt 𝒜 z m w (.range fun μ : M => ⟨μ.1.shift, fun u => μ.1.thick u - |ε|, μ.1.sub⟩)
  let g (p : ℝ × ℝ) := countAt 𝒜 (site z (matL δ)) m' ((w + |p.1|) * ‖(matL δ.1).det‖)
    (.range fun μ : M => ⟨μ.1.shift, fun u => μ.1.thick (u * addr δ) - |p.2|, μ.1.sub⟩) / ‖(matL δ.1).det‖ ^ 3
  have cf : Continuous f := continuous_countAt 𝒜 hz hm (fun _ => hw) continuous_const
    (fun μ => (hA μ).family.sub continuous_abs abs_nonneg) (fun _ => continuous_const) _
  have cg : Continuous g := (continuous_countAt 𝒜 hz' hm' (fun _ => by positivity) (by fun_prop)
    (fun μ => ((hA μ).comp_mul (unitAddr δ)).family.sub continuous_snd.abs fun _ => abs_nonneg _) (fun _ => continuous_const) _).div_const _
  have k (ε) (hε : 0 < ε) : f 0 ≤ g (ε, ε) ∧ g (ε, 0) ≤ f ε + ((w + ε) ^ 3 - w ^ 3) := by
    obtain ⟨n, T, s, p, h⟩ := exists_cut δ hz hm hm' ins hw hε hA
    simp only [f, g]
    rw [abs_of_pos hε]
    simp only [abs_zero, sub_zero, countAt_range, mul_pow, mul_right_comm _ (‖(matL δ.1).det‖ ^ 3), mul_div_cancel_right₀ _ (pow_pos Δ 3).ne']
    have e (μ : M → Mark F K) (Y) := portion_each 𝒜 (κ := fun i => Fin (n i + 1)) (Y := Y)
      (hasSize_idx hm'.poly (w := (w + ε) * ‖(matL δ.1).det‖) (by positivity)).poly (by simpa) Set.finite_univ fun a _ => (μ a).isCond hz' hm'.poly
    constructor
    · rw [← e]
      exact portion_le_of_injective 𝒜 (hasSize_idx hm.poly hw.le) s Set.finite_univ (fun _ _ => Mark.isCond _ hz hm.poly)
        (fun _ _ => isCond_each (Mark.isCond _ hz' hm'.poly)) T (fun x t => (h x t).1) (fun x t => (h x t).2.1) fun μ _ x t => ((h x t).2.2 μ _).1
    · rw [← e]
      exact portion_le_of_reflects 𝒜 (hasSize_idx hm.poly hw.le) s Set.finite_univ (fun _ _ => Mark.isCond _ hz hm.poly)
        (fun _ _ => isCond_each (Mark.isCond _ hz' hm'.poly)) T (fun x t => (h x t).1) fun μ _ x t => ((h x t).2.2 μ _).2
  have l : (0 : ℝ) ∈ {ε | f 0 ≤ g (ε, ε) ∧ g (ε, 0) ≤ f ε + ((w + ε) ^ 3 - w ^ 3)} := by
    clear_value f g
    refine closure_minimal (s := Set.Ioi 0) ?_ ?_ (by simp)
    exacts [k, .and (isClosed_le (by fun_prop) (by fun_prop)) (isClosed_le (by fun_prop) (by fun_prop))]
  have e := l.1.antisymm' (l.2.trans_eq (by simp))
  simp only [f, g, abs_zero, sub_zero, add_zero, div_eq_iff (pow_pos Δ 3).ne'] at e
  rw [Set.image_eq_range, e]; congr 2; exact Subtype.range_val

end

theorem countAt_eq_count (hz : LinearIndependent ℚ_[ℓ] z) (hm : IsLevel m) (hw : 0 < w) (hM : IsProblem M) : countAt 𝒜 z m w M = count 𝒜 z w M := by
  have k {m m' : σ → ℕ} (h : IsLevel m) (h' : IsLevel m') (l : ∀ i, m' i ≤ m i) : countAt 𝒜 z m' w M = countAt 𝒜 z m w M := by
    simpa using countAt_inside 𝒜 1 hz h h' (.of_forall fun i => by simpa using Inside.one (l i)) hw hM
  have s := isLevel_stdLevel σ
  exact (k hm (hm.min s) (by simp)).symm.trans (k s (hm.min s) (by simp))

theorem count_eq_portion (hz : LinearIndependent ℚ_[ℓ] z) (hm : IsLevel m) (hw : 0 < w) (hM : IsProblem M) :
    count 𝒜 z w M = w ^ 3 * portion 𝒜 (Mark.cond z m w) Mark.sub M := by rw [← countAt_eq_count 𝒜 hz hm hw hM, countAt_eq_portion]

theorem rk_sol (R : Chart (Idx m w)) (hz : LinearIndependent ℚ_[ℓ] z) (hm : IsLevel m) (hw : 0 < w) (hM : IsProblem M)
    (o : ∀ μ ∈ M, On (↑R.sites)ᶜ μ.sub) : rk (sol 𝒜 z R M) = rk (𝒜.top R) * count 𝒜 z w M / w ^ 3 := by
  rw [rk_sol_countAt 𝒜 R hz hm.poly hw hM o, countAt_eq_count 𝒜 hz hm hw hM]

theorem excess_solutions_eq (R : Chart (Idx m w)) (hz : LinearIndependent ℚ_[ℓ] z) (hm : IsLevel m) (hw : 0 < w) (hM : IsProblem M) (hA : IsThickness A)
    (o : ∀ μ ∈ M, On (↑R.sites)ᶜ μ.sub) (y : On (↑R.sites)ᶜ Y) :
    exc (sol 𝒜 z R M) (kernel 𝒜 z R ζ A ⊔ Y) = rk (𝒜.top R) * (count 𝒜 z w M - count 𝒜 z w (insert ⟨ζ, A, Y⟩ M)) / w ^ 3 := by
  rw [mul_sub, sub_div, ← rk_sol 𝒜 R hz hm hw hM o, ← rk_sol 𝒜 R hz hm hw (hM.insert (μ := ⟨ζ, A, Y⟩) hA) (Set.forall_mem_insert.2 ⟨y, o⟩),
    sol_insert, excess_eq_rank_sub_rank_inf₂]

theorem count_units (hz : LinearIndependent ℚ_[ℓ] z) (hw : 0 < w) (hM : IsProblem M) (δ : Dˣ) :
    count 𝒜 (site z (matL δ)) (w / modulus (unitAddr δ)) ((fun μ => ⟨μ.shift, fun u => μ.thick (u * addr δ), μ.sub⟩) '' M) =
      count 𝒜 z w M / modulus (unitAddr δ) ^ 3 := by
  obtain ⟨k, h⟩ := (eventually_mem_matricesWithRowsInSubgroup (matL δ.1)).exists
  have s := isLevel_stdLevel σ
  rw [modulus_unitAddr, inv_pow, div_inv_eq_mul, div_inv_eq_mul]
  exact (countAt_eq_count 𝒜 ((exists_hasBoundedDistortion hz).choose_spec.site (det_matL_ne_zero δ)).indep (s.sub k)
    (mul_pos hw (norm_pos_iff.2 (det_matL_ne_zero δ))) (.image hM.finite fun μ l => (hM.thick μ l).comp_mul (unitAddr δ))).symm.trans
    (countAt_inside 𝒜 δ hz s (s.sub k) ((s.tendsto.eventually_ge_atTop k).mono fun i l => .of_le h (by omega)) hw hM)

end SteinbergRankThree.Coordinates
