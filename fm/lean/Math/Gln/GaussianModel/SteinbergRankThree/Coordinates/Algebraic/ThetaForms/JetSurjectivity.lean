import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Presentation
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Values.Exchange

namespace SteinbergRankThree.Coordinates.Theta.Forms
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass Maass.Adic Half Values Matrix

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {K : Lin} [Tensor K] [Complete K]
  {z : Fin 3 → F} {m : σ → ℕ} {B : ℝ} {V : Set Addr} {A : Addr → ℝ}

theorem exists_gap_on (c : IsCompact V) : ∃ r > (0 : ℝ), ∀ a b : D, addr a ∈ V → addr b ∈ V → a ≠ b → ∃ j, r ≤ ‖matL a j - matL b j‖ := by
  have k (d : D) : ∀ᶠ r in 𝓝 (0 : ℝ), d ≠ 0 → ∃ j, r ≤ ‖matL d j‖ := eventually_imp_distrib_left.2 fun n =>
    let ⟨j, h⟩ := Function.ne_iff.1 ((map_ne_zero matL).2 n)
    (eventually_le_nhds (norm_pos_iff.2 h)).mono fun _ l => ⟨j, l⟩
  obtain ⟨r, p, l, h⟩ := ((eventually_le_nhds one_pos).and
    ((finite_sites ((c.prod c).image continuous_sub) 0).eventually_all.2 fun d _ => k d)).exists_gt
  refine ⟨r, p, fun a b x y n => ?_⟩
  by_contra! s
  obtain ⟨j, h⟩ := h (a - b) ⟨fun j => by rw [mem_rowBall_iff_norm_le, map_sub, pow_zero]; exact (s j).le.trans l, (_, _), ⟨x, y⟩, by simp⟩ (sub_ne_zero.2 n)
  rw [map_sub] at h; exact h.not_gt (s j)

open Classical in
theorem exists_sections (c : IsCompact V) (hz : HasBoundedDistortion z B) (hm : IsLevel m) : ∃ C > 0, ∀ A, IsThickness A → (∀ u ∉ V, A u ≤ 0) → ∀ η > 0,
    (∀ u, A u ≤ η) → ∀ w ≥ C * η, ∃ E : ∀ i, Matrix (Idx m w i) (jetsOf (m i) (σ.N i) A) F, Bounded E ∧ ∀ᶠ i in σ.𝒰, probeJetMatrix z m w A i * E i = 1 := by
  obtain ⟨r, p, gap⟩ := exists_gap_on c
  obtain ⟨C, c, h⟩ := exists_interpolate B p
  refine ⟨2 * C, by positivity, fun A a v η p top w l => ?_⟩
  have (i : σ) := (a.finite_jets (m i) (σ.N i)).fintype
  choose L k using fun i => h F z hz (m i) ⌈η * σ.N i⌉₊ (fun a : {a : D // matL a ∈ matricesWithRowsInSubgroup (m i) ∧ addr a ∈ V} => matL a.1) (·.2.1)
    fun a b n => gap _ _ a.2.2 b.2.2 (Subtype.coe_ne_coe.2 n)
  have big : ∀ᶠ i in σ.𝒰, C * ⌈η * σ.N i⌉₊ ≤ w * σ.N i := ((σ.tendsto_cast.const_mul_atTop p).eventually_ge_atTop 1).mono fun i b => by
    grw [l]; nlinarith [Nat.ceil_lt_add_one (zero_le_one.trans b)]
  let e i (t : D × (Fin 3 →₀ ℕ)) := L i fun q => if (q.1.1, q.2) = t then 1 else 0
  refine ⟨fun i => .of fun u t => polyInverse z m w i (e i t) u, ?_, big.mono fun i b => ?_⟩
  · have := bounded_of_columns (E := fun i => .of fun u (t : Option (jetsOf (m i) (σ.N i) A)) => polyInverse z m w i (e i (t.elim 0 (·.1))) u) fun t =>
      hz.moderate_polyInverse hm.poly (f := fun i => e i _)
        (tame_iff.2 ⟨w, big.mono fun i b => ((k i _).2.2 1 zero_le_one fun _ _ _ => by split <;> simp).trans (by simpa)⟩) w
    exact bounded_iff.2 ((bounded_iff.1 this).comp fun i (p : Idx m w i × jetsOf (m i) (σ.N i) A) => (p.1, some p.2))
  ext ⟨q, x, y⟩ t
  simp only [probeJetMatrix_mul, of_apply]
  have o : addr q.1 ∈ V := by_contra fun n => (v _ n).not_gt (pos_of_mul_pos_left (y.trans_le' (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  rw [hz.poly_polyInverse (below_mono (by grw [b]; simp [unitDeg, mul_assoc]) (k i _).1), jet_apply,
    (k i _).2.1 ⟨q.1, x, o⟩ q.2 (Nat.lt_ceil.2 (y.trans_le (by grw [top])))]
  simp [one_apply, Subtype.ext_iff]

theorem exists_count_eq (𝒜 : Adic σ F K) (h : LinearIndependent ℚ_[ℓ] z) (a : IsThickness A) :
    ∃ w > 0, ∀ s > (0 : ℝ), (s * w) ^ 3 - count 𝒜 z (s * w) {⟨0, fun u => s * A u, ⊥⟩} = s ^ 3 * mass A := by
  classical
  obtain ⟨B, hz⟩ := exists_hasBoundedDistortion h
  obtain ⟨V, c, v⟩ := a.compact
  obtain ⟨η, p, top⟩ := a.exists_le
  obtain ⟨m, hm⟩ : ∃ m : σ → ℕ, IsLevel m := ⟨_, isLevel_stdLevel σ⟩
  obtain ⟨C, q, k⟩ := exists_sections c hz hm
  refine ⟨C * η, by positivity, fun s ps => ?_⟩
  have a := a.const_mul ps.le
  obtain ⟨E, b, e⟩ := k _ a (fun u n => mul_nonpos_of_nonneg_of_nonpos ps.le (v u n)) (s * η) (by positivity) (fun u => by grw [top])
    (s * (C * η)) (by linarith)
  have pw : 0 < s * (C * η) := by positivity
  rw [← mass_const_mul _ ps.le]
  generalize s * (C * η) = w, (fun u => s * A u) = β at *
  have (i : σ) := (a.finite_jets (m i) (σ.N i)).fintype
  have := Values.nonempty_idx (m := m) pw
  have hM : IsProblem {(⟨0, β, ⊥⟩ : Mark F K)} := ⟨by simp, by simpa⟩
  obtain ⟨R, -, t, o⟩ := hM.exists_chart 𝒜 hm.poly pw Set.countable_empty
  have r := rk_sol 𝒜 R h hm pw hM o
  simp only [sol, t, Set.mem_singleton_iff, iInf_iInf_eq_left, sup_bot_eq, top_inf_eq] at r
  rw [kernel_eq_kills, 𝒜.rk_ker R (isCond_kills (bounded_probeJetMatrix hz hm a)), t, share_of_section b e
    (((a.tendsto_ncard_jets hm).div (hasSize_idx hm.poly pw.le).tendsto (by positivity)).congr fun i => ?_)] at r
  · simp at r; field_simp at r; linarith
  have := unitDeg_pos m i
  rw [Pi.div_apply, Nat.cast_pow, div_div_div_cancel_right₀ (by positivity), ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

variable (K) in
theorem exists_conditionsAt_eq [AdicAction σ K] (z : Hs) (a : IsThickness A) :
    ∃ w > 0, ∀ s > (0 : ℝ), conditionsAt 1 z (s * w) (s • fun _ : Unit => A) (fun _ => (⊥ : K.Sub Unit)) = s ^ 3 * mass A := by
  have m (j) : z.vec j ∈ coefOf z.vec 0 := by
    unfold coefOf; exact (Coef.exists_subset ((Set.finite_range z.vec).union (Set.finite_range (0 : Fin 3 → Cl)))).choose_spec (.inl ⟨j, rfl⟩)
  simpa [conditionsAt] using exists_count_eq (adic K (coefOf z.vec 0)) (z := Coordinates.lower _ z.vec)
    (.of_comp (coefOf z.vec 0).field.val.toLinearMap (by simpa [Function.comp_def, Coordinates.lower, m] using z.indep)) a

end SteinbergRankThree.Coordinates.Theta.Forms
