import Gln.GaussianModel.SteinbergRankThree.Coordinates.Counts.Main
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Main

namespace SteinbergRankThree.Separation.Exhaust
open GaussianFoundations Maass Maass.Adic Coordinates Filter Topology Matrix Real

variable {σ : Scale}

theorem exists_leftInverse {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F] {ι κ : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (ι i)] {a : ∀ i, Matrix (κ i) (ι i) F} (h : ∀ x, Moderate x → Kills a x → Null x) :
    ∃ b : ∀ i, Matrix (ι i) (κ i) F, Bounded b ∧ ∀ᶠ i in σ.𝒰, b i * a i = 1 := by
  by_contra n
  have k (m : ℕ) : ∀ᶠ i in σ.𝒰, ∃ x, ‖x‖ = 1 ∧ ∀ u, ‖(a i *ᵥ x) u‖ ≤ exp (-m * σ.N i) := by
    obtain ⟨C, l, t, ht⟩ := exists_scalar σ F m
    choose Y p b proj small int e using fun i => exists_threshold (t i • a i)
    have bd : Bounded fun i => t i • b i := ⟨C, .of_forall fun i u v => by
      simp only [Matrix.smul_apply, norm_smul, ht]; exact mul_le_of_le_one_right (exp_nonneg _) (int i u v)⟩
    filter_upwards [Ultrafilter.eventually_not.2 fun e => n ⟨_, bd, e⟩] with i ne
    obtain ⟨y, hy⟩ : ∃ y, p i *ᵥ y ≠ 0 := by
      contrapose! ne
      simpa [show p i = 0 from ext_iff_mulVec.2 (by simpa using ne)] using e i
    obtain ⟨v, -⟩ := Function.ne_iff.1 hy
    have : Nonempty (ι i) := ⟨v⟩
    obtain ⟨v, top⟩ := Finite.exists_max fun v => ‖(p i *ᵥ y) v‖
    have nv : ‖(p i *ᵥ y) v‖ = ‖p i *ᵥ y‖ := (norm_le_pi_norm _ v).antisymm ((pi_norm_le_iff_of_nonempty _).2 top)
    set x := ((p i *ᵥ y) v)⁻¹ • p i *ᵥ y
    have one : ‖x‖ = 1 := by rw [norm_smul, norm_inv, nv, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
    refine ⟨x, one, fun u => ?_⟩
    have := (norm_le_pi_norm _ u).trans (norm_mulVec_le zero_le_one (small i) x)
    rw [← mulVec_mulVec, (proj i).fix x ((Y i).smul_mem _ ((proj i).mem y)), smul_mulVec, Pi.smul_apply, norm_smul, ht, one, mul_one] at this
    grw [neg_mul, Real.exp_neg, ← one_div, le_div_iff₀' (exp_pos _), ← this, l.le]
  obtain ⟨m, lim, k⟩ := σ.exists_slow k
  obtain ⟨x, k⟩ := skolem.1 k
  have null := h x (moderate_iff.2 ⟨0, k.mono fun i k => by simp [k.1]⟩) fun C => by
    filter_upwards [k, (tendsto_natCast_atTop_atTop.comp lim).eventually_ge_atTop (-C)] with i k (l : -C ≤ m i) u
    grw [k.2 u, neg_le.1 l]
  obtain ⟨i, k, l⟩ := (k.and (null_iff.1 null (-1))).exists
  simp [k.1, (σ.N_pos i).ne'] at l

variable [Datum] {U : Set Addr}

theorem exists_gap (c : IsCompact U) : ∃ r > (0 : ℝ), ∀ a : D, addr a ∈ U → a ≠ 0 → ∃ j, r ≤ ‖matL a j‖ := by
  have k (d : D) : ∀ᶠ r in 𝓝 (0 : ℝ), d ≠ 0 → ∃ j, r ≤ ‖matL d j‖ := eventually_imp_distrib_left.2 fun n =>
    let ⟨j, h⟩ := Function.ne_iff.1 ((map_ne_zero matL).2 n)
    (eventually_le_nhds (norm_pos_iff.2 h)).mono fun _ l => ⟨j, l⟩
  obtain ⟨r, p, l, h⟩ := ((eventually_le_nhds one_pos).and ((finite_sites c 0).eventually_all.2 fun d _ => k d)).exists_gt
  refine ⟨r, p, fun a m n => ?_⟩
  by_contra! s
  obtain ⟨j, h⟩ := h a ⟨fun j => by rw [mem_rowBall_iff_norm_le, pow_zero]; exact (s j).le.trans l, m⟩ n
  exact h.not_gt (s j)

theorem exists_jets (m : σ → ℕ) (c : IsCompact U) (B : ℝ) : ∃ C > 0, ∀ {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F]
    [IsUltrametricDist F] {z : Fin 3 → F}, HasBoundedDistortion z B → ∀ t > 0, ∀ S : Set D, (∀ a ∈ S, ∀ b ∈ S, addr (a - b) ∈ U) →
      ∀ᶠ i in σ.𝒰, ∀ y : D × (Fin 3 →₀ ℕ) → F, (∀ p, ‖y p‖ ≤ 1) → ∃ f ∈ below F (C * t * unitDeg m i),
        Coordinates.size z (m i) 1 f ≤ exp (C * t * σ.N i) ∧
          ∀ a ∈ S, matL a ∈ matricesWithRowsInSubgroup (m i) → ∀ e : Fin 3 →₀ ℕ, e.degree < t * σ.N i → (shifted (site z (matL a)) f).coeff e = y (a, e) := by
  obtain ⟨r, p, gap⟩ := exists_gap c
  obtain ⟨C, one, h⟩ := exists_interpolate B p
  refine ⟨2 * C, by positivity, fun {F} _ _ _ z hz t ht S near => ?_⟩
  filter_upwards [(σ.tendsto_cast.const_mul_atTop ht).eventually_ge_atTop 1] with i big y hy
  obtain ⟨L, k⟩ := h F z hz (m i) ⌈t * σ.N i⌉₊ (fun a : {a // a ∈ S ∧ matL a ∈ matricesWithRowsInSubgroup (m i)} => matL a.1) (·.2.2) fun a b n => by
    have := gap _ (near _ a.2.1 _ b.2.1) (sub_ne_zero.2 (Subtype.coe_injective.ne n))
    rwa [map_sub] at this
  obtain ⟨deg, val, size⟩ := k fun p => y (p.1, p.2)
  have l : (⌈t * σ.N i⌉₊ : ℝ) ≤ 2 * (t * σ.N i) := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans big)]
  refine ⟨_, below_mono ?_ deg, (size 1 zero_le_one fun _ _ _ => hy _).trans ?_, fun a s c e d => val ⟨a, s, c⟩ e (Nat.lt_ceil.2 d)⟩
  · grw [l, unitDeg]; push_cast; exact le_of_eq (by ring)
  · grw [l]; exact le_of_eq (by ring_nf)

end SteinbergRankThree.Separation.Exhaust
