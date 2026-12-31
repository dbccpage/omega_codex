import Gln.GaussianModel.Foundations.Laurent.Dirichlet.Semigroup

noncomputable section
namespace GaussianFoundations.Laurent.Dirichlet.Disc
open Set Function Filter Topology MeasureTheory Ser

variable {F F' F'' : Type} [OpField F] [OpField F'] [OpField F''] {φ : F →ₒ F'} {χ : F →ₒ F''}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [CGroup G] (𝒟 : Disc F G) (ρ : Irrep G) {p p' q q' : Point φ} {ε : ℝ} {ν : Measure G}

def Shallow (S : Measure G → Prop) : Prop :=
  ∃ N, ∀ {F' : Type} [OpField F'] {φ : F →ₒ F'} {p q : Point φ} {ν}, 𝒟.Harmonic p q ν → N * p.n < (N + 1) * q.n → S ν

theorem measure_concentrates_at_one {U : Set G} (n : U ∈ 𝓝 1) (pos : 0 < ε) (half : ε < 1 / 2) : 𝒟.Shallow (·.real Uᶜ ≤ ε) := by
  have D := 𝒟.one_le
  obtain ⟨V, v, ov, small⟩ := exists_small 𝒟.centre n
  obtain ⟨f, c, one, nonneg, big⟩ := exists_weight v (r := 1300 * 𝒟.D / ε) (by positivity)
  obtain ⟨a, b, ab⟩ := Frame.exists_two
  obtain ⟨Θ, o, -⟩ := 𝒟.exists_outer (z := b) c a.fst_apart_snd (by apart)
  obtain ⟨N, low⟩ := exists_eval_notMem (o.plane _) (o.notMem 1)
  refine ⟨N + 1, fun {F'} _ φ p q ν h near => ?_⟩
  have := h.1.1; have l := h.lt
  obtain ⟨g, e⟩ : ∃ g, ∫ x, f (x * g) ∂ν < 1300 * 𝒟.D := by
    by_contra! no
    refine low φ (s := p.val / q.val) (u := q.val) (by simpa) (by simp; zify at near l; linarith)
      (Val.mono ((h.above o .left).val (r := q.n * (1300 * 𝒟.D)) (by simpa)) ?_)
    have : (p.n : ℝ) ≤ 2 * q.n := by norm_cast; nlinarith
    simp [one]; nlinarith [q.one_le]
  let S := {x | x * g ∉ V}
  have mass : ν.real S ≤ ε := (measureReal_mono fun x m => (big _ m).ge).trans <| le_of_mul_le_mul_left
    ((mul_meas_ge_le_integral_of_nonneg (.of_forall fun x => nonneg (x * g)) h.integrable _).trans (by simp [pos.ne', e.le])) (by positivity)
  refine (measureReal_mono fun x => mt (small g (fun k => ?_) x)).trans mass
  by_contra! no
  have i := measureReal_union_le (μ := ν) S ((k * · * k⁻¹) ⁻¹' S)
  rw [← map_measureReal_apply (by fun_prop) (s := S) (measurable_mul_const g ov.measurableSet.compl), h.conj,
    eq_univ_of_forall (s := S ∪ (k * · * k⁻¹) ⁻¹' S) fun x => imp_iff_not_or.1 (no x), probReal_univ] at i
  linarith

theorem fourier_near (pos : 0 < ε) : 𝒟.Shallow (‖fourier ρ · - 1‖ ≤ ε) := by
  let w (x) := (ρ.hom x).trace / ρ.dim - 1
  have := ρ.continuous
  have c : Continuous w := by fun_prop
  obtain ⟨M, m, b⟩ := (isCompact_range c).isBounded.exists_pos_norm_le
  have o : IsOpen {x | ‖w x‖ < ε / 2} := isOpen_lt c.norm continuous_const
  refine (𝒟.measure_concentrates_at_one (ε := min (1 / 3) (ε / 2 / M)) (o.mem_nhds (by simpa [w, ρ.dim_pos.ne'])) (by positivity) (by norm_num)).imp fun N k _ _ _ _ _ ν h l => ?_
  have := h.1.1
  have i := (integrable_const (μ := ν) M).indicator o.measurableSet.compl
  have le := norm_integral_le_of_norm_le (f := w) (i.add (integrable_const (ε / 2))) <| .of_forall fun x => by
    have := b _ ⟨x, rfl⟩; simp [indicator]; split_ifs <;> linarith
  rw [integral_sub h.integrable h.integrable, integral_add' i h.integrable, integral_indicator_const _ o.measurableSet.compl] at le
  simp only [integral_const, probReal_univ, one_smul, smul_eq_mul] at le
  exact le.trans (by linarith [(le_div_iff₀ m).1 (le_min_iff.1 (k h l)).2])

def harmonicFourierCoeffLeak (p q : Point φ) : ℂ := fourier ρ (Classical.epsilon (𝒟.Harmonic p q))

variable [Gauss] [𝒟.HasEquivalentFibres] {𝒟 ρ}

omit [Gauss] in
theorem Harmonic.harmonicFourierCoeffLeak_eq (h : 𝒟.Harmonic p q ν) : 𝒟.harmonicFourierCoeffLeak ρ p q = fourier ρ ν := congrArg _ ((Classical.epsilon_spec ⟨ν, h⟩).unique h)

theorem norm_harmonicFourierCoeffLeak_le_one (l : q.n < p.n) : ‖𝒟.harmonicFourierCoeffLeak ρ p q‖ ≤ 1 := let ⟨_, h⟩ := 𝒟.exists_harmonic l; h.harmonicFourierCoeffLeak_eq ▸ h.norm_le ρ

theorem leak_eq_of_moves {ψ r} {P Q : Point χ} (h : Moves ψ r p P) (k : Moves ψ r q Q) (l : q.n < p.n) : 𝒟.harmonicFourierCoeffLeak ρ p q = 𝒟.harmonicFourierCoeffLeak ρ P Q :=
  let ⟨_, n⟩ := 𝒟.exists_harmonic l; n.harmonicFourierCoeffLeak_eq.trans (h.harmonic k n).harmonicFourierCoeffLeak_eq.symm

theorem leak_eq_mul_leak_generic (l : q.n < q'.n) (l' : q'.n < p.n) : 𝒟.harmonicFourierCoeffLeak ρ p q = 𝒟.harmonicFourierCoeffLeak ρ p q' * 𝒟.harmonicFourierCoeffLeak ρ q'.generic q.up := by
  obtain ⟨ν, h⟩ := 𝒟.exists_harmonic (l.trans l')
  obtain ⟨ν', k⟩ := 𝒟.exists_harmonic l'
  obtain ⟨μ, m⟩ := 𝒟.exists_harmonic (p := q'.generic) (q := q.up) l
  have := ρ.continuous
  have e (z : ℂ) := h.compose k m (f := fun x => ((z / ρ.dim) • 1 * ρ.hom x).trace.re) (by fun_prop)
  have mean {ν} (h : Central ν) (M) := h.mean ρ M 1
  simp only [mul_one] at mean
  simp only [m.mean, mean h.1, mean k.1] at e
  rw [h.harmonicFourierCoeffLeak_eq, k.harmonicFourierCoeffLeak_eq, m.harmonicFourierCoeffLeak_eq]
  exact Complex.ext (by simpa [ρ.dim_pos.ne'] using e 1) (by simpa [ρ.dim_pos.ne', add_comm] using e (-.I))

variable (𝒟 ρ) in
theorem exists_dist_leak_one_le (pos : 0 < ε) : ∃ N, ∀ {p q : Point φ}, q.n < p.n → N * p.n < (N + 1) * q.n → dist (𝒟.harmonicFourierCoeffLeak ρ p q) 1 ≤ ε :=
  (𝒟.fourier_near ρ pos).imp fun _ k _ _ l n => by obtain ⟨_, h⟩ := 𝒟.exists_harmonic l; rw [h.harmonicFourierCoeffLeak_eq, dist_eq_norm]; exact k h n

theorem leak_congr_left (l : q.n < p.n) (e : p.n = p'.n) : 𝒟.harmonicFourierCoeffLeak ρ p q = 𝒟.harmonicFourierCoeffLeak ρ p' q := eq_of_forall_dist_le fun ε pos => by
  obtain ⟨N, near⟩ := 𝒟.exists_dist_leak_one_le ρ (φ := φ) (half_pos pos)
  have k : 0 < N + 2 := by simp
  obtain ⟨m, f⟩ := Nat.exists_eq_add_one.2 (p.root k).pos
  have i : (N + 2) * q.n < m := by dsimp at f; nlinarith
  let x : Point φ := ⟨1, m, by simp, by omega⟩
  have (p' : Point φ) (e : p.n = p'.n) : ∃ z, dist z 1 ≤ ε / 2 ∧ 𝒟.harmonicFourierCoeffLeak ρ p' q = z * 𝒟.harmonicFourierCoeffLeak ρ x.generic (q.root k).up := by
    have j : x.n < (p'.root k).n := by simp_all [x]
    exact ⟨_, near j (by dsimp [x] at f ⊢; rw [← e, f]; nlinarith [q.pos]), (leak_eq_of_moves (p'.moves_root k) (q.moves_root k) (e ▸ l)).trans (leak_eq_mul_leak_generic i j)⟩
  obtain ⟨z, a, b⟩ := this p rfl
  obtain ⟨z', a', b'⟩ := this p' e
  rw [b, b', dist_eq_norm, ← sub_mul, norm_mul, ← dist_eq_norm]
  exact (mul_le_of_le_one_right dist_nonneg (norm_harmonicFourierCoeffLeak_le_one i)).trans (by linarith [dist_triangle_right z z' 1])

theorem harmonicFourierCoeffLeak_eq_mul (l : q.n < q'.n) (l' : q'.n < p.n) : 𝒟.harmonicFourierCoeffLeak ρ p q = 𝒟.harmonicFourierCoeffLeak ρ p q' * 𝒟.harmonicFourierCoeffLeak ρ q' q := by
  rw [leak_eq_mul_leak_generic l l', leak_eq_of_moves q'.moves_up q.moves_up l, leak_congr_left (p := q'.generic) (p' := q'.up) l rfl]

theorem leak_congr_right (l : q.n < p.n) (e : q.n = q'.n) : 𝒟.harmonicFourierCoeffLeak ρ p q = 𝒟.harmonicFourierCoeffLeak ρ p q' := eq_of_forall_dist_le fun ε pos => by
  obtain ⟨N, near⟩ := 𝒟.exists_dist_leak_one_le ρ (φ := φ) (half_pos pos)
  have k : 0 < N + 2 := by simp
  let x : Point φ := { c := 1, n := (N + 2) * q.n + 1 }
  have i : x.n < (p.root k).n := by dsimp [x]; nlinarith
  have (q' : Point φ) (e : q.n = q'.n) : ∃ z, dist z 1 ≤ ε / 2 ∧ 𝒟.harmonicFourierCoeffLeak ρ p q' = 𝒟.harmonicFourierCoeffLeak ρ (p.root k) x * z := by
    have j : (q'.root k).n < x.n := by simp [x, e]
    exact ⟨_, near j (by dsimp [x]; rw [← e]; nlinarith [q.pos]), (leak_eq_of_moves (p.moves_root k) (q'.moves_root k) (e ▸ l)).trans (harmonicFourierCoeffLeak_eq_mul j i)⟩
  obtain ⟨z, a, b⟩ := this q rfl
  obtain ⟨z', a', b'⟩ := this q' e
  rw [b, b', dist_eq_norm, ← mul_sub, norm_mul, ← dist_eq_norm]
  exact (mul_le_of_le_one_left dist_nonneg (norm_harmonicFourierCoeffLeak_le_one i)).trans (by linarith [dist_triangle_right z z' 1])

variable (𝒟 ρ) in
theorem exists_exponent : ∃ j : ℂ, 0 ≤ j.re ∧
    ∀ {F' : Type} [OpField F'] {φ : F →ₒ F'} {p q : Point φ} {ν}, 𝒟.Harmonic p q ν → fourier ρ ν = p.n ^ (-j) * q.n ^ j := by
  let x (n : ℕ) : Point (.id F) := { c := 1, n := max n 1 }
  have depth {n} (p : 0 < n) : (x n).n = n := max_eq_left p
  have std {F' : Type} [OpField F'] {φ : F →ₒ F'} {p q : Point φ} (l : q.n < p.n) : 𝒟.harmonicFourierCoeffLeak ρ (x p.n) (x q.n) = 𝒟.harmonicFourierCoeffLeak ρ p q := by
    have m (p : Point φ) : Moves (Ser.map φ) 1 (x p.n) (⟨1, p.n, by simp, p.pos⟩ : Point φ) := ⟨scales_map φ, by simp, by simp [Point.val, depth p.pos]; simp [x]⟩
    exact (leak_eq_of_moves (m p) (m q) (by simpa [depth])).trans (.trans (leak_congr_left (p' := p) (by exact l) (by rfl)) (leak_congr_right (by exact l) (by rfl)))
  obtain ⟨N, near⟩ := 𝒟.exists_dist_leak_one_le ρ (φ := .id F) one_half_pos
  obtain ⟨j, e⟩ := Dirichlet.exists_exponent (fun n m => 𝒟.harmonicFourierCoeffLeak ρ (x n) (x m)) (N := N) (fun _ _ _ => harmonicFourierCoeffLeak_eq_mul (by grind) (by grind))
    (fun {c n m} k p l => by
      have i : (x m).n < (x n).n := by grind
      rw [leak_eq_of_moves ((x n).moves_root k) ((x m).moves_root k) i, ← std (p := (x n).root k) (by dsimp; gcongr)]; simp only [depth p, depth (p.trans l)])
    fun p l k => dist_eq_norm (E := ℂ) .. ▸ near (by grind) (by rwa [depth p, depth (p.trans l)])
  refine ⟨j, ?_, fun h => by rw [← h.harmonicFourierCoeffLeak_eq, ← std h.lt]; exact e (Point.pos _) h.lt⟩
  have := norm_harmonicFourierCoeffLeak_le_one (𝒟 := 𝒟) (ρ := ρ) (p := x 2) (q := x 1) one_lt_two
  rw [e one_pos one_lt_two, norm_mul, Complex.norm_natCast_cpow_of_pos two_pos] at this
  simpa [Real.rpow_le_one_iff_of_pos] using this

end GaussianFoundations.Laurent.Dirichlet.Disc
