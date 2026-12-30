import Gln.GaussianModel.SteinbergRankThree.Separation.Tubes.ValuedPoints

namespace SteinbergRankThree.Separation.Tubes.Laws
open GaussianFoundations GaussianFoundations.Galois Filter Topology
open scoped Pointwise

variable [Datum] {Z : Flow} {W : Weil Z} {K : Lin} [Tensor K] [Complete K] {σ : Action Z K} {𝓜 : Model W σ} {B : 𝓜.v.regular} {a ε : ℝ}
  {O : Set ArchimedeanGroup₂} (h : Laws B a O)
include h

theorem tiny (p : 0 < ε) : ∃ δ > 0, ∀ᶠ s in stages 𝓜, ∀ x y : s.Pt, ∀ r ∈ O, far B 0 (r • x) y ≤ δ → far B 0 x y ≤ δ →
    ∀ (θ) (z : s.Pt), far B θ (r • z) z ≤ ε :=
  let ⟨δ, d, f⟩ := h.free (eventually_small B p)
  ⟨δ, d, f.mono fun _ f x y r m a b => f x r m ((far_right B 0 _ _ y).trans (add_le_add a b))⟩

theorem gap_zero {C : Set (tame 𝓜)} (c : IsCompact C) (p : 0 < ε) : ∀ᶠ s in stages 𝓜, ∀ x y : s.Pt, Same x y → far B 0 x y < a / 2 →
    ∃ r ∈ O, far B 0 (r • x) y ≤ ε ∧ ∀ φ ∈ C, far B 0 (φ • r • x) (φ • y) ≤ ε := by
  obtain ⟨c, q, g⟩ := h.gap (c.insert 1) p
  filter_upwards [g] with s g x y e l
  obtain ⟨θ, t, l⟩ := exists_depth l
  obtain ⟨r, m, g⟩ := g x y e θ t l
  exact ⟨r, m, by simpa only [Set.forall_mem_insert, one_smul] using fun φ m => (far_mono B _ _ (mul_pos q t).le).trans (g φ m)⟩

theorem near {C : Set (centre W)} (c : IsCompact C) (p : 0 < ε) : ∃ δ > 0, ∃ c > 0, ∀ᶠ s in stages 𝓜, ∀ x y : s.Pt, Same x y → far B 0 x y ≤ δ →
    ∀ θ > 0, far B θ x y ≤ a / 2 → ∀ κ ∈ C, far B (c * θ) (κ • x) (κ • y) ≤ ε := by
  obtain ⟨δ, d, f⟩ := h.tiny (half_pos p)
  obtain ⟨c, q, g⟩ := h.gap ((c.image (continuous_ofCentre 𝓜)).insert 1) (lt_min d (half_pos p))
  refine ⟨δ, d, c, q, ?_⟩
  filter_upwards [f, g] with s f g x y e n θ t l κ k
  obtain ⟨r, m, g⟩ := g x y e θ t l
  simp only [Set.forall_mem_insert, one_smul, Set.forall_mem_image, le_min_iff] at g
  have u := f x y r m ((far_mono B _ _ (mul_pos q t).le).trans g.1.1) n (c * θ) (κ • x)
  have v : far B (c * θ) (κ • r • x) (κ • y) ≤ ε / 2 := (g.2 k).2
  rw [centre_comm] at v
  linarith [far_left B (c * θ) (κ • x) (κ • y) (r • κ • x)]

theorem correct (τ : centre W) (p : 0 < ε) {U : Set ArchimedeanGroup₂} (u : U ∈ 𝓝 1) : ∃ δ > 0, ∀ᶠ s in stages 𝓜, ∀ x y : s.Pt, Same x y → far B 0 x y ≤ δ →
    ∃ u ∈ U, ∀ (g : ArchimedeanGroup₂) (n : ℕ), far B 0 (g • u • τ ^ n • x) (g • τ ^ n • y) ≤ ε := by
  obtain ⟨C, c, k⟩ := rigid (NumberField.InfinitePlace E)
  obtain ⟨V, v, k⟩ := k O h.mem_nhds _ (inter_mem u (eventually_small B (half_pos p)))
  have v' : ∀ᶠ r in 𝓝 (1 : ArchimedeanGroup₂), ∀ c ∈ C, c * r * c⁻¹ ∈ V :=
    c.eventually_forall_of_forall_eventually fun c _ => Tendsto.eventually_mem (Continuous.tendsto' (by fun_prop) _ 1 (by simp)) v
  obtain ⟨η, e, f⟩ := h.free (inter_mem v v')
  obtain ⟨δ, d, l⟩ := exists_between (lt_min e (lt_min (half_pos p) (half_pos h.pos)))
  simp only [lt_min_iff] at l
  refine ⟨δ, d, ?_⟩
  filter_upwards [f, h.gap_zero ((c.image (continuous_ofReal 𝓜)).insert (ofCentre 𝓜 τ)) d] with s f g x y e n
  have f {x y : s.Pt} {r} (m : r ∈ O) (a : far B 0 x y ≤ δ) (b : far B 0 (r • x) y ≤ δ) := f x r m (by linarith [far_right B 0 (r • x) x y])
  have N : IsNear (fun y x : s.Pt => Same x y ∧ far B 0 x y ≤ δ) (MulAction.toPermHom _ _ τ) O C V := by
    refine ⟨centre_comm τ, fun {y x} ⟨e, n⟩ c i => ?_, fun {y x} ⟨e, n⟩ => ?_, fun a _ m b => (f m a.2 b.2).1⟩
    all_goals obtain ⟨r, m, b, g⟩ := g x y e (by linarith)
    · refine ⟨_, (f m n b).2 c i, ((e.left _).left _).right _, ?_⟩
      rw [mul_smul, inv_smul_smul, mul_smul]
      exact g _ (.inr ⟨c, i, rfl⟩)
    · refine ⟨r, (f m n b).1, (e.smul τ).left _, ?_⟩
      change far B 0 (r • τ • x) _ ≤ _
      rw [← centre_comm]
      exact g _ (.inl rfl)
  obtain ⟨u, m, k⟩ := k s.Pt _ _ N y x ⟨e, n⟩
  refine ⟨u, m.1, fun g n => ?_⟩
  obtain ⟨r, m, -, k⟩ := k g n
  rw [← map_pow] at k
  exact (far_left B 0 _ _ _).trans ((add_le_add (m.2 0 _) k).trans (by linarith))

theorem stable (τ : centre W) (p : 0 < ε) : ∃ δ > 0, ∀ᶠ s in stages 𝓜, ∀ x y : s.Pt, Same x y → far B 0 x y ≤ δ →
    ∀ n : ℕ, far B 0 (τ ^ n • x) (τ ^ n • y) ≤ ε := by
  obtain ⟨δ, d, k⟩ := h.correct τ (half_pos p) (eventually_small B (half_pos p))
  refine ⟨δ, d, k.mono fun s k x y e l n => ?_⟩
  obtain ⟨u, m, k⟩ := k x y e l
  exact (far_left B 0 _ _ _).trans ((add_le_add (m 0 _) (by simpa only [one_smul] using k 1 n)).trans (add_halves ε).le)

variable (fixed : ∀ c, 𝓜.act (translation W (scalar c)) B.1 = B)
include fixed

omit h in
theorem far_eq {φ χ : centre W} {c} (e : translation W (scalar c) * φ = χ) {s : Stage 𝓜} (θ) (x y : s.Pt) :
    far B θ (φ • x) (φ • y) = far B θ (χ • x) (χ • y) := by
  simp only [far, val_centre, ← e, 𝓜.act.mul_apply, fixed]

theorem contracts (p : 0 < ε) : ∃ δ > 0, ∃ M, ∀ᶠ s in stages 𝓜, ∀ x y : s.Pt, Same x y → ∀ φ : centre W, M ≤ Z.pos φ.1.1.1 → far B 0 x y ≤ δ →
    ∀ θ > 0, far B θ x y ≤ a / 2 → far B (2 * θ) (φ • x) (φ • y) ≤ ε := by
  obtain ⟨τ, t, double⟩ := h.double
  obtain ⟨C, c, split⟩ := exists_compact_centre t
  obtain ⟨η, e, c, q, near⟩ := h.near c p
  obtain ⟨ζ, z, tiny⟩ := h.tiny (div_pos h.pos four_pos)
  obtain ⟨δ, d, stable⟩ := h.stable τ (lt_min e z)
  obtain ⟨N, large⟩ := pow_unbounded_of_one_lt (2 / c) one_lt_two
  refine ⟨δ, d, N * Z.pos τ.1.1.1, ?_⟩
  filter_upwards [double ζ z, near, tiny, stable] with s double near tiny stable x y e φ m l θ p b
  have stable (n) := le_min_iff.1 (stable x y e l n)
  have deep (n : ℕ) : far B (2 ^ n * θ) (τ ^ n • x) (τ ^ n • y) ≤ a / 2 := by
    induction n with
    | zero => simpa
    | succ n ih =>
      obtain ⟨r, m, u, v⟩ := double _ _ (e.smul _) _ (by positivity) ih
      simp only [pow_succ', mul_smul, mul_assoc]
      exact (far_left B _ _ _ _).trans ((add_le_add (tiny _ _ r m u (stable n).2 _ _) v).trans (by linarith))
  obtain ⟨κ, k, _, eq⟩ := split φ (m.trans' (by positivity))
  have n := Nat.le_floor ((le_div_iff₀ t).2 m)
  rw [far_eq fixed eq, mul_smul, mul_smul]
  refine (far_mono B _ _ ?_).trans (near _ _ (e.smul _) (stable _).1 _ (by positivity) (deep _) κ k)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀' q).1 (large.le.trans (pow_le_pow_right₀ one_le_two n))) p.le

theorem parallel (p : 0 < ε) : ∀ᶠ s in stages 𝓜, ∀ x y : s.Pt, Same x y → far B 0 x y < a / 2 →
    ∃ u ∈ O * O, ∀ (g : ArchimedeanGroup₂) (φ : centre W), 0 ≤ Z.pos φ.1.1.1 → far B 0 ((g * u) • φ • x) (g • φ • y) ≤ ε := by
  obtain ⟨τ, t, -⟩ := h.double
  obtain ⟨C, c, split⟩ := exists_compact_centre t
  obtain ⟨η, e, c, q, near⟩ := h.near c p
  obtain ⟨δ, d, correct⟩ := h.correct τ (lt_min e (div_pos h.pos four_pos)) h.mem_nhds
  filter_upwards [near, correct, h.gap_zero isCompact_empty d] with s near correct gap x y e l
  obtain ⟨r, m, l, -⟩ := gap x y e l
  obtain ⟨u, n, l⟩ := correct _ _ (e.left r) l
  refine ⟨_, Set.mul_mem_mul n m, fun g φ p => ?_⟩
  obtain ⟨κ, k, _, eq⟩ := split φ p
  generalize ⌊Z.pos φ.1.1.1 / Z.pos τ.1.1.1⌋₊ = n at eq
  have l := le_min_iff.1 (l g n)
  obtain ⟨θ, t, b⟩ := exists_depth (a := a / 2) (l.2.trans_lt (by linarith [h.pos]))
  have := (far_mono B _ _ (mul_pos q t).le).trans (near _ _ (((((e.left r).smul _).left u).left g).right g) l.1 θ t b κ k)
  rw [← centre_comm, ← centre_comm, far_eq fixed eq]
  simpa only [mul_smul, centre_comm] using this

theorem isConj : ∃ U ∈ 𝓝 (1 : ArchimedeanGroup₂), ∀ᶠ s in stages 𝓜, ∀ x y : s.Pt, Same x y → far B 0 x y < a / 2 → ∀ φ : centre W, 0 ≤ Z.pos φ.1.1.1 →
    ∀ γ ∈ U, ∀ γ' ∈ U, (∀ g g' : ArchimedeanGroup₂, far B 0 (g • φ • x) (g' • φ • y) = far B 0 (g • γ • x) (g' • γ' • y)) → IsConj γ γ' := by
  obtain ⟨V, v, one⟩ := exists_nhds_conj h.mem_nhds
  obtain ⟨δ, d, free⟩ := h.free v
  have : ∀ᶠ γ : ArchimedeanGroup₂ × ArchimedeanGroup₂ in 𝓝 (1, 1), ∀ u ∈ O * O, u * γ.1 * u⁻¹ * γ.2⁻¹ ∈ O :=
    (h.compact.mul h.compact).eventually_forall_of_forall_eventually fun u _ =>
      Tendsto.eventually_mem (Continuous.tendsto' (by fun_prop) _ 1 (by simp)) h.mem_nhds
  rw [nhds_prod_eq] at this
  obtain ⟨U, u, small⟩ := eventually_prod_self_iff'.1 this
  refine ⟨U, u, ?_⟩
  filter_upwards [free, h.parallel fixed d] with s free k x y e l φ p γ m γ' m' eq
  obtain ⟨u, o, k⟩ := k x y e l
  refine isConj_iff.2 ⟨u, mul_inv_eq_one.1 (one _ (small γ m γ' m' u o) fun g o => free (g • γ' • y) _ o ?_)⟩
  refine (far_left B 0 _ _ ((g * u) • γ • x)).trans (add_le_add ?_ (eq .. ▸ k g φ p))
  simpa only [mul_smul, inv_smul_smul, one_smul] using k (g * u * γ * u⁻¹) 1 (by simp)

end SteinbergRankThree.Separation.Tubes.Laws
