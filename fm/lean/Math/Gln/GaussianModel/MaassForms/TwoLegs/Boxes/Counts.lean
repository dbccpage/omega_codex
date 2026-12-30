import Gln.GaussianModel.MaassForms.TwoLegs.Boxes.Lines
import Gln.GaussianModel.MaassForms.TwoLegs.Boxes.Continuity
import Gln.GaussianModel.Foundations.Theta.CountLimit
import Gln.GaussianModel.Foundations.Hecke.Equidistribution

noncomputable section
namespace Maass.Legs.Box
open GaussianFoundations Filter Topology Finset MeasureTheory NumberField NumberField.mixedEmbedding
open GaussianFoundations.Ideles hiding Class fine
open scoped Classical

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] {𝓜 : Matrices τ F Adic.Admissible L} {X X' : Marked F L}
  {δ ε n n' θ θ' : ℝ} {ι : Type*} {l : Filter ι}

theorem fekete {g : Idele F → ℝ} (pos : ∀ x, 0 ≤ g x) (inv : ∀ x b, g (x * Ideles.diag b) = g x)
    (near : ∃ O ∈ 𝓝 (1 : Idele F), ∀ᶠ x in Ideles.fine F, ∀ w ∈ O, g (x * w) ≤ g x + ε)
    (prime : ∃ S ∈ (cofinite : Filter (Place F)), ∀ᶠ x in Ideles.fine F, ∀ p ∈ S, g (x * primeIdele p) ≤ g x + ε) (e : 0 < ε) :
    ∀ᶠ q in Ideles.fine F ×ˢ Ideles.fine F, g q.1 ≤ g q.2 + 3 * ε := by
  obtain ⟨O, o, near⟩ := near
  obtain ⟨S, big, prime⟩ := prime
  obtain ⟨b₁, p1, prime⟩ := eventually_fine.1 prime
  obtain ⟨b, b0, H⟩ := eventually_fine.1 (near.and (tendsto_inorm.eventually_le_const (div_pos p1 (Real.exp_pos 1))))
  have : Nonempty {x : Idele F // inorm x ≤ b} := ⟨realIdele F (-Real.log b), by simp [Real.exp_log b0]⟩
  obtain ⟨⟨x₀, l0⟩, low⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (⨅ x : {x : Idele F // inorm x ≤ b}, g x) e)
  refine ((GaussianFoundations.Theta.exists_prime (QuotientGroup.isOpenMap_coe.image_mem_nhds o) big x₀).prod_mk (tendsto_inorm.eventually_le_const b0)).mono ?_
  rintro ⟨x, x'⟩ ⟨⟨p, s, ⟨w, m, k⟩, l⟩, l'⟩
  obtain ⟨c, k⟩ := QuotientGroup.eq.1 k
  have h1 := prime _ (l.trans ((le_div_iff₀' (Real.exp_pos 1)).1 (H x₀ l0).2)) p s
  rw [div_mul_cancel, show x / primeIdele p = x₀ * w * Ideles.diag c by rw [k]; simp, inv] at h1
  have h2 := ciInf_le (f := fun x : {x : Idele F // inorm x ≤ b} => g x) ⟨0, Set.forall_mem_range.2 fun _ => pos _⟩ ⟨x', l'⟩
  linarith [(H x₀ l0).1 w m]

theorem card_affine {a c : F} (n : c ≠ 0) (h : ∀ b, X' b = X (a + c * b)) : #X'.support = #X.support :=
  card_equiv ((Equiv.mulLeft₀ c n).trans (.addLeft a)) fun b => by simp [h b]

def size (t x : Idele F) : ℝ := volume.real (cube F 1) / inorm t / inorm x

theorem size_pos (t x : Idele F) : 0 < size t x := div_pos (div_pos (volume_cube_pos F one_pos) (inorm_pos t)) (inorm_pos x)

theorem size_eq (t x : Idele F) : size t 1 / inorm x = size t x := by simp [size]

theorem card_points_near (t : Idele F) (d : 0 < δ) : ∀ᶠ x in Ideles.fine F, ∀ z, (points t x z).Nonempty ∧ |#(points t x z) - size t x| ≤ δ * size t x := by
  have v := volume_cube_pos F one_pos
  refine ((tendsto_mul t).eventually ((card_box_bounds F).and (card_box_near (mul_pos d v)))).mono fun x h z => ?_
  have p := inorm_pos (t * x)
  refine ⟨card_pos.1 (Nat.cast_pos.1 (pos_of_mul_pos_right ((half_pos v).trans_le (h.1 _).1) p.le)), ?_⟩
  rw [size, div_div, ← map_mul, sub_div' p.ne', abs_div, abs_of_pos p, ← mul_div_assoc, mul_comm]
  exact div_le_div_of_nonneg_right (h.2 _).le p.le

theorem tendsto_points (t : Idele F) {x : ι → Idele F} (h : Tendsto x l (Ideles.fine F)) (z : ι → Adele F) :
    Tendsto (fun i => inorm (x i) * #(points t (x i) (z i))) l (𝓝 (size t 1)) := by
  simpa [size, points, card_box, mul_assoc, (inorm_pos t).ne'] using
    (tendsto_sites isCompact_cube subset_rfl null_frontier_cube ((tendsto_mul t).comp h) (t.1 * z ·)).div_const (inorm t)

theorem tendsto_share (P : Pattern L (mixedSpace F)) (t : Idele F) {x : ι → Idele F} (h : Tendsto x l (Ideles.fine F)) (z : ι → Adele F) :
    Tendsto (fun i => (#(P.line (x i) (z i)).support / #(points t (x i) (z i)) : ℝ)) l (𝓝 (P.mass / size t 1)) :=
  ((P.tendsto_card_support h z).div (tendsto_points t h z) (size_pos ..).ne').congr fun _ => mul_div_mul_left _ _ (inorm_pos _).ne'

section
variable (H : ExactLine 𝓜)
include H

theorem profile_nonneg (p : 0 ≤ n) : 0 ≤ profile 𝓜 X n θ := div_nonneg (count_nonneg H one_pos) p

theorem profile_near (p : 0 < n) (p' : 0 < n') (m : θ ∈ Set.Icc 0 1) (a : |n' - n| ≤ δ * n)
    (b : ∀ D, count 𝓜 X' 1 D ≤ count 𝓜 X 1 D + δ * n) (c : ∀ D, count 𝓜 X 1 D ≤ count 𝓜 X' 1 D + δ * n) :
    |profile 𝓜 X' n' θ - profile 𝓜 X n θ| ≤ 3 * δ := by
  have r : |profile 𝓜 X' n' θ| ≤ 1 := le_trans (by
    simpa [profile, count_of_nonpos H, abs_of_nonneg m.1] using abs_profile_sub H p'.le (X := X') (θ' := θ) (θ := 0)) m.2
  have h1 : |profile 𝓜 X' n' θ * (n' - n)| ≤ δ * n := by grw [abs_mul, r, one_mul, a]
  have h2 : |count 𝓜 X 1 (θ * n') - count 𝓜 X 1 (θ * n)| ≤ δ * n := by
    grw [abs_count_sub H one_pos, ← mul_sub, abs_mul, abs_of_nonneg m.1, m.2, one_mul, a]
  have e : profile 𝓜 X n θ * n = _ := div_mul_cancel₀ _ p.ne'
  have e' : profile 𝓜 X' n' θ * n' = _ := div_mul_cancel₀ _ p'.ne'
  rw [abs_le] at h1 h2 ⊢
  constructor <;> refine le_of_mul_le_mul_right ?_ p <;> linarith [b (θ * n'), c (θ * n')]

theorem profile_points (P : Pattern L (mixedSpace F)) (t : Idele F) (m : θ ∈ Set.Icc 0 1) (d : 0 < δ) :
    ∀ᶠ x in Ideles.fine F, ∀ z, |profile 𝓜 (P.line x z) #(points t x z) θ - profile 𝓜 (P.line x 0) (size t x) θ| ≤ 3 * δ := by
  filter_upwards [card_points_near t d, P.count_address H (mul_pos d (size_pos t 1))] with x a b z
  rw [mul_div_assoc, size_eq] at b
  exact profile_near H (size_pos t x) (mod_cast (a z).1.card_pos) m (a z).2 (b _ _) (b _ _)

theorem profile_idele (P : Pattern L (mixedSpace F)) (t : Idele F) (m : θ ∈ Set.Icc 0 1) (d : 0 < δ) : ∃ O ∈ 𝓝 (1 : Idele F),
    ∀ᶠ x in Ideles.fine F, ∀ w ∈ O, |profile 𝓜 (P.line (x * w) 0) (size t (x * w)) θ - profile 𝓜 (P.line x 0) (size t x) θ| ≤ 3 * δ := by
  obtain ⟨O, o, h⟩ := P.differ_idele (mul_pos d (size_pos t 1)) 0
  refine ⟨_, inter_mem o (Metric.tendsto_nhds.1 ((continuous_inorm.tendsto' 1 1 (map_one _)).inv₀ one_ne_zero) δ d), h.mono fun x h w k => ?_⟩
  specialize h w k.1
  rw [mul_div_assoc, size_eq] at h
  refine profile_near H (size_pos ..) (size_pos ..) m ?_ (fun _ => by simpa using h.symm.count_le H one_pos) fun _ => by simpa using h.count_le H one_pos
  rw [show size t (x * w) - size t x = ((inorm w)⁻¹ - 1⁻¹) * size t x by simp only [size, map_mul]; ring, abs_mul, abs_of_pos (size_pos t x)]
  exact mul_le_mul_of_nonneg_right (le_of_lt k.2) (size_pos t x).le

end

theorem tendsto_prime {x : ι → Idele F} (h : Tendsto x l (Ideles.fine F)) (p : ι → Place F) (j : ι → ℕ) :
    Tendsto (fun i => x i * primeIdele (p i) ^ j i) l (Ideles.fine F) :=
  tendsto_comap_iff.2 (squeeze_zero (fun _ => (inorm_pos _).le) (fun _ => GaussianFoundations.Theta.inorm_mul_prime ..) (tendsto_inorm.comp h))

theorem eventually_prime {Q : Idele F → Prop} (h : ∀ᶠ x in Ideles.fine F, Q x) : ∀ᶠ x in Ideles.fine F, ∀ p (j : ℕ), Q (x * primeIdele p ^ j) :=
  eventually_fine.2 ((eventually_fine.1 h).imp fun _ h => ⟨h.1, fun _ l _ _ => h.2 _ ((GaussianFoundations.Theta.inorm_mul_prime ..).trans l)⟩)

theorem isRadius_points (t : Idele F) : ∀ᶠ x in Ideles.fine F, ∀ z, IsRadius (points t x z) (GaussianFoundations.Theta.radius (t * x)) (GaussianFoundations.Theta.radiusSize F / inorm (t * x)) :=
  ((tendsto_mul t).eventually (tendsto_inorm.eventually_le_const one_pos)).mono fun _ l _ => GaussianFoundations.Theta.isRadius l _

theorem bubbling_points (t : Idele F) (d : 0 < δ) : ∃ S ∈ (cofinite : Filter (Place F)), ∀ᶠ x in Ideles.fine F, ∀ p ∈ S, ‖ev p t.1‖ = 1 ∧ ∀ (j : ℕ) (z),
    Bubbling (points t (x * primeIdele p ^ j) z) (GaussianFoundations.Theta.radius (t * (x * primeIdele p ^ j))) p (ord p (t * x)) (GaussianFoundations.Theta.density F / inorm (t * x)) δ :=
  let ⟨_, big, h⟩ := exists_fits F d
  ⟨_, inter_mem big (eventually_unit t), ((tendsto_mul t).eventually h).mono fun x h p m => ⟨m.2, fun j z => by rw [points, ← mul_assoc]; exact h p m.1 j _⟩⟩

variable [ExactLines] [HasBlocks] (𝓦 : Wide τ F L) (P : Pattern L (mixedSpace F)) {t : Idele F} (T : ∀ w, P.mark w ≠ ⊤ → t.1 * w ∈ cube F 1)
include T

omit [ExactLines] [HasBlocks] in
theorem support_subset (x z) : (P.line x z).support ⊆ points t x z := fun _ h => mem_points.2 (T _ (Marked.mem_support.1 h))

theorem profile_le (m : θ ∈ Set.Icc 0 1) (e : 0 < ε) : ∀ᶠ q in Ideles.fine F ×ˢ Ideles.fine F, ∀ z z',
    profile 𝓦.toMatrices (P.line q.1 z) #(points t q.1 z) θ ≤ profile 𝓦.toMatrices (P.line q.2 z') #(points t q.2 z') θ + ε := by
  have H := ExactLines.out 𝓦
  have d : 0 < ε / 27 := by positivity
  have near := profile_points H P t m d
  refine ((fekete (g := fun x => profile 𝓦.toMatrices (P.line x 0) (size t x) θ) (ε := 7 * (ε / 27)) (fun _ => profile_nonneg H (size_pos ..).le)
    (fun x b => ?_) ?_ ?_ (by positivity)).and (near.prod_mk near)).mono fun q h z z' => by linarith [h.1, abs_le.1 (h.2.1 z), abs_le.1 (h.2.2 z')]
  · rw [profile, count_affine H one_pos b.ne_zero (X := P.line x 0) (a := 0) (by simp only [Pattern.line_toFun, site_mul_diag, zero_add, implies_true])]
    simp only [profile, size, map_mul, inorm_diag, mul_one]
  · exact (profile_idele H P t m d).imp fun _ h => ⟨h.1, h.2.mono fun x h w m => by linarith [abs_le.1 (h w m)]⟩
  obtain ⟨h, pos, B⟩ := exists_profile_le 𝓦 d
  obtain ⟨S, big, fits⟩ := bubbling_points t pos
  refine ⟨S, big, ?_⟩
  filter_upwards [fits, near, eventually_prime (near.and ((card_points_near t d).and (isRadius_points t)))] with x fits near k p s
  obtain ⟨near', n, r⟩ := k p 1
  obtain ⟨a, i, l⟩ := B (support_subset P T _ 0) (n 0).1 (r 0) ((fits p s).2 1 0) θ m
  conv_rhs at l => rw [card_close i, profile, ← count_affine H one_pos one_ne_zero (keep_points P (fits p s).1 i), ← profile]
  rw [← pow_one (primeIdele p)]
  linarith [abs_le.1 (near' 0), abs_le.1 (near (site (x * primeIdele p ^ 1) 0 a))]

theorem profile_uniform (e : 0 < ε) : ∀ᶠ q in Ideles.fine F ×ˢ Ideles.fine F, ∀ θ ∈ Set.Icc 0 1, ∀ z z',
    profile 𝓦.toMatrices (P.line q.1 z) #(points t q.1 z) θ ≤ profile 𝓦.toMatrices (P.line q.2 z') #(points t q.2 z') θ + ε := by
  obtain ⟨S, s, f, c⟩ := finite_cover_balls_of_compact (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (by positivity : 0 < ε / 3)
  refine (f.eventually_all.2 fun _ m => profile_le 𝓦 P T (s m) (by positivity : 0 < ε / 3)).mono fun q h θ m z z' => ?_
  obtain ⟨θ', m, l⟩ := Set.mem_iUnion₂.1 (c m)
  have k (x z) := abs_le.1 ((abs_profile_sub (ExactLines.out 𝓦) (X := P.line x z) (#(points t x z)).cast_nonneg).trans (le_of_lt l))
  linarith [k q.1 z, k q.2 z', h θ' m z z']

end Maass.Legs.Box
