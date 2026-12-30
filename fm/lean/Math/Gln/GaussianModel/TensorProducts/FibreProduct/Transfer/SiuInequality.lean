import Gln.GaussianModel.TensorProducts.FibreProduct.Transfer.PolytopeClasses

noncomputable section
namespace GaussianTensorProducts.Product.Transfer
open Grand Grand.Toric Grand.Place FormsAsCovers.Graph Filter Topology
open Chow (of map)

variable {E E' : Type} [AddCommGroup E] [AddCommGroup E'] {m a d : ℕ} {f : E →+ E'}

def SiuInequalityTransfer (Z : Numbers E a) (Y : Numbers E' m) (f : E →+ E') : Prop := ∀ ε > (0 : ℝ), ∃ θ > (0 : ℝ), ∀ ⦃x y A⦄, NestedPolytopeClasses x y → IsFree A →
  top Z (y + A) < top Z (x + A) + θ * top Z A → ∀ ⦃X⦄, IsFree X → (1 - ε) * top Y (map f y + X) ≤ top Y (map f (x + A) + X)

def Leads (Z : Numbers E a) (Y : Numbers E' m) (f : E →+ E') : Prop := ∃ R, IsFree R ∧ ∃ c > (0 : ℝ), ∀ ⦃x⦄, IsFree x →
  Tendsto (fun t : ℕ => top Y ((t : ℝ) • map f x + R) / t ^ a) atTop (𝓝 (c * top Z x))

section
variable {Z : Numbers E a} {Y : Numbers E' m}

theorem Leads.siu_theorem (l : Leads Z Y f) (s : SiuInequalityTransfer Y Y (.id E')) : SiuInequalityTransfer Z Y f := fun ε e => by
  obtain ⟨R, r, c, c0, lim⟩ := l
  refine (s ε e).imp fun θ => .imp_right fun s x y A h hA lt X hX => ?_
  have := (lim (h.right.add hA)).eventually_lt ((lim (h.left.add hA)).add ((lim hA).const_mul θ)) (by linear_combination c * lt)
  refine ge_of_tendsto (tendsto_pow Y.num _ R m) ?_
  filter_upwards [this, eventually_gt_atTop 0] with t lt t0
  rw [← mul_div_assoc, ← add_div, div_lt_div_iff_of_pos_right (by positivity)] at lt
  have := s ((h.map f).nat t) (A := (t : ℝ) • map f A + R) (by free) (by simpa [add_assoc] using lt) (hX.nat t)
  rw [Chow.map_id, AlgHom.id_apply, AlgHom.id_apply, ← smul_add, top_smul] at this
  rw [le_div_iff₀ (by positivity), mul_right_comm, mul_assoc]
  exact this.trans_eq (congrArg (top Y) (by rw [map_add]; module))

theorem Leads.siuInequalityTransfer_self_of_leads [Module ℚ E'] (l : Leads Z Y f) (s : SiuInequalityTransfer Z Y f) : SiuInequalityTransfer Z Z (.id E) := fun ε e => by
  obtain ⟨R, r, c, c0, lim⟩ := l
  refine (s ε e).imp fun θ => .imp_right fun s x y A h hA lt X hX => le_of_mul_le_mul_left ?_ c0
  rw [Chow.map_id, mul_left_comm]
  refine le_of_tendsto_of_tendsto ((lim (h.right.add hX)).const_mul _) (lim ((h.left.add hA).add hX)) ((eventually_gt_atTop 0).mono fun t t0 => ?_)
  have eq (w) : top Y ((t : ℝ) • map f (w + X) + R) = t ^ m * top Y (map f w + (map f X + (((t : ℚ)⁻¹ : ℚ) : ℝ) • R)) := by
    rw [← top_smul]; simp [t0.ne', add_assoc]
  dsimp only
  rw [eq, eq, ← mul_div_assoc, mul_left_comm]
  gcongr; exact s h hA lt ((hX.map f).add (r.rat (by positivity)))

end

variable [Module ℚ E] {Z : Numbers E (a + 1)}

omit [Module ℚ E] in
theorem top_add_seg (Z : Numbers E (a + 1)) (t : ℝ) (φ : E) (H) : top Z (t • of (seg φ) + H) = top Z H + t * (a + 1) * Z.num (of (seg φ) * H ^ a) := by
  obtain ⟨w, e⟩ := sq_dvd_add_pow_sub_sub (t • of (seg φ)) H (a + 1)
  rw [smul_pow, show of (seg φ) ^ 2 = 0 from Chow.of_posPart_sq φ, smul_zero, zero_mul, sub_sub, sub_eq_zero] at e
  rw [top, add_comm _ H, e, ← nsmul_eq_mul', map_add, map_nsmul]
  simp [top, mul_comm (H ^ a)]; ring

theorem SiuInequalityTransfer.exists_degree_le (s : SiuInequalityTransfer Z Z (.id E)) {A : Val E → ℝ} (z : IsZonotope A) (big : 0 < top Z (of A)) : ∃ θ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ ⦃x⦄, IsFree x →
    top Z (x + of A) < top Z (of A) + θ → ∀ ⦃H⦄, IsFree H → Z.num (x * H ^ a) ≤ C * Z.num (of A * H ^ a) := by
  obtain ⟨θ, θ0, s⟩ := s (1 / 2) (by simp)
  replace s {x A X} (hx : IsFree x) (hA : IsFree A) (lt : top Z (x + A) < top Z A + θ * top Z A) (hX : IsFree X) : top Z (x + X) ≤ 2 * top Z (A + X) := by
    have := s hx.zero_le hA (by simpa) hX
    simp only [Chow.map_id, AlgHom.id_apply, zero_add] at this; linarith
  have hA := free_of z.polytope
  obtain ⟨k, iter⟩ : ∃ k : ℕ, ∀ ⦃t : ℚ⦄, 0 < t → ∀ ⦃H⦄, IsFree H → t * (a + 1) * Z.num (of A * H ^ a) < θ * top Z H →
      ∀ ⦃X⦄, IsFree X → top Z ((t : ℝ) • of A + X) ≤ 2 ^ k * top Z ((k : ℝ) • H + X) := by
    clear big hA
    induction z with
    | lin φ => exact ⟨0, by simp [show of (Toric.lin φ) = 0 from Chow.of_unit φ]⟩
    | @add_seg A z φ ih =>
      obtain ⟨k, ih⟩ := ih
      have hA := free_of z.polytope
      have hφ := free_of (isPolytope_seg φ)
      refine ⟨k + 1, fun t t0 H h lt X hX => ?_⟩
      rw [Chow.of_add z.polytope.toric (isToric_seg φ)] at lt ⊢
      rw [add_mul (of A), map_add] at lt
      have p : 0 < (t : ℝ) * (a + 1) := by positivity
      rw [smul_add, add_assoc]
      grw [ih t0 h (by nlinarith [hφ.mul_nonneg Z (pow_mem h.nef a)]) (by free), add_left_comm,
        s (hφ.rat t0) h (by rw [top_add_seg]; nlinarith [hA.mul_nonneg Z (pow_mem h.nef a)]) (by free)]
      rw [← mul_assoc, pow_succ]
      exact le_of_eq (congrArg (_ * top Z ·) (by push_cast; module))
  obtain ⟨K, K0, eK⟩ : ∃ K > (0 : ℝ), 2 * (2 ^ k * (k + 1) ^ (a + 1)) = K := ⟨_, by positivity, rfl⟩
  refine ⟨_, mul_pos θ0 big, 2 * K * (a + 1) / θ, by positivity, fun x hx lt => ?_⟩
  have key {H} (h : IsFree H) (v : 0 < top Z H) : Z.num (x * H ^ a) ≤ 2 * K * (a + 1) / θ * Z.num (of A * H ^ a) := by
    by_contra! gt
    have q := hA.mul_nonneg Z (pow_mem h.nef a)
    have p : 0 < Z.num (x * H ^ a) := gt.trans_le' (by positivity)
    obtain ⟨t, lo, hi⟩ := exists_rat_btwn (lt_two_mul_self (show 0 < K * top Z H / Z.num (x * H ^ a) by positivity))
    have t0 : 0 < t := Rat.cast_pos.1 (lo.trans' (by positivity))
    have small : t * (a + 1) * Z.num (of A * H ^ a) < θ * top Z H := by
      grw [hi.le]; field_simp at gt ⊢; linarith
    have eq (w) : top Z ((t : ℝ) • w + H) = t ^ (a + 1) * top Z (w + ((t⁻¹ : ℚ) : ℝ) • H) := by rw [← top_smul]; simp [t0.ne']
    have one := mul_le_mul_of_nonneg_left (s hx hA lt (h.rat (inv_pos.2 t0))) (show 0 ≤ (t : ℝ) ^ (a + 1) by positivity)
    rw [mul_left_comm, ← eq, ← eq] at one
    have two := iter t0 h small h
    rw [show (k : ℝ) • H + H = (k + 1 : ℝ) • H by module, top_smul] at two
    have three := (hx.rat t0).le_top h Z
    rw [smul_mul_assoc, map_smul, smul_eq_mul] at three
    rw [div_lt_iff₀ p, ← eK] at lo; linarith
  intro H h
  have lim (w) := tendsto_pow (Z.num ∘ₗ LinearMap.mulLeft ℝ w) H (of A) a
  refine le_of_tendsto_of_tendsto' (lim x) ((lim (of A)).const_mul _) fun t => ?_
  rw [← mul_div_assoc]; gcongr
  exact key (by free) (big.trans_le (add_comm (of A) _ ▸ (hA.le_add (h.nat t)).top_le Z))

theorem SiuInequalityTransfer.exists_sized (s : SiuInequalityTransfer Z Z (.id E)) (big : ∃ x, IsFree x ∧ 0 < top Z x) {Y : Numbers E' m} {R : Chow E'} {b : ℕ} (r : IsFree R)
    (eq : ∀ x, Z.num x = Y.num (map f x * R ^ b)) {Q} (q : IsPolytope Q) : ∃ A, IsPolytope A ∧ 0 < top Z (of A) ∧ ∃ C : ℝ, ∀ ⦃N M⦄, IsPolytope N → 0 ≤ N → 0 ≤ M →
      Below Y (a + b) Q (fun G => N (G.comp f)) M → Below Z a A N (C * M) := by
  obtain ⟨A, z, big⟩ : ∃ A, IsZonotope A ∧ 0 < top Z (of A) := by
    obtain ⟨_, ⟨P, p, -, rfl⟩, big⟩ := big
    obtain ⟨B, h, z⟩ := p.exists_zonotope
    exact ⟨_, z, big.trans_le (Chow.of_add p.toric h.toric ▸ ((free_of p).le_add (free_of h)).top_le Z)⟩
  have hA := free_of z.polytope
  obtain ⟨θ, θ0, C, C0, degree⟩ := s.exists_degree_le z big
  obtain ⟨K, K0, bound⟩ : ∃ K > 0, ∀ {x M}, IsFree x → 0 ≤ M → M ≤ 1 → (∀ H, IsFree H → Y.num (map f x * H ^ (a + b)) ≤ M * Y.num (of Q * H ^ (a + b))) →
      Z.num (x * (of A + (x + of A)) ^ a) ≤ M * K := by
    obtain ⟨B, hB, B0, eB⟩ : IsFree (map f (of A + of A) + R) := by free
    refine (Below.exists_bound Y (a + b) (q.add hB) 1).imp fun K => .imp_right fun bound x M hx M0 M1 le => ?_
    obtain ⟨N, n, N0, eN⟩ := hx.map f
    have pos {P H} (p : IsPolytope P) (h : IsPolytope H) := num_nonneg' Y p (pow_mem (of_mem_nef h) (a + b))
    have sum : of (N + B) = map f (of A + (x + of A)) + R := by rw [Chow.of_add n.toric hB.toric, eN, eB]; simp only [map_add]; ring
    have hw : IsFree (map f (of A + (x + of A))) := by free
    rw [eq, map_mul (Chow.map f), map_pow (Chow.map f), mul_assoc, ← eN]
    refine bound (n.add hB) ⟨(n.add hB).toric, fun h => ?_⟩ ⟨n.toric, fun h => ?_⟩ M0 ?_
    · rw [posPart_eq_self.2 (add_nonneg N0 B0), Chow.of_add n.toric hB.toric, Chow.of_add q.toric hB.toric, eN]
      simp only [add_mul, map_add]; nlinarith [le _ (free_of h), pos q h]
    · rw [posPart_eq_self.2 N0, Chow.of_add q.toric hB.toric, eN, add_mul, map_add]; nlinarith [le _ (free_of h), pos hB h]
    rw [sum, pow_add]; exact ((Under.left hw.nef r.nef).pow a).mul ((Under.right hw.nef r.nef).pow b)
  obtain ⟨δ, δ0 : 0 < δ, δ1, small⟩ := ((eventually_le_nhds one_pos).and (ContinuousAt.eventually_lt (f := fun δ : ℝ => (a + 1) * (δ * K)) (g := fun _ => θ) (x₀ := 0)
    (by fun_prop) (by fun_prop) (by simpa))).exists_gt
  refine ⟨A, z.polytope, big, C / δ, fun N M n N0 M0 below => ⟨n.toric, fun {H} h => ?_⟩⟩
  have hN := free_of n
  have pos := hA.mul_nonneg Z (pow_mem (of_mem_nef h) a)
  rw [posPart_eq_self.2 N0, div_mul_eq_mul_div, mul_div_assoc]
  refine ge_of_tendsto (x := 𝓝[>] (M / δ)) (((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul C).mul_const _) (eventually_mem_nhdsWithin.mono fun u (lt : _ < u) => ?_)
  obtain ⟨t, lo, hi⟩ := exists_rat_btwn lt
  have t0 : 0 < t := Rat.cast_pos.1 (lo.trans_le' (by positivity))
  have hx := hN.rat (inv_pos.2 t0)
  have := degree hx ?_ (free_of h)
  · rw [smul_mul_assoc, map_smul, smul_eq_mul, Rat.cast_inv, inv_mul_le_iff₀ (by positivity)] at this
    grw [this, hi, id]; linarith
  have diff := (hx.zero_le.add hA.le).top_sub_le Z
  rw [zero_add, add_sub_cancel_right] at diff
  refine sub_lt_iff_lt_add'.1 (diff.trans_lt (lt_of_le_of_lt ?_ small))
  gcongr
  refine bound hx δ0.le δ1 ?_
  rintro _ ⟨H, h, -, rfl⟩
  have := below.le h
  rw [(posPart_eq_self (a := fun G : Val E' => N (G.comp f))).2 fun _ => N0 _, ← Chow.map_of f n.toric] at this
  rw [map_smul, smul_mul_assoc, map_smul, smul_eq_mul, Rat.cast_inv, inv_mul_le_iff₀ (by positivity), ← mul_assoc]
  exact this.trans (mul_le_mul_of_nonneg_right ((div_le_iff₀ δ0).1 lo.le) (num_nonneg' Y q (pow_mem (of_mem_nef h) _)))

end GaussianTensorProducts.Product.Transfer
