import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.UpperBound.DiagonalTaylor
import Gln.GaussianModel.SteinbergRankThree.Lamination.FrameRank.BuildingVertices

noncomputable section

namespace SteinbergRankThree.Lam.Upper

open Half Function Finset Filter Topology
open scoped NNReal

variable [Datum] {ι : Type} [Fintype ι] {𝕜 : Coef} {f : (ι → Hs) → Cl} {a n : ι → ℕ} {o : ι} {R : ℕ} {B : ℝ≥0} {y z : ι → Hs}

def wt (n : ι → ℕ) (z : ι → Hs) : ℝ≥0 := ∏ b, canon (z b) ^ n b

def fac (n : ι → ℕ) (m : ι → GL (Fin 3) ℚ_[ℓ]) (z : ι → Hs) : Cl := ∏ b, slash 1 (m b) 1 (z b) ^ n b

def pull (n : ι → ℕ) (m : ι → GL (Fin 3) ℚ_[ℓ]) (f : (ι → Hs) → Cl) (z : ι → Hs) : Cl := fac n m z * f (m • z)

theorem isFn_slash_one (m : GL (Fin 3) ℚ_[ℓ]) (b : ι) : IsFn 𝕜 fun z : ι → Hs => slash 1 m 1 (z b) := (IsFn.slash (f := 1) isFn_one 1 m).comp (isFn_apply b)

theorem isFn_fac (n : ι → ℕ) (m) : IsFn 𝕜 (fac n m) := .prod fun b _ => (isFn_slash_one _ b).pow _

theorem isFn_pull (h : IsFn 𝕜 f) (n m) : IsFn 𝕜 (pull n m f) := (isFn_fac n m).mul (h.comp (isFn_pi_smul m))

@[simp] theorem pull_one : pull n 1 f = f := by ext; simp [pull, fac]

theorem pull_pull (k m) : pull n k (pull n m f) = pull n (m * k) f := by
  ext z; simp only [pull, fac, mul_smul, ← mul_assoc, ← prod_mul_distrib, ← mul_pow, Pi.mul_apply, slash_mul]; simp [slash]

theorem pull_sub (m g) : pull n m (f - g) = pull n m f - pull n m g := funext fun _ => mul_sub ..

theorem nnnorm_fac (n m) (z : ι → Hs) : ‖fac n m z‖₊ * wt n (m • z) = wt n z := by
  simp only [fac, wt, nnnorm_prod, nnnorm_pow, ← prod_mul_distrib, ← mul_pow, nnnorm_slash]
  exact prod_congr rfl fun b _ => by simp [mul_right_comm _ (canon (z b))]

theorem canon_eq_one {x : Hs} (h : x ∈ region Hs 0) : canon x = 1 := by simp [canon_of_mem_chamber (region_zero_subset h), Hs.nnnorm_vec_eq_one h]

theorem wt_eq_one (h : z ∈ region _ 0) : wt n z = 1 := by simp [wt, canon_eq_one (mem_region_pi.1 h _)]

theorem coef_le (h : IsFn 𝕜 f) (m : y ∈ region _ R) (l : ∀ z : ι → Hs, (∀ b, spread (y b) (z b) = 1) → ‖f z‖₊ ≤ B) (d : ∀ b, Jet Hs (a b)) :
    ‖coef d f y‖₊ ≤ ℓ ^ (R * ∑ b, a b) * B := by
  have p : (0 : ℝ≥0) < ℓ ^ R := pow_pos ell_pos R
  have := nhdsLT_neBot_of_exists_lt ⟨0, inv_pos.2 p⟩
  rw [pow_mul, ← mul_inv_le_iff₀' (pow_pos p _), ← inv_pow]
  refine le_of_tendsto (x := 𝓝[<] (ℓ ^ R : ℝ≥0)⁻¹) (((tendsto_id.mono_left nhdsWithin_le_nhds).pow _).const_mul _) (eventually_nhdsWithin_of_forall fun r u => ?_)
  replace u : r * ℓ ^ R < 1 := by rwa [← lt_div_iff₀ p, one_div]
  refine le_trans (mul_le_mul_right (pow_le_pow_right_of_le_one' (radius_lt_one (mul_height_lt m u)).le ?_) _)
    ((h.cauchy (mul_height_lt m u)).1 (fun z k => l z fun b => spread_eq_one.2 fun v => ?_) _)
  · rw [Finsupp.degree_eq_sum]
    exact (Fintype.sum_sigma _).trans_le (sum_le_sum fun b _ => (Finsupp.degree_eq_sum _).ge.trans (d b).2.le)
  obtain rfl | n := eq_or_ne v 0
  · simp
  obtain ⟨c, n, e⟩ := exists_norm_smul n
  simpa [nnnorm_smul, n] using (nnnorm_wall_eq (y := z b) (mul_height_lt (mem_region_pi.1 m b) u) (fun i => k ⟨b, i⟩) ⟨_, e, rfl⟩).symm

theorem mem_of_spread (m : y ∈ region _ R) (h : ∀ b, spread (y b) (z b) = 1) : z ∈ region _ R :=
  mem_region_pi.2 fun b => mem_region_iff_height.2 (height_congr (h b) ▸ mem_region_iff_height.1 (mem_region_pi.1 m b))

theorem term_le (m : z ∈ region _ 0) (o) (d : ∀ b, Jet Hs (a b)) : ‖term d (fun _ => z o) z‖₊ ≤ 1 := by
  have (b : ι) (v : Fin 2) : ‖coord (z b) v‖₊ ≤ 1 := by simpa using (mem_region_pi.1 m b).1 v
  simp only [term, monomialAt, nnnorm_prod, nnnorm_pow, sub_eq_add_neg]
  exact prod_le_one fun b _ => prod_le_one fun v _ => pow_le_one' ((IsUltrametricDist.nnnorm_add_le_max ..).trans (by simp [this])) _

variable [DecidableEq ι]

theorem star_le (h : IsFn 𝕜 f) (l : ∀ z ∈ region _ 0, ‖f z‖₊ ≤ B) (m : z ∈ region _ 0) (a o) : ‖star a o f z‖₊ ≤ B := by
  have k : (fun _ : ι => z o) ∈ region _ 0 := mem_region_pi.2 fun _ => mem_region_pi.1 m o
  refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun d _ => ?_
  simpa using mul_le_mul' (coef_le h k (fun y e => l y (mem_of_spread k e)) d) (term_le m o d)

theorem coef_le_of_pull (e : a o = 1) (h : IsFn 𝕜 f) {x : Hs} {k : GL (Fin 3) ℚ_[ℓ]} (m : x ∈ region Hs R) (v : k • x ∈ region Hs 0)
    (l : ∀ z ∈ region _ 0, ‖star a o (pull n (fun _ => k⁻¹) f) z‖₊ ≤ 1) (d : ∀ b, Jet Hs (a b)) :
    ‖coef d f fun _ => x‖₊ ≤ ℓ ^ (R * ∑ b, a b) * canon x ^ ∑ b, n b := by
  have p := isFn_pull h n fun _ => k⁻¹
  have q := isFn_pull (isFn_star p a o) n fun _ => k
  have : Flat a 1 (pull n (fun _ => k) _) :=
    Flat.subst (f := _ - _) (by simpa using (flat_sub_star e p).mono le_rfl k) (p.sub (isFn_star p a o)) (isFn_fac _ _)
  specialize this d x
  rw [pull_sub, pull_pull, show ((fun _ => k⁻¹) * fun _ : ι => k) = 1 from inv_mul_cancel fun _ => k, pull_one, coef_sub h q, sub_eq_zero] at this
  simp only [Pi.one_apply, one_smul] at this
  refine this ▸ coef_le q (mem_region_pi.2 fun _ => m) (fun z s => ?_) d
  have r : (fun _ : ι => k) • z ∈ region _ 0 := mem_of_spread (mem_region_pi.2 fun _ => v) (by simpa using s)
  have := nnnorm_fac n (fun _ => k) z
  rw [wt_eq_one r, mul_one] at this
  rw [pull, nnnorm_mul, this]
  exact (mul_le_of_le_one_right' (l _ r)).trans (by simp [wt, ← canon_congr (s _), prod_pow_eq_pow_sum])

omit [Fintype ι] [DecidableEq ι] in
theorem exists_span {χ : ℝ} (s : Spans χ) : ∃ (C : ℕ) (Δ : Finset Dˣ), ∀ ε > 0, ∀ 𝕜 : Coef, ∀ᶠ N : ℕ in atTop,
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (n a : ι → ℕ) (o : ι) (m : ℕ), ∑ b, n b = N → a o = 1 → ∑ b, a b ≤ m → ∃ t : Finset ((ι → Hs) → Cl),
      (∀ f ∈ t, IsFn 𝕜 f) ∧ #t ≤ (χ + ε) * (N + C * m) ^ 2 * ∏ b, (Fintype.card (Jet Hs (a b)) : ℝ) ∧ ∀ f, IsFn 𝕜 f →
        (∀ δ ∈ Δ, ∀ z ∈ region _ 0, ‖star a o (pull n (fun _ => unitMat δ) f) z‖₊ ≤ 1) →
          star a o f ∈ Submodule.span 𝕜.int t ⊔ Sec 𝕜 (region _ 0) fun _ => (ℓ : ℝ≥0)⁻¹ ^ m := by
  classical
  obtain ⟨R, C, s⟩ := s
  obtain ⟨Δ, v⟩ := exists_finset_vertices (R + 1)
  refine ⟨C * (R + 1), insert 1 (Δ.image (·⁻¹)), fun ε p 𝕜 => (s ε p 𝕜).mono ?_⟩
  rintro _ s ι _ _ n a o m rfl e l
  obtain ⟨t, i, c, s⟩ := s ((R + 1) * m)
  let φ (d : ∀ b, Jet Hs (a b)) : (Hs → Cl) →ₗ[𝕜.int] (ι → Hs) → Cl :=
    ⟨⟨fun g z => g (z o) * term d (fun _ => z o) z, fun _ _ => funext fun _ => add_mul ..⟩, fun c g => funext fun z => mul_assoc c.1 (g (z o)) _⟩
  have u (d) {g} (h : IsFn 𝕜 g) : IsFn 𝕜 (φ d g) := (h.comp (isFn_apply o)).mul (isFn_term (by is_fn) d)
  refine ⟨image₂ (fun g d => φ d g) t univ, forall_mem_image₂.2 fun g h d _ => u d (i g h).1.1, ?_, fun f h b => ?_⟩
  · refine (Nat.cast_le.2 (card_image₂_le ..)).trans ?_
    rw [card_univ, Fintype.card_pi, Nat.cast_mul, Nat.cast_prod]
    gcongr ?_ * _; exact c.trans_eq (by push_cast; ring)
  rw [show star a o f = ∑ d, φ d fun x => coef d f fun _ => x by ext; simp [star, box, φ]]
  refine sum_mem fun d _ => ?_
  have k : IsFn 𝕜 fun x : Hs => coef d f fun _ => x := (isFn_coef h d).comp (by is_fn)
  refine Submodule.mem_comap.1 <| (s.trans (sup_le (c := .comap (φ d) _) (Submodule.span_le.2 fun g m => Submodule.mem_sup_left (Submodule.subset_span
    (mem_image₂_of_mem m (mem_univ d)))) fun g m => Submodule.mem_sup_right (mem_Sec.2 ⟨u d m.1, fun z r => ?_⟩))) ⟨⟨k, fun x r => ?_⟩, k, fun x r => ?_⟩
  · exact (nnnorm_mul ..).trans_le ((mul_le_of_le_of_le_one (m.2 _ (mem_region_pi.1 r o)) (term_le r o d)).trans
      (pow_le_pow_right_of_le_one' (inv_le_one_of_one_le₀ one_lt_ell.le) (Nat.le_mul_of_pos_left _ R.succ_pos)))
  · obtain ⟨y, w, q, z⟩ := k.exists_isVertex (∑ b, n b : ℕ) x
    have r : y ∈ region Hs (R + 1) := mem_region_iff_height.2 ((height_le_spread x y).trans
      ((mul_le_mul' q (mem_region_iff_height.1 r)).trans (pow_succ' ..).ge))
    obtain ⟨δ, j, w⟩ := v y r w
    have := coef_le_of_pull (k := unitMat δ) e h r w (by simpa only [map_inv] using b δ⁻¹ (by simp [j])) d
    simp only [NNReal.rpow_natCast] at z
    rw [← div_le_iff₀ (by simp)] at this
    exact (div_le_iff₀ (by simp)).1 (z.trans (this.trans (pow_le_pow_right₀ one_lt_ell.le (Nat.mul_le_mul_left _ l))))
  · simpa [canon_eq_one r] using coef_le_of_pull (n := n) (k := 1) e h r (by simpa) (by simpa only [map_one, inv_one] using b 1 (by simp)) d

end SteinbergRankThree.Lam.Upper
