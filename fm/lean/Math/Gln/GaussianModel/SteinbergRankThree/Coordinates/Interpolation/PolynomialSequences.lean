import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Binomials
import Gln.GaussianModel.MaassForms.AdicConstants.Conditions

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology Maass Maass.Adic Real

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {z ζ : Fin 3 → F}
  {m m' : σ → ℕ} {f g : σ → Pol F} {B w δ r : ℝ} {A A' : Addr → ℝ} {a : σ → Matrix (Fin 3) (Fin 3) ℚ_[ℓ]} {v : σ → Fin 3 → F}

theorem unitDeg_div (w : ℝ) (m : σ → ℕ) (i) : w * unitDeg m i / ℓ ^ (3 * m i) = w * σ.N i := by
  have : (ℓ : ℝ) ≠ 0 := NeZero.ne _
  rw [unitDeg]; push_cast; field_simp

omit [Datum] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] in
theorem below_nonpos {f : Pol F} {d : ℝ} (b : f ∈ below F d) (l : d ≤ 0) : f = 0 :=
  MvPolynomial.ext _ _ fun n => by_contra fun e => ((mem_below.1 b n e 0).trans_le l).not_ge (Nat.cast_nonneg _)

omit [Datum] in
theorem le_of_le_max_mul {s t θ : ℝ} (l : θ < 1) (p : 0 ≤ t) (h : s ≤ max (θ * s) t) : s ≤ t := by
  obtain h | h := le_max_iff.1 h <;> nlinarith

omit [IsUltrametricDist F] in
theorem size_abs (z : Fin 3 → F) (m : ℕ) (r : ℝ) : size z m (fun _ => |r|) = size z m fun _ => r := by
  ext; simp only [size, gauss, abs_abs]

theorem size_one_hasse_le {m : ℕ} (e) (f : Pol F) : size z m 1 (hasse e f) ≤ size z m 1 f := by
  simpa using size_hasse_le (z := z) (m := m) (f := f) zero_le_one e

theorem eventually_slack_le (P : σ.Poly fun i => ℓ ^ m i) (w : ℝ) (n : ℕ) (p : 0 < δ) :
    ∀ᶠ i in σ.𝒰, (w * unitDeg m i + 2) ^ n ≤ exp (δ * σ.N i) := by
  filter_upwards [((((Scale.Poly.const ⌈|w|⌉₊).mul (Scale.Poly.N.mul (P.pow 3))).add (.const 2)).pow n).le_exp p] with i l
  refine le_trans ?_ l
  grw [le_abs_self (_ ^ n), abs_pow, abs_add_le, abs_mul, Nat.abs_cast, abs_two, unitDeg, pow_mul']
  push_cast; gcongr; exact Nat.le_ceil _

variable (F) in
theorem eventually_norm_polyInverse_le (P : σ.Poly fun i => ℓ ^ m i) (B w : ℝ) (p : 0 < δ) :
    ∀ᶠ i in σ.𝒰, ∀ z : Fin 3 → F, HasBoundedDistortion z B → ∀ f, ‖polyInverse z m w i f‖ ≤ exp (δ * σ.N i) * size z (m i) 0 f := by
  filter_upwards [eventually_slack_le P w (3 * slack B) p] with i l z h f
  have := size_nonneg (z := z) (m := m i) (ρ := 0) (f := f)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  exact (h.norm_coef₃_le_size (fun j => (Nat.lt_ceil.1 (k j).2).le) f).trans (by gcongr)

variable (F) in
theorem eventually_size_poly_le (P : σ.Poly fun i => ℓ ^ m i) (p : 0 ≤ r) (l : 3 * w * (B * r) ^ 3 < δ) :
    ∀ᶠ i in σ.𝒰, ∀ z : Fin 3 → F, HasBoundedDistortion z B → ∀ x : Idx m w i → F, size z (m i) (fun _ => r) (poly z i x) ≤ exp (δ * σ.N i) * ‖x‖ := by
  filter_upwards [eventually_slack_le P w (slack B * 3) (sub_pos.2 l)] with i l z h x
  rw [poly, Fintype.linearCombination_apply]
  refine size_sum_le (by positivity) fun k _ => ?_
  have b (j) : (k j : ℝ) ≤ w * unitDeg m i := (Nat.lt_ceil.1 (k j).2).le
  have c (j) : (k j : ℝ) / ℓ ^ (3 * m i) * potential z r ≤ w * σ.N i * (B * r) ^ 3 := by
    have := h.pos
    grw [h.potential_le p, b, unitDeg_div]
  grw [size_smul, mul_comm]
  refine mul_le_mul ?_ (norm_le_pi_norm x k) (norm_nonneg _) (exp_nonneg _)
  calc _ ≤ _ := h.size_binom₃_le (fun _ => p) _
    _ ≤ (∏ j, (k j + 2 : ℝ) ^ slack B) * exp (∑ _ : Fin 3, w * σ.N i * (B * r) ^ 3) := by gcongr _ * exp (∑ j, ?_) with j; exact c j
    _ ≤ (∏ _ : Fin 3, (w * unitDeg m i + 2) ^ slack B) * exp (∑ _ : Fin 3, w * σ.N i * (B * r) ^ 3) := by gcongr with j; exact b j
    _ ≤ _ := by grw [Fin.prod_const, ← pow_mul, l, ← exp_add, Fin.sum_const]; exact exp_le_exp.2 (le_of_eq (by ring))

variable (F) in
theorem eventually_size_le (P : σ.Poly fun i => ℓ ^ m i) (p : 0 ≤ r) (l : 3 * w * (B * r) ^ 3 < δ) :
    ∀ᶠ i in σ.𝒰, ∀ z : Fin 3 → F, HasBoundedDistortion z B → ∀ f ∈ below F (w * unitDeg m i),
      size z (m i) (fun _ => r) f ≤ exp (δ * σ.N i) * size z (m i) 0 f := by
  filter_upwards [eventually_slack_le P w (6 * slack B) (sub_pos.2 l)] with i l z h f b
  obtain n | n := le_total w 0
  · simp [below_nonpos b (mul_nonpos_of_nonpos_of_nonneg n (Nat.cast_nonneg _))]
  refine (h.size_le b fun _ => p).trans (mul_le_mul_of_nonneg_right ?_ size_nonneg)
  grw [l, unitDeg_div, Fin.sum_const, h.potential_le p, ← exp_add]; exact exp_le_exp.2 (le_of_eq (by ring))

def Faint (z : Fin 3 → F) (m : σ → ℕ) (f : σ → Pol F) : Prop :=
  Null fun i (p : matricesWithRowsInSubgroup (m i) × (Fin 3 →₀ ℕ)) => (shifted (site z p.1) (f i)).coeff p.2

def OfDegree (m : σ → ℕ) (w : ℝ) (f : σ → Pol F) : Prop := ∀ᶠ i in σ.𝒰, f i ∈ below F (w * unitDeg m i)

omit [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] in
theorem OfDegree.shifted (h : OfDegree m w f) (v : σ → Fin 3 → F) : OfDegree m w fun i => shifted (v i) (f i) :=
  Eventually.mono h fun _ b => shifted_mem_below b _

omit [IsUltrametricDist F] in
theorem ofDegree_poly (z : Fin 3 → F) (x : ∀ i, Idx m w i → F) : OfDegree m w fun i => poly z i (x i) :=
  .of_forall fun _ => poly_mem_below _

theorem tame_iff : Tame z m f ↔ ∃ C, ∀ᶠ i in σ.𝒰, size z (m i) 1 (f i) ≤ exp (C * σ.N i) := by
  simp only [Tame, Moderate, size_one_le_iff, Prod.forall, Subtype.forall]

theorem faint_iff : Faint z m f ↔ ∀ C, ∀ᶠ i in σ.𝒰, size z (m i) 1 (f i) ≤ exp (C * σ.N i) := by
  simp only [Faint, Null, size_one_le_iff, Prod.forall, Subtype.forall]

theorem Faint.tame (h : Faint z m f) : Tame z m f := Null.moderate h

theorem Tame.add (h : Tame z m f) (h' : Tame z m g) : Tame z m fun i => f i + g i := by
  simp only [Tame, map_add]; exact Moderate.add h h'

theorem Tame.sub (h : Tame z m f) (h' : Tame z m g) : Tame z m fun i => f i - g i := by
  simp only [Tame, map_sub]; exact Moderate.sub h h'

theorem Tame.mul (h : Tame z m f) (h' : Tame z m g) : Tame z m fun i => f i * g i := by
  obtain ⟨⟨C, h⟩, C', h'⟩ := And.intro (tame_iff.1 h) (tame_iff.1 h')
  refine tame_iff.2 ⟨C + C', ?_⟩
  filter_upwards [h, h'] with i a b
  rw [add_mul, exp_add]; exact size_mul_le.trans (mul_le_mul a b size_nonneg (exp_nonneg _))

theorem Tame.hasse (h : Tame z m f) (e : σ → Fin 3 →₀ ℕ) : Tame z m fun i => hasse (e i) (f i) :=
  tame_iff.2 ((tame_iff.1 h).imp fun _ h => h.mono fun _ => (size_one_hasse_le _ _).trans)

theorem Tame.shifted_site (h : Tame z m f) (c : ∀ᶠ i in σ.𝒰, a i ∈ matricesWithRowsInSubgroup (m i)) : Tame z m fun i => shifted (site z (a i)) (f i) := by
  refine tame_iff.2 ((tame_iff.1 h).imp fun _ h => ?_)
  filter_upwards [h, c] with i h c; rwa [size_shifted_site c]

theorem Faint.add (h : Faint z m f) (h' : Faint z m g) : Faint z m fun i => f i + g i := by
  simp only [Faint, map_add]; exact Null.add h h'

theorem Faint.sub (h : Faint z m f) (h' : Faint z m g) : Faint z m fun i => f i - g i := by
  simp only [Faint, map_sub]; exact Null.sub h h'

theorem Faint.mul (h : Faint z m f) (h' : Tame z m g) : Faint z m fun i => f i * g i := by
  obtain ⟨C', h'⟩ := tame_iff.1 h'
  refine faint_iff.2 fun C => ?_
  filter_upwards [faint_iff.1 h (C - C'), h'] with i a b
  rw [← sub_add_cancel C C', add_mul, exp_add]; exact size_mul_le.trans (mul_le_mul a b size_nonneg (exp_nonneg _))

theorem Faint.hasse (h : Faint z m f) (e : σ → Fin 3 →₀ ℕ) : Faint z m fun i => hasse (e i) (f i) :=
  faint_iff.2 fun C => (faint_iff.1 h C).mono fun _ => (size_one_hasse_le _ _).trans

theorem Faint.shifted_site (h : Faint z m f) (c : ∀ᶠ i in σ.𝒰, a i ∈ matricesWithRowsInSubgroup (m i)) : Faint z m fun i => shifted (site z (a i)) (f i) := by
  refine faint_iff.2 fun C => ?_
  filter_upwards [faint_iff.1 h C, c] with i h c; rwa [size_shifted_site c]

namespace HasBoundedDistortion
variable (h : HasBoundedDistortion z B) (P : σ.Poly fun i => ℓ ^ m i) {x : ∀ i, Idx m w i → F}
include h P

theorem tame_iff (d : OfDegree m w f) (p : 0 ≤ r) : Tame z m f ↔ ∃ C, ∀ᶠ i in σ.𝒰, size z (m i) (fun _ => r) (f i) ≤ exp (C * σ.N i) := by
  suffices ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → (∃ C, ∀ᶠ i in σ.𝒰, size z (m i) (fun _ => r) (f i) ≤ exp (C * σ.N i)) →
      ∃ C, ∀ᶠ i in σ.𝒰, size z (m i) (fun _ => s) (f i) ≤ exp (C * σ.N i) from
    Coordinates.tame_iff.trans ⟨this 1 r zero_le_one p, this r 1 p zero_le_one⟩
  intro r s p q ⟨C, l⟩
  obtain ⟨δ, e⟩ := exists_gt (3 * w * (B * s) ^ 3)
  use δ + C
  filter_upwards [eventually_size_le F P q e, d, l] with i a b l
  grw [a z h _ b, size_mono (ρ' := fun _ => r) le_rfl fun _ => p, l, add_mul, exp_add]

theorem faint_iff (d : OfDegree m w f) (p : 0 ≤ r) : Faint z m f ↔ ∀ C, ∀ᶠ i in σ.𝒰, size z (m i) (fun _ => r) (f i) ≤ exp (C * σ.N i) := by
  suffices ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → (∀ C, ∀ᶠ i in σ.𝒰, size z (m i) (fun _ => r) (f i) ≤ exp (C * σ.N i)) →
      ∀ C, ∀ᶠ i in σ.𝒰, size z (m i) (fun _ => s) (f i) ≤ exp (C * σ.N i) from
    Coordinates.faint_iff.trans ⟨this 1 r zero_le_one p, this r 1 p zero_le_one⟩
  intro r s p q l C
  obtain ⟨δ, e⟩ := exists_gt (3 * w * (B * s) ^ 3)
  filter_upwards [eventually_size_le F P q e, d, l (C - δ)] with i a b l
  grw [a z h _ b, size_mono (ρ' := fun _ => r) le_rfl fun _ => p, l, ← exp_add, ← add_mul, add_sub_cancel]

theorem tame_shifted (d : OfDegree m w f) (t : Tame z m f) (l : ∀ᶠ i in σ.𝒰, ‖v i‖ ≤ r) : Tame z m fun i => shifted (v i) (f i) := by
  refine (h.tame_iff P (d.shifted v) (abs_nonneg r)).2 (((h.tame_iff P d (abs_nonneg r)).1 t).imp fun C t => ?_)
  filter_upwards [t, l] with i t l
  rwa [size_shifted fun j => (norm_le_pi_norm _ j).trans (l.trans (le_abs_self r))]

theorem faint_shifted (d : OfDegree m w f) (t : Faint z m f) (l : ∀ᶠ i in σ.𝒰, ‖v i‖ ≤ r) : Faint z m fun i => shifted (v i) (f i) := by
  refine (h.faint_iff P (d.shifted v) (abs_nonneg r)).2 fun C => ?_
  filter_upwards [(h.faint_iff P d (abs_nonneg r)).1 t C, l] with i t l
  rwa [size_shifted fun j => (norm_le_pi_norm _ j).trans (l.trans (le_abs_self r))]

theorem moderate_polyInverse (t : Tame z m f) (w) : Moderate fun i => polyInverse z m w i (f i) := by
  refine Moderate.mono t 1 ?_
  filter_upwards [eventually_norm_polyInverse_le F P B w one_pos] with i l r _ b k
  grw [norm_le_pi_norm _ k, l z h, size_mono le_rfl zero_le_one, size_one_le_iff.2 fun a c n => b (⟨a, c⟩, n)]

theorem null_polyInverse (t : Faint z m f) (w) : Null fun i => polyInverse z m w i (f i) := by
  refine Null.mono t 1 ?_
  filter_upwards [eventually_norm_polyInverse_le F P B w one_pos] with i l r _ b k
  grw [norm_le_pi_norm _ k, l z h, size_mono le_rfl zero_le_one, size_one_le_iff.2 fun a c n => b (⟨a, c⟩, n)]

theorem tame_poly : Tame z m (fun i => poly z i (x i)) ↔ Moderate x := by
  obtain ⟨δ, e⟩ := exists_gt (3 * w * (B * 1) ^ 3)
  refine ⟨fun t => by simpa only [h.polyInverse_poly] using h.moderate_polyInverse P t w, fun t => t.mono δ ?_⟩
  filter_upwards [eventually_size_poly_le F P zero_le_one e] with i l r p b a
  exact size_one_le_iff.1 ((l z h (x i)).trans (by grw [(pi_norm_le_iff_of_nonneg p.le).2 b])) _ a.1.2 _

theorem faint_poly : Faint z m (fun i => poly z i (x i)) ↔ Null x := by
  obtain ⟨δ, e⟩ := exists_gt (3 * w * (B * 1) ^ 3)
  refine ⟨fun t => by simpa only [h.polyInverse_poly] using h.null_polyInverse P t w, fun t => t.mono δ ?_⟩
  filter_upwards [eventually_size_poly_le F P zero_le_one e] with i l r p b a
  exact size_one_le_iff.1 ((l z h (x i)).trans (by grw [(pi_norm_le_iff_of_nonneg p.le).2 b])) _ a.1.2 _

theorem isCond_vanishes (w ζ A) : IsCond fun x : ∀ i, Idx m w i → F => Vanishes z m ζ A fun i => poly z i (x i) := by
  refine isCond_null_family (fun i (p : jetsOf (m i) (σ.N i) A) =>
    MvPolynomial.lcoeff F p.1.2 ∘ₗ (shifted (Coordinates.site z (matL p.1.1) + ζ)).toLinearMap ∘ₗ poly z i) fun x t => ?_
  have := Moderate.comp (h.tame_shifted P (ofDegree_poly z x) ((h.tame_poly P).2 t) (v := fun _ => ζ) (.of_forall fun _ => le_rfl))
    fun i (p : jetsOf (m i) (σ.N i) A) => (⟨_, p.2.1⟩, p.1.2)
  simpa [shifted_shifted] using this

end HasBoundedDistortion

theorem vanishes_iff : Vanishes z m ζ A f ↔ ∀ C, ∀ᶠ i in σ.𝒰, ∀ a : D, matL a ∈ matricesWithRowsInSubgroup (m i) → ∀ n : Fin 3 →₀ ℕ, n.degree < A (addr a) * σ.N i →
    ‖(shifted (site z (matL a) + ζ) (f i)).coeff n‖ ≤ exp (C * σ.N i) :=
  forall_congr' fun _ => eventually_congr (.of_forall fun _ => ⟨fun h a c n l => h ⟨(a, n), c, l⟩, fun h p => h _ p.2.1 _ p.2.2⟩)

theorem vanishes_shifted {ζ' : Fin 3 → F} : Vanishes z m ζ A (fun i => shifted ζ' (f i)) ↔ Vanishes z m (ζ + ζ') A f := by
  simp only [Vanishes, shifted_shifted, add_assoc]

theorem Faint.vanishes (h : Faint z m fun i => shifted ζ (f i)) (A) : Vanishes z m ζ A f := by
  simpa only [Vanishes, shifted_shifted] using Null.comp h fun i (p : jetsOf (m i) (σ.N i) A) => (⟨_, p.2.1⟩, p.1.2)

theorem Vanishes.mono (h : Vanishes z m ζ A f) (l : ∀ u, 0 < A' u → A' u ≤ A u) : Vanishes z m ζ A' f :=
  Null.comp h fun i (p : jetsOf (m i) (σ.N i) A') => ⟨p, p.2.1, p.2.2.trans_le <| mul_le_mul_of_nonneg_right
    (l _ (pos_of_mul_pos_left ((Nat.cast_nonneg _).trans_lt p.2.2) (Nat.cast_nonneg _))) (Nat.cast_nonneg _)⟩

theorem Vanishes.congr (h : Vanishes z m ζ A f) (e : ∀ᶠ i in σ.𝒰, f i = g i) : Vanishes z m ζ A g :=
  Null.congr h (e.mono fun i e => by rw [e])

theorem Vanishes.add (h : Vanishes z m ζ A f) (h' : Vanishes z m ζ A g) : Vanishes z m ζ A fun i => f i + g i := by
  simp only [Vanishes, map_add]; exact Null.add h h'

theorem Vanishes.sub (h : Vanishes z m ζ A f) (h' : Vanishes z m ζ A g) : Vanishes z m ζ A fun i => f i - g i := by
  simp only [Vanishes, map_sub]; exact Null.sub h h'

theorem Vanishes.mul (h : Vanishes z m ζ A f) (t : Tame z m fun i => shifted ζ (g i)) : Vanishes z m ζ A fun i => f i * g i := by
  obtain ⟨C', t⟩ := t
  refine vanishes_iff.2 fun C => ?_
  filter_upwards [vanishes_iff.1 h (C - C'), t] with i h t a c n l
  rw [map_mul, MvPolynomial.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (exp_nonneg _) fun p e => ?_
  have t := t (⟨_, c⟩, p.2)
  rw [shifted_shifted] at t
  grw [norm_mul, t, h a c p.1 (lt_of_le_of_lt (by simp [← Finset.HasAntidiagonal.mem_antidiagonal.1 e]) l), ← exp_add, ← add_mul, sub_add_cancel]

theorem Vanishes.hasse (h : Vanishes z m ζ A f) {e : σ → Fin 3 →₀ ℕ} (l : ∀ᶠ i in σ.𝒰, (e i).degree ≤ δ * σ.N i) :
    Vanishes z m ζ (fun u => A u - δ) fun i => hasse (e i) (f i) := by
  refine vanishes_iff.2 fun C => ?_
  filter_upwards [vanishes_iff.1 h C, l] with i h l a c n b
  grw [shifted_hasse, coeff_hasse, norm_mul, IsUltrametricDist.norm_natCast_le_one, one_mul]
  exact h a c _ (by rw [map_add]; push_cast; linarith)

end SteinbergRankThree.Coordinates
