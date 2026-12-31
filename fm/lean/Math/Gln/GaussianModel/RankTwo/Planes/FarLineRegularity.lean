import Gln.GaussianModel.RankTwo.Planes.LegScaling
import Gln.GaussianModel.RankTwo.Planes.Directions

noncomputable section
namespace RankTwoForms.Planes
open GaussianFoundations Maass Lattices Real Filter Topology
open scoped MatrixGroups
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {s w : Leg} {h ε : ℝ}

theorem eventually_fraction {U : Set Adele} {x} (m : U ∈ 𝓝 x) : ∀ᶠ p : RayPrime in cofinite, p.Principal → ∃ a : FldInt, IsCoprime a p.gen ∧ a * p.inv ∈ U := by
  obtain ⟨y, n, m⟩ := (MeasureTheory.Measure.dense_of_ae ((Set.countable_range toAdele).ae_notMem MeasureTheory.volume)).exists_mem_open isOpen_interior
    ⟨x, mem_interior_iff_mem_nhds.2 m⟩
  obtain ⟨ε, e, sub⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 m)
  obtain ⟨C, -, H⟩ := RayPrime.angle_spaced
  have t := (tendsto_const_nhds (x := C)).div_atTop ((tendsto_pow_atTop two_ne_zero).comp (tendsto_fldRoot.comp tendsto_prime))
  filter_upwards [t.eventually_lt_const e, t.eventually_lt_const (norm_pos_iff.2 (Angle.coe_eq_zero_iff.not.2 n))] with p a b _
  obtain ⟨j, l⟩ := (H p).2 y
  obtain ⟨z, eq, norm⟩ := Angle.exists_norm_eq (y - p.angle j)
  obtain ⟨c, e⟩ := (Angle.coe_eq_coe_iff (y := y - j.val * p.inv)).1 eq
  refine ⟨j.val + p.gen * c, .add_mul_left_left ?_ _, sub (mem_ball_iff_norm'.2 ((le_of_eq ?_).trans_lt (l.trans_lt a)))⟩
  · have u : j ≠ 0 := fun z => (l.trans_lt b).ne (by simp [z])
    obtain ⟨d, e⟩ := (p.residue_eq_zero (a := j⁻¹.val * j.val - 1)).1 (by simp only [map_sub, map_mul, map_natCast]; simp [u])
    exact ⟨j⁻¹.val, -d, by linear_combination e⟩
  · rw [← norm, map_add, map_mul, map_natCast]; congr 1; linear_combination -e - c * p.gen_mul_inv

theorem exists_hermite {X Y x y : FldInt} {t : Leg} (c : IsCoprime (auxMu * x) y) (d : (X * y - x * (auxMu * Y) : FldInt) = t.val) : ∃ (γ : IntMat) (k : FldInt),
    γ ∈ IntMat.even ∧ γ 1 1 = y ∧ (ofInt γ * dil t * slide (k : Adele)).1 = t⁻¹.root • !![(X : Adele), x; (auxMu * Y : FldInt), y] := by
  obtain ⟨u, v, e⟩ := c
  obtain ⟨γ, g⟩ : ∃ γ : SL(2, FldInt), γ.1 = !![v, x; -(u * auxMu), y] := ⟨⟨_, by simp; linear_combination e⟩, rfl⟩
  refine ⟨.of γ (by simp [g]), v * Y + u * X, by simp, by simp [g], ?_⟩
  replace e := congrArg toAdele e
  have i := t.root_mul_inv
  rw [← t.root_sq] at d
  simp only [← Matrix.ext_iff, Fin.forall_fin_two, mul_entry, coe_dil, ofInt_of, ofSL_apply, g]
  simp at d e ⊢; grind

theorem exists_isUnit_add {R : Type} [CommRing R] [Finite R] {a b c d : R} (det : a * d - b * c = 1) : ∃ k, IsUnit (c + d * k) := by
  obtain ⟨i, j, l, e⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem fun n : ℕ => Set.mem_univ (c ^ n)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt l
  refine ⟨1 - c ^ (j + 1), by_contra fun n => ?_⟩
  obtain ⟨I, _, m⟩ := exists_max_ideal_of_mem_nonunits n
  replace det := congrArg (Ideal.Quotient.mk I) det
  replace e := congrArg (Ideal.Quotient.mk I) e
  simp only [← Ideal.Quotient.eq_zero_iff_mem, map_add, map_mul, map_sub, map_pow, map_one] at m det e
  by_cases z : Ideal.Quotient.mk I c = 0
  · simp [z] at m; simp [z, m] at det
  · rw [add_assoc, pow_add, left_eq_mul₀ (pow_ne_zero _ z)] at e; simp [e, z] at m

theorem big_cell {R : Type} [CommRing R] {B : SL(2, R)} {i} (inv : B 1 0 * i = 1) : upper ((B 0 0 - 1) * i) * lower (B 1 0) * upper ((B 1 1 - 1) * i) = B := by
  have := det_eq B; apply ext_entries <;> simp only [mul_entry] <;> simp <;> grind

theorem coe_big_cell {R : Type} [CommRing R] {p i : R} (inv : p * i = 1) (x y z) : (upper (x * i) * lower (y * i) * upper (z * i)).1 =
    i ^ 3 • !![p ^ 3 + p * x * y, x * y * z + p * (p * (x + z)); p ^ 2 * y, p * (y * z + p * p)] := by
  simp only [← Matrix.ext_iff, Fin.forall_fin_two, mul_entry]; simp; grind

theorem isUnit_arch {x : Arch} : IsUnit x ↔ ∀ v, x v ≠ 0 :=
  ⟨fun u v => (u.map (ArchOf.eval v)).ne_zero, fun n => .of_mul_eq_one x⁻¹ (ArchOf.ext fun v => mul_inv_cancel₀ (n v))⟩

theorem exists_big_cell {O : Set G} (o : IsOpen O) (n : O.Nonempty) : ∃ (k : FldInt) (x y z : Adele), upper x * slide y * upper z * slide (k : Adele) ∈ O := by
  obtain ⟨A, m⟩ := n
  obtain ⟨k, u⟩ : ∃ k, IsUnit ((A 1 0).2 + (A 1 1).2 * toModN k) := toModN_surjective.exists.1 (exists_isUnit_add (congrArg Prod.snd (det_eq A)))
  have low : Continuous fun x : Adele => (lower x : G) := .subtype_mk (by fun_prop) _
  have near : Tendsto (fun t : ℝ => A * lower (Adele.inf (algebraMap _ _ t))) (𝓝 0) (𝓝 A) :=
    ((low.comp (Adele.continuous_inf.comp (continuous_algebraMap ℝ _))).const_mul A).tendsto' _ _ (by simp [show Adele.inf 0 = 0 from rfl])
  have ne v : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ), (A 1 0).1 v + (A 1 1).1 v * (t + toArch (auxMu * k : FldInt) v) ≠ 0 := by
    have this {a b c d k : ℂ} (e : a * d - b * c = 1) : {t | c + d * (t + k) ≠ 0}ᶜ.Subsingleton := fun a x b y => by grind
    exact nhdsNE_le_cofinite _ ((this (congrArg (·.1 v) (det_eq A))).preimage Complex.ofReal_injective).finite
  obtain ⟨t, m, ne⟩ := (((near.eventually_mem (o.mem_nhds m)).filter_mono nhdsWithin_le_nhds).and (eventually_all.2 ne)).exists
  obtain ⟨B, e⟩ : ∃ B, B = A * lower ((Adele.inf (algebraMap _ _ t)) + (auxMu * k : FldInt)) := ⟨_, rfl⟩
  obtain ⟨i, inv⟩ : ∃ i, B 1 0 * i = 1 := IsUnit.exists_right_inv (by rw [e, mul_entry]; simpa [Prod.isUnit_iff, isUnit_arch, u] using ne)
  refine ⟨-k, (B 0 0 - 1) * i, Leg.mu⁻¹.val * B 1 0, (B 1 1 - 1) * i, ?_⟩
  rwa [← lower_eq_slide, big_cell inv, e, mul_assoc, slide, ← lower_add, map_neg, mul_neg, map_mul, add_neg_cancel_right]

theorem eventually_shape {O : Set G} (o : IsOpen O) (n : O.Nonempty) :
    ∀ᶠ p : RayPrime in cofinite, p.Principal → ∃ (γ : IntMat) (k : FldInt), γ 1 1 ≠ 0 ∧ ofInt γ * dil (p.leg ^ 6) * slide (k : Adele) ∈ O := by
  have up : Continuous fun x : Adele => (upper x : G) := .subtype_mk (by fun_prop) _
  obtain ⟨j, x, y, z, m⟩ := exists_big_cell o n
  have := (((((up.fst'.mul continuous_slide.fst'.snd').mul up.snd'.snd').mul_const (slide (j : Adele))).tendsto (x, y, z)).eventually_mem (o.mem_nhds m))
  obtain ⟨U, u, T, t, H⟩ := mem_nhds_prod_iff.1 this
  obtain ⟨V, v, Z, w, sub⟩ := mem_nhds_prod_iff.1 t
  filter_upwards [eventually_fraction u, eventually_fraction v, eventually_fraction w] with p a b c o
  obtain ⟨x, cx, mx⟩ := a o
  obtain ⟨y, cy, my⟩ := b o
  obtain ⟨z, cz, mz⟩ := c o
  have cm : IsCoprime auxMu p.gen := by
    obtain ⟨a, b, m, e⟩ := p.ideal.isMaximal.exists_inv p.mu_notMem
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 (p.span_gen ▸ m)
    exact ⟨a, b, e⟩
  replace cy := cm.mul_left cy
  have u : IsCoprime (x * (auxMu * y) * z + p.gen * (p.gen * (x + z))) (p.gen ^ 6) := (((cx.mul_left cy).mul_left cz).add_mul_left_left _).pow_right
  have pow (s : Leg) (n : ℕ) : (s ^ n).val = s.val ^ n := by induction n <;> simp [pow_succ, Leg.val_mul, *]
  obtain ⟨γ, k, -, e, eq⟩ := exists_hermite (X := p.gen ^ 3 + p.gen * x * (auxMu * y)) (Y := p.gen ^ 2 * y) (x := x * (auxMu * y) * z + p.gen * (p.gen * (x + z)))
    (y := p.gen * (auxMu * y * z + p.gen * p.gen)) (t := p.leg ^ 6) (.mul_left (cm.mul_right (mul_assoc auxMu y z ▸ (cm.mul_right cm).mul_add_left_right _))
    (let ⟨u, v, e⟩ := u; ⟨u - v * (p.gen ^ 2 * (auxMu * y)), v * (p.gen ^ 3 + p.gen * x * (auxMu * y)), by linear_combination e⟩))
    (by rw [pow, p.val_leg, ← map_pow]; congr 1; ring)
  refine ⟨γ, k + j, e ▸ mul_ne_zero p.gen_ne_zero fun e => p.prime_gen.not_isUnit (isCoprime_zero_left.1 (e ▸ (cy.mul_left cz).add_mul_left_left p.gen)), ?_⟩
  rw [show (p.leg ^ 6)⁻¹ = p.leg⁻¹ ^ 3 * p.leg⁻¹ ^ 3 by group, Leg.root_mul, Leg.root_mul_self, pow, mul_left_comm auxMu] at eq
  rw [map_add, slide_add, ← mul_assoc, show ofInt γ * dil (p.leg ^ 6) * slide (k : Adele) = upper (x * p.inv) * lower (auxMu * y * p.inv) * upper (z * p.inv) from ?_]
  · rw [mul_assoc _ _ p.inv]; exact @H (_, _, _) ⟨mx, sub ⟨my, mz⟩⟩
  refine Subtype.ext (eq.trans (.trans ?_ (coe_big_cell p.gen_mul_inv ..).symm))
  simp only [toAdele.map_add, toAdele.map_mul, toAdele.map_pow, p.inv_eq]

theorem exists_direction (W : AllFields τ L) (B B₀ : G) (k : 0 < h) : ∀ᶠ p : RayPrime in cofinite, p.Principal → ∃ γ : IntMat, γ 1 1 ≠ 0 ∧ ∀ s w : Leg, (w : ℝ) ≤ s →
    Congruent W (power W p (h * s)) (2 * h) ⟨B₀, s, w, 0⟩ ⟨B * ofInt γ, p.leg ^ 6 * s, w, 0⟩ := by
  filter_upwards [eventually_shape (O := {A | move (B * A * B₀⁻¹) < h}) (isOpen_lt (continuous_move.comp ((continuous_const_mul B).mul_const _)) continuous_const) ⟨B⁻¹ * B₀, by simpa⟩] with p H o
  obtain ⟨γ, j, n, m⟩ := H o
  refine ⟨γ, n, fun s w l => two_mul h ▸ .trans (.near ?_) (.first' W _ p k.le 6)⟩
  have := (Near.of_move (P := ⟨B₀, s, w, 0⟩) _).mono (le_of_lt m)
  rw [Problem.translate_mk, inv_mul_cancel_right, ← mul_assoc, ← mul_assoc] at this
  simpa using this.trans (.lower l j)

theorem eventually_near_sixth {Q : RayPrime → Prop} (H : ∀ᶠ p in cofinite, p.Principal → Q p) (k : 0 < h) (s : Leg) :
    ∀ᶠ r : Leg in atTop.comap Leg.toReal, OfClass r s.cls → ∃ p u t, Q p ∧ ‖t‖ ≤ h ∧ r = .unit u ^ 2 * (t * (p.leg ^ 6 * s)) := by
  obtain ⟨T, -, H⟩ := (atTop_basis.comap _).eventually_iff.1 (eventually_principal H (h := h / 6) (by positivity))
  filter_upwards [(tendsto_exp_atTop.comp ((tendsto_atTop_add_const_right _ (-s.log.1) tendsto_log_leg).const_mul_atTop (r := 6⁻¹) (by simp))).eventually_ge_atTop T]
    with r big ⟨v, e⟩
  obtain ⟨r, rfl⟩ : ∃ x, r = x * s * .unit v ^ 2 := ⟨r / .unit v ^ 2 / s, by simp⟩
  obtain ⟨z, E⟩ : ∃ z, z = Leg.exp (6⁻¹ * r.log.1, (6⁻¹ : ℝ) • r.log.2.1, 0) := ⟨_, rfl⟩
  obtain ⟨p, q, u, l⟩ := @H z (by simpa [E, Leg.unit] using big) (E ▸ rfl)
  refine ⟨p, v + u + u + u, (z / (.unit u * p.leg)) ^ 6, q, norm_pow_le_mul_norm.trans (by push_cast; linarith), ?_⟩
  rw [show r = z ^ 6 by simp [Leg.cls] at e; ext <;> simp [E, e]]
  clear e; ext : 1; simp only [Leg.unit_add, Leg.log_mul, Leg.log_pow, Leg.log_div]; abel

theorem frequently_shift (W : AllFields τ L) {ι : Type*} [Finite ι] (e : ι → Cls) (c : Cls) : ∃ᶠ p : RayPrime in cofinite, ∃ t : Leg,
    t.cls = c ∧ posn t.log = p.frob ∧ (t : ℝ) = p ∧ ∀ (i) (r : ℕ), ∃ A : G, ∀ (B) (s w : Leg), ∀ h ≥ (0 : ℝ), (w : ℝ) ≤ (t * s : Leg) → ⌊((t * s : Leg) : ℝ) / w⌋₊ ≤ r →
      Congruent W (power W p (h * min (s : ℝ) w)) (h + h) (.on (e i) B s w 0) ⟨B * A, t * s, w, 0⟩ := by
  refine ((frequently_cls c).and_eventually (eventually_all.2 fun i => eventually_ordinary W (e i - c))).mono fun p ⟨⟨t, a, b⟩, H⟩ =>
    ⟨t, a, b, (congrArg (exp ·.1) b).trans p.coe_leg, fun i r => ?_⟩
  obtain ⟨A, H⟩ := H i r
  refine ⟨dil t⁻¹ * A, fun B s w h k l le => mul_assoc B _ A ▸ .trans ?_ ((H _ _ _ h k l le).congruent.of_le (by gcongr; exact min_le_right ..))⟩
  have := (Congruent.stretch (W := W) (V := power W p (h * min (s : ℝ) w)) (P := .on (e i) B s w 0) rfl p 1 0 k (fun _ => by gcongr; exact min_le_left ..) nofun).congr .refl
    (.stretch (a := t) (b := 1) (by rwa [pow_one]) (by rw [pow_zero]))
  simpa [Problem.stretch, ← a, Leg.cls, sub_eq_add_neg] using this

theorem Rules.eventually_ex_le (Y : Rules W) (B) {γ : IntMat} (n : γ 1 1 ≠ 0) (l : (w : ℝ) ≤ s) (e : 0 < ε) :
    ∀ᶠ ζ : ℕ in atTop, Y.ex ⟨B * upper (ζ : Adele), s, w, 0⟩ ≤ Y.ex ⟨B * ofInt γ, s, w, 0⟩ + ε := by
  have := Y.C_pos
  obtain ⟨h, k, rfl⟩ : ∃ h > 0, ε = (Y.C + 1) * h := ⟨ε / (Y.C + 1), by positivity, by field⟩
  obtain ⟨C, H⟩ := exists_generic W (fun _ : Unit => γ) (fun _ => n) Subsingleton.pairwise l k
  filter_upwards [H, ((tendsto_atTop_add_const_right _ (-C) (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop
    (mul_pos k w.pos)).eventually_ge_atTop (Y.C * (8 * s * log (size (B * ofInt γ))) / h)] with ζ ⟨V, _, H⟩ big
  obtain ⟨m, d, c⟩ := H ()
  have := le_of_mul_le_mul_left ((Y.mul_defect_le m (Problem.size_line l)).trans ((div_le_iff₀ k).1 (big.trans d))) m.pos
  linarith [(le_add_of_nonneg_right (Y.defect_nonneg ..)).trans (Y.local_le m (c B).congruent)]

theorem Rules.exists_regular (Y : Rules W) (c : Cls) (e : 0 < ε) : ∃ (B : G) (s w : Leg), (s / w).cls = c ∧ (w : ℝ) ≤ s ∧ Y.ex ⟨B, s, w, 0⟩ ≤ ε := by
  have := Y.C_pos
  obtain ⟨h, k, rfl⟩ : ∃ h > 0, ε = (2 * Y.C + 2) * h := ⟨ε / (2 * Y.C + 2), by positivity, by field⟩
  obtain ⟨B, s, w, z⟩ := Y.exists_ex_le h k
  obtain ⟨p, ⟨t, a, -, n, H⟩, d, big⟩ := ((frequently_shift W (fun _ : Unit => 0) (c - (s / w).cls)).and_eventually
    ((Y.eventually_defect (P := ⟨B, s, w, 0⟩) (mul_pos k (lt_min s.pos w.pos)) k).and ((tendsto_prime.atTop_mul_const s.pos).eventually_ge_atTop w))).exists
  rw [← n, ← Leg.coe_mul] at big
  obtain ⟨A, H⟩ := H () ⌊((t * s : Leg) : ℝ) / w⌋₊
  refine ⟨B * A, t * s, w, mul_div_assoc t s w ▸ add_eq_of_eq_sub a, big, ?_⟩
  specialize d 1
  rw [Leg.coe_one, one_mul, Problem.scale_one] at d
  linarith [(le_add_of_nonneg_right (Y.defect_nonneg ..)).trans (Y.local_le (P := ⟨B, s, w, 0⟩) (modulus_power (by positivity)) (H B s w h k.le big le_rfl))]

theorem Coordinate.far (Y : Coordinate W) (B) (e : 0 < ε) :
    ∀ᶠ r : Leg in atTop.comap Leg.toReal, ∀ᶠ ζ : ℕ in atTop, ∀ w, Y.ex ⟨B * upper (ζ : Adele), r * w, w, 0⟩ ≤ ε := by
  have := Y.C_pos
  obtain ⟨h, k, rfl⟩ : ∃ h > 0, ε = (3 * Y.C + 3) * h := ⟨ε / (3 * Y.C + 3), by positivity, by field⟩
  refine eventually_of_classes fun c => ?_
  obtain ⟨B₀, s, w, rfl, l, z⟩ := Y.exists_regular c k
  filter_upwards [eventually_near_sixth (((exists_direction W B B₀ k).and (Y.eventually_defect (P := ⟨B₀, s, w, 0⟩) (mul_pos k s.pos) k)).mono
    fun p H o => And.intro (H.1 o) H.2) k (s / w), tendsto_comap.eventually_ge_atTop 1] with r H big o
  obtain ⟨p, j, t, ⟨⟨γ, n, c⟩, d⟩, near, eq⟩ := H o
  filter_upwards [Y.eventually_ex_le B n (s := r * w) (w := w) (by rw [Leg.coe_mul]; exact le_mul_of_one_le_left w.pos.le big) k] with ζ le u
  have a := Y.ex_near ((Near.of_scale (P := ⟨B * ofInt γ, p.leg ^ 6 * s, w, 0⟩) (b := 1) near (by simpa using k.le)).trans (Near.unit_sq j).symm)
  have b := Y.ex_scale (B * upper (ζ : Adele)) (r * w) w (u / w)
  replace d := d 1
  rw [mul_left_comm, div_mul_cancel] at b
  rw [Leg.coe_one, one_mul, Problem.scale_one] at d
  rw [show Leg.unit j ^ 2 * (t * (p.leg ^ 6 * s)) = r * w by simp [eq, mul_assoc], one_mul] at a
  change |_ - Y.ex ⟨B * ofInt γ, r * w, w, 0⟩| ≤ _ at a
  linarith [(abs_le.1 a).1, (le_add_of_nonneg_right (Y.defect_nonneg ..)).trans (Y.local_le (modulus_power (mul_pos k s.pos)) (c s w l))]

end RankTwoForms.Planes
