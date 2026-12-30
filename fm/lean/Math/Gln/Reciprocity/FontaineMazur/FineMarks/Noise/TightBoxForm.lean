import Gln.Reciprocity.FontaineMazur.FineMarks.Noise.NoiseBoxCases
import Gln.Reciprocity.FontaineMazur.Boxes.Excess.Tower
import Gln.Reciprocity.FontaineMazur.Boxes.Local.Degeneration

noncomputable section

open Function Set Real Filter CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Boxes
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Fine.FibrePointBoxesNoise

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} {T : Member B W} (H : T.Hull) {n : ℕ}

theorem exists_equiv_sub {A A' : Type} [AddCommGroup A] [AddCommGroup A'] [Finite A] [Finite A'] (f : A →+ A')
    (card : Nat.card A = Nat.card A') : ∃ e : A ≃ A', ∀ x, ∃ y : A' ⧸ f.range, y.out = e x - f x := by
  obtain ⟨σ⟩ : Nonempty (f.ker ≃ A' ⧸ f.range) := Finite.card_eq.1 <|
    Nat.eq_of_mul_eq_mul_right (Nat.card_pos (α := f.range)) <| by
      rw [← f.range.card_eq_card_quotient_mul_card_addSubgroup, ← AddSubgroup.index_ker, f.ker.card_mul_index, card]
  let r (x : A) : f.ker := ⟨x - invFun f (f x), by simp [invFun_eq ⟨x, rfl⟩]⟩
  refine ⟨.ofBijective (fun x => f x + (σ (r x)).out) (Injective.bijective_of_nat_card_le (fun x y e => ?_) card.ge),
    fun x => ⟨σ (r x), by simp⟩⟩
  have zero (x) : (f x : A' ⧸ f.range) = 0 := (QuotientAddGroup.eq_zero_iff _).2 ⟨x, rfl⟩
  have same : r x = r y := by simpa [zero] using congrArg (QuotientAddGroup.mk (s := f.range)) e
  have : f x = f y := by simpa [same] using e
  simpa [r, this] using same

theorem exists_equiv_hull {I : Type*} (S : Scale I) (n : I → ℕ) : ∃ e : ∀ i, H.L.Reg (n i) ≃ T.Reg (n i),
    S.IsAlmostHom (fun i => e i) ∧ S.Close (fun i x => e i (B.atLevel (n i) H.incl x)) fun _ x => x := by
  choose e he using fun i => exists_equiv_sub (B.atLevel (n i) H.incl) (by
    refine Nat.cast_injective (log_injOn_pos (mem_Ioi.2 (mod_cast Nat.card_pos)) (mem_Ioi.2 (mod_cast Nat.card_pos)) ?_)
    rw [T.log_card_reg, H.L.log_card_reg, H.rank_eq])
  have close : S.Close (fun i => e i) fun i => B.atLevel (n i) H.incl := by
    refine ⟨((S.hasSmallRange_of_finite fun _ (y : H.L.Reg H.depth) => y).map fun i y =>
      (QuotientAddGroup.mk (s := (B.atLevel (n i) H.incl).range) (Submodule.Quotient.mk y.out)).out).of_exists
      fun i x => ?_⟩
    obtain ⟨y, hy⟩ := he i x
    induction y using QuotientAddGroup.induction_on with | H y => ?_
    induction y using Base.Level.ind with | mk y => ?_
    obtain ⟨z, hz⟩ := (B.mk_eq_zero (n := H.depth) (f := (Submodule.Quotient.mk y : H.L.Reg H.depth).out - y)).1
      (by simp)
    obtain ⟨f, hf⟩ := H.exists_incl z
    refine ⟨Submodule.Quotient.mk y, hy ▸ congrArg _ (QuotientAddGroup.eq_iff_sub_mem.2 ⟨Submodule.Quotient.mk f, ?_⟩)⟩
    rw [B.atLevel_mk, hf, hz, Submodule.Quotient.mk_sub]
  have hom := ((S.isAlmostHom _).congr close.symm).symm
  exact ⟨fun i => (e i).symm, hom, by simpa using hom.close close.symm⟩

theorem along_hull (g : Γ) (a : B.Digits n) :
    B.along n (H.L.ρ g H.source.vec) a = B.atLevel n H.incl (B.along n (T.χ g ^ T.w • T.ρ g T.vec) a) := by
  induction a using Base.Level.ind
  simp only [B.along_mk, B.atLevel_mk, H.vec_eq, H.ρ_incl, LinearMap.map_smul]

def hullBox (c : Case T) (n : ℕ) : c.S.Point (H.L.Reg n) :=
  c.lower fun _ g => lineNoiseFibrePoint c.S.toPoints c.k n (H.L.ρ g H.source.vec) (H.source.coord ∘ₗ H.L.ρ g⁻¹)

theorem centre_eq_hullBox (c : Case T) (n : ℕ) :
    c.S.centre (fun _ => H.source.mark c.S.toPoints c.k n) c.b c.X 1 = hullBox H c n := by
  simp only [FrobModel.centre, Source.mark, H.weight_eq, inv_one, one_mul, hullBox, lowerAt]

theorem mass_hullBox (c : Case T) (le : c.k ≤ n) : c.S.mass (hullBox H c n) =
    (c.S.integral (window 1 c.X) fun _ v => T.elementNoiseWeight (c.S.frob v)) * -(c.k * B.unit) :=
  c.mass_lower fun _ g => mass_lineInfoSubWhole _ (H.source.coord_vec g) le

theorem isLower_hullBox (n : Case T → ℕ) (le : ∀ c, c.k ≤ n c) : (marked T).IsLower (fun c => hullBox H c (n c))
    fun c _ v => range fun a => B.along (n c) (H.L.ρ (c.S.frob v) H.source.vec) (B.mul 1 c.k (n c) a) :=
  isLower_line H.source.coord_vec n le

variable (T) in
theorem exists_tight_twisted : ∃ Y, (marked T).IsLower Y (fun c _ v => range fun a =>
      B.along (2 * c.k) (T.χ (c.S.frob v) ^ T.w • T.ρ (c.S.frob v) T.vec) (B.mul 1 c.k (2 * c.k) a)) ∧
    (scale T).Small fun c => T.rank * B.unit * c.k - ‖Y c‖ ^ 2 := by
  obtain ⟨H⟩ := T.nonempty_hull
  obtain ⟨e, hom, close⟩ := exists_equiv_hull H (scale T) fun c => 2 * c.k
  have le (c : Case T) : c.k ≤ 2 * c.k := by omega
  have lower := (isLower_hullBox H _ le).image hom
  simp only [← range_comp, along_hull, comp_def] at lower
  refine ⟨_, lower.congr (fun x => Scale.maps_range_range (fun _ a => a) (close.comp _))
    fun x => Scale.maps_range_range (fun _ a => a) (close.symm.comp _), ?_⟩
  obtain ⟨C₀, tower⟩ := H.source.exists_isTower
  obtain ⟨C, h⟩ := IsTower.inner_size_le W H.L.coarse C₀
  refine small_of_le (((small_rpow C (a := 3 / 4) (by norm_num)).add (small_weight T)).const_mul 2) ?_
  filter_upwards [eventually_size_pow_le T 4 C, eventually_size_pow_le T (H.depth + 2) 1] with c h₁ h₂
  have one := c.one_le
  push_cast at h₁ h₂
  have key := h (tower c.S c.k (2 * c.k) (H.level_le c.sees (by push_cast; nlinarith [H.depth.cast_nonneg (α := ℝ)])))
    c.k_pos (le c) c.b_pos (le_trans (by gcongr; push_cast; linarith) h₁) 1
  rw [centre_eq_hullBox, info_shift_self, c.S.whole_inner, mass_hullBox H c (le c)] at key
  have sq := (sq_nonneg _).trans_eq (norm_coneAdd_sq (c.S.info (B.shift (2 * c.k) c.k)) (hullBox H c (2 * c.k)))
  rw [c.S.norm_info_sq (isUniform_addMonoidHom _), logRange_of_surjective (B.shift_surjective (le c)),
    H.L.log_card_reg, H.rank_eq] at sq
  rw [c.S.norm_relabel]
  linarith

def Case.level (c : Case T) : ℕ := c.k + ⌈2 * log c.X⌉₊ * T.w

theorem Case.le_level (c : Case T) : c.k ≤ c.level := Nat.le_add_right ..

def Case.form (c : Case T) : c.S.Point (T.Reg c.k × B.Digits c.k) :=
  c.lower fun _ g => graphNoiseFibrePoint c.S.toPoints c.k (T.ρ g T.vec) (T.coord g) fun a =>
    B.mul ((√c.X ^ T.w / ⌈c.X ^ T.w⌉₊) • B.emb (T.dualTrace g)) c.k c.k (T.χ g⁻¹ ^ T.w • a)

theorem mild_dualTrace (x : (marked T).Choice) :
    (scale T).Mild fun c => B.emb (T.dualTrace (c.S.frob (x.v c))) * B.radix ^ c.k / B.radix ^ c.level := by
  refine Scale.mild_of_le (T.bound * 3 ^ T.w) fun c => (B.norm_mul_div_le _ c.le_level).trans ?_
  have := T.one_le_bound
  have one := c.large.one_le
  have root : √(x.p c) ≤ 3 * c.X := sqrt_le_iff.2 ⟨by positivity, by nlinarith [c.large.le_three_mul (x.mem c)]⟩
  have pow : c.X ≤ 2 ^ ⌈2 * log c.X⌉₊ := by
    rw [← log_le_log_iff c.large.pos (by positivity), log_pow]
    nlinarith [Nat.le_ceil (2 * log c.X), log_nonneg one, log_two_gt_d9]
  rw [div_le_iff₀ (by positivity), Case.level, Nat.add_sub_cancel_left, pow_mul, mul_assoc, ← mul_pow]
  grw [(T.dualTrace_spec (c.large.isFrob (x.mem c) (x.v c))).2, root, ← pow]

theorem exists_arrow_form : ∃ (e : ∀ c : Case T, H.L.Reg c.k ≃ T.Reg c.k) (r : ∀ c : Case T, H.L.Reg c.level → B.Digits c.k),
    (scale T).Arrow (fun c f => (e c (B.shift c.level c.k f), r c f)) (fun c => hullBox H c c.level) Case.form := by
  obtain ⟨e, hom, close⟩ := exists_equiv_hull H (scale T) Case.k
  let ω (c : Case T) : B.Space := (√c.X ^ T.w / ⌈c.X ^ T.w⌉₊) • 1
  have lower := isLower_graph Case.k (fun (c : Case T) _ g a =>
    B.mul ((√c.X ^ T.w / ⌈c.X ^ T.w⌉₊) • B.emb (T.dualTrace g)) c.k c.k (T.χ g⁻¹ ^ T.w • a))
    fun _ g => (Scale.isAlmostHom_mul _ Case.k Case.k).comp (Scale.isAlmostHom_of_add fun _ => smul_add _)
  have first := hom.comp ((scale T).isAlmostHom fun c => B.shift (M := H.L.M) c.level c.k)
  have second := (Scale.isAlmostHom_mul ω Case.level Case.k).comp
    ((scale T).isAlmostHom fun c => B.atLevel c.level H.source.form)
  have arrow := (isLower_hullBox H _ Case.le_level).arrow lower (first.prod second)
  refine ⟨e, fun c f => B.mul (ω c) c.level c.k (B.atLevel c.level H.source.form f), arrow fun x =>
    Scale.maps_range_range (fun c a => T.χ (c.S.frob (x.v c)) ^ T.w • a) (Scale.Close.prod ?_ ?_)⟩
  · simp only [B.shift_along, shift_mul_one (Case.le_level _), mul_one_self]
    simp only [along_hull, B.smul_along, B.along_smul]
    exact close.comp _
  · refine (Scale.close_mul_mul (c' := ω) (n := Case.k) (fun (c : Case T) (a : B.Digits c.k) => a)
      (fun _ => smul_one_mul ..) (.inr fun _ => ⟨_, rfl⟩) (.inl (mild_dualTrace x))).of_sub fun c a => ?_
    have frob := c.large.isFrob (x.mem c) (x.v c)
    rw [smul_smul, T.χ_inv_pow_mul, one_smul, B.atLevel_along, B.mul_emb, B.ofInt_mul, (T.dualTrace_spec frob).1,
      H.vec_eq, H.ρ_incl, map_smul, H.form_incl, T.form_apply, mul_one, T.χ_frob frob, mul_one_eq]
    rfl

theorem pair_fst_le {M : Model} {A A' V R : Type} [AddCommGroup A] [Finite A] [AddCommGroup A'] [AddCommGroup V]
    [Finite V] [AddCommGroup R] [Finite R] {q} (v : M.Place q) (δ : ℝ) (f : A →+ A') (onto : Surjective f) (e : A' ≃ V)
    (r : A → R) (x : M.Point A) (y : M.Point (V × R)) : (M.atDepth v δ).pair (M.info Prod.fst) y ≤
      (M.atDepth v δ).pair (M.info f) x + √(log (Nat.card V)) * M.shearDist (fun a => (e (f a), r a)) x y := by
  have same (x y) : f x = f y ↔ e (f x) = e (f y) := e.apply_eq_iff_eq.symm
  rw [M.info_congr same]
  exact pair_info_le_of_shear M.toPoints _ (fun _ _ => M.le_coneAdd_pair v δ (M.height_info _) (M.height_info _))
    (.fst _ _) (fun a => (e (f a), r a)) ((isUniform_addMonoidHom f).congr same) (e.surjective.comp onto) x y

theorem exists_pole_form_le : ∃ E, (scale T).Small E ∧ ∀ (c : Case T) {q} (v : c.S.Place q) δ,
    pole (c.S.atDepth v δ) c.form ≤ (c.S.atDepth v δ).pair (c.S.info (B.shift (M := H.L.M) c.level c.k))
      (hullBox H c c.level) - c.S.mass (hullBox H c c.level) + E c := by
  obtain ⟨e, r, arrow⟩ := exists_arrow_form H
  refine ⟨_, arrow.short.mul_sqrt (bounded_mul (T.rank * B.unit)), fun c q v δ => ?_⟩
  have key := pair_fst_le v δ (B.shift (M := H.L.M) c.level c.k) (B.shift_surjective c.le_level) (e c) (r c)
    (hullBox H c c.level) c.form
  rw [T.log_card_reg] at key
  have mass : c.S.mass c.form = c.S.mass (hullBox H c c.level) := by
    rw [mass_hullBox H c c.le_level, Case.form, c.mass_lower (μ := -(c.k * B.unit))]
    exact fun _ g => (isMark_norm_mass_graphInfoSubWhole _ (T.coord_vec g) _).2.2
  rw [pole, Points.Pairing.noise_pair_fibrePoint_eq, mass]
  linarith

variable (T) in
theorem exists_expect_pole_form_le : ∃ E, (scale T).Small E ∧ ∀ q : ℕ, q.Prime → q ∉ W.bad → ∀ θ : ℝ, 0 < θ →
    ∀ᶠ c in comap Case.X atTop, c.b = 1 → 𝔼 v : c.S.Place q, pole (c.S.atDepth v (θ * c.X)) c.form ≤ E c := by
  obtain ⟨H⟩ := T.nonempty_hull
  obtain ⟨E, small, le⟩ := exists_pole_form_le H
  obtain ⟨C₀, tower⟩ := H.source.exists_isTower
  obtain ⟨C, h⟩ := IsTower.excess_size_le W H.L.coarse C₀
  refine ⟨_, (small_rpow C (a := 3 / 4) (by norm_num)).add small, fun q prime good θ pos => ?_⟩
  have large (a : ℝ) (m : ℕ) (nonneg : 0 ≤ a) :
      ∀ᶠ c : Case T in comap Case.X atTop, a * ((c.level : ℝ) + 2) ^ m ≤ c.X := by
    filter_upwards [eventually_case (eventually_mul_log_pow_le a (3 * T.w + 3) m),
      eventually_case (tendsto_log_atTop.eventually_ge_atTop 1)] with c h one
    refine le_trans ?_ h
    gcongr
    have cube := le_self_pow₀ one three_ne_zero
    have : (⌈2 * log c.X⌉₊ : ℝ) ≤ 3 * log c.X ^ 3 := by linarith [Nat.ceil_lt_add_one (a := 2 * log c.X) (by linarith)]
    simp only [Case.level, Nat.cast_add, Nat.cast_mul]
    nlinarith [c.k_le, T.w.cast_nonneg (α := ℝ)]
  filter_upwards [large q C (by positivity), large (q ^ 2 / θ) C (by positivity),
    large (H.depth + 1) 1 (by positivity)] with c h₁ h₂ h₃ one
  have key := h (tower c.S c.k c.level (H.level_le c.sees (by
    push_cast; nlinarith [H.depth.cast_nonneg (α := ℝ), c.level.cast_nonneg (α := ℝ)])))
    c.k_pos c.le_level prime good (δ := θ * c.X) c.b_pos h₁
    (by rwa [one, one_mul, ← div_le_iff₀' pos, mul_div_right_comm]) fun _ => 1
  rw [centre_eq_hullBox, info_shift_self, c.S.whole_inner] at key
  refine (Finset.expect_le_expect fun v _ => le c v _).trans ?_
  rwa [Finset.expect_add_distrib, Fintype.expect_const, add_le_add_iff_right]

end FontaineMazurTheory.Fine.FibrePointBoxesNoise
