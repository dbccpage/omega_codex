import Gln.GaussianModel.Ramanujan.Tube.Components.Defs
import Gln.GaussianModel.Ramanujan.Tube.Components.DisplayLeg
import Gln.GaussianModel.Ramanujan.Tube.FormalScheme.LatticePair
import Gln.GaussianModel.Ramanujan.Tube.Display.Basic
import Gln.GaussianModel.Ramanujan.Lattice.Pairs

noncomputable section
namespace RamanujanBound.Tube.Setup.Part
open Matrix RamanujanBound.Witt Leg Gauge
variable {𝔖 : Setup} {S T : Type} [CommRing S] [Algebra 𝔖.k S] [CommRing T] [Algebra 𝔖.k T] {I I' : Finset 𝔖.N} (P : 𝔖.Part I)

def weights (K : Finset 𝔖.N) : GL 𝔖.N 𝔖.L := Lat.torus fun i => if i ∈ K then 1 else .mk0 _ 𝔖.ϖL_ne_zero

theorem coe_weights (K : Finset 𝔖.N) : (weights K).1 = diagonal fun i => if i ∈ K then 1 else 𝔖.ϖL := by
  simp [weights, Lat.torus_val, apply_ite Units.val]

theorem val_wt (K : Finset 𝔖.N) (s : S →ₐ[𝔖.k] 𝔖.k) : (wt _ Kᶜ).map (𝔖.val s) = (weights K).1 := by simp [coe_weights, wt, apply_ite (𝔖.val s)]

theorem weights_smul (g : GL 𝔖.N 𝔖.L) (a : GL 𝔖.N (𝔖.F.W 𝔖.k)) (K : Finset 𝔖.N) :
    (g * .map (algebraMap _ _) a * weights K) • 𝔖.std = .ofSub _ g (cols (down a) K) := by
  have : weights K • 𝔖.std = .ofSub _ 1 (cols (1 : GL 𝔖.N 𝔖.k) K) := by
    refine Lat.ext (Submodule.ext fun x => ?_)
    rw [Lat.mem_smul, Lat.mem_std', Lat.mem_ofSub_one]
    simp only [eq_inv_smul_iff, funext_iff, weights, Lat.torus_smul, mem_cols, inv_one, Units.val_one, one_mulVec, Function.comp_apply, ← forall_and]
    rw [← Classical.skolem (p := fun i y => _ * algebraMap (𝔖.F.W 𝔖.k) 𝔖.L y = x i),
      ← Classical.skolem (p := fun i y => (i ∉ K → algebraMap (𝔖.F.W 𝔖.k) 𝔖.k y = 0) ∧ algebraMap _ 𝔖.L y = x i)]
    refine forall_congr' fun i => ?_
    by_cases h : i ∈ K <;> simp [h, ← Witt.dvd_iff, Dvd.dvd, ϖL_eq]
  rw [mul_smul, this, ← Lat.ofSub_eq_smul, Lat.ofSub_mul, cols, cols, Submodule.map_span, Set.image_image]
  congr 3; ext i j; simp [mulVec, dotProduct, one_apply]

section
variable (w : 𝔖.Frames I S)

abbrev fitZero : GL 𝔖.N (𝔖.W₀ S) := triangularLift (𝔖.step₁ S) w.B w.A
abbrev triangularLiftFirstLeg : GL 𝔖.N (𝔖.W₁ S) := triangularLift (𝔖.step₀ S) w.A w.B

theorem keeps₀ : Keeps (insert 0 I) (change (𝔖.step₀ S) w.A w.B).1 := by convert w.upper; ext; simp [change, mul_apply]
theorem keeps₁ : Keeps I (change (𝔖.step₁ S) w.B w.A).1 := w.lower

include P in
theorem wt_mul_compl (ι : 𝔖.F.𝔽 →+* S) : wt ι Iᶜ * wt ι 𝔖.firstᶜ = ϖ ι • wt ι (insert 0 I)ᶜ := by
  simp only [wt, diagonal_mul_diagonal, ← diagonal_smul]; congr 1; ext1 i; by_cases h : i = 0 <;> simp [h, P.zero]

include P in
theorem wt_mul_first (ι : 𝔖.F.𝔽 →+* S) : wt ι (insert 0 I)ᶜ * wt ι 𝔖.first = wt ι Iᶜ := by
  simp only [wt, diagonal_mul_diagonal]; congr 1; ext1 i; by_cases h : i = 0 <;> simp [h, P.zero]

def display : 𝔖.Display S where
  U := unit (keeps₀ w) (down_triangularLift (𝔖.step₁ S) w.B w.A)
  V := unit (keeps₁ w) (down_triangularLift (𝔖.step₀ S) w.A w.B)
  g s := P.g.1.map (𝔖.F.ofK 𝔖.k) * ((fitZero w).1 * wt (𝔖.ι₀ S) Iᶜ).map (𝔖.val s)
  eq s := by
    have u := congr(($(fit_mul_wt_mul_leg (keeps₀ w) (down_triangularLift (𝔖.step₁ S) w.B w.A))).map (𝔖.step₁ S).φ)
    simp only [Matrix.map_mul, map_wt, Matrix.map_map, Function.comp_def, φ_φ] at u
    rw [mul_assoc, ← Matrix.map_mul, slope, coe_unit, coe_unit]
    simp only [← mul_assoc]
    rw [fit_mul_wt_mul_leg (keeps₁ w) (down_triangularLift ..), mul_assoc _ (wt _ Iᶜ), P.wt_mul_compl, mul_smul_comm, smul_mul_assoc, u, smul_mul_assoc, mul_assoc,
      P.wt_mul_first, Matrix.map_smul' _ _ _ (map_mul _), val_ϖ, mul_smul_comm, Matrix.map_mul]
    congr 2
    · ext; exact 𝔖.F.σK_ofK _
    · conv_rhs => rw [← map_wt σ, ← Matrix.map_mul]
      exact Matrix.ext fun _ _ => (val_σ ..).symm
  det_g s := by
    rw [Matrix.map_mul, val_wt, ← mul_assoc]
    refine (level_eq_zero (g := 𝔖.F.extendGL 𝔖.k P.g * .map (algebraMap _ _) (.map (𝔖.point s).toRingHom (fitZero w)) * weights I)).1 ?_
    rw [weights_smul, Lat.level_ofSub, ← Lat.extend_smul_std, Lat.level_map, finrank_cols]; have := P.level; omega
  regular := by
    obtain ⟨n, G, e⟩ := exists_integral P.g.1
    exact ⟨n, G.map (algebraMap _ _) * ((fitZero w).1 * wt (𝔖.ι₀ S) Iᶜ), fun s => by
      rw [Matrix.map_mul, ← smul_mul_assoc, ← e]; simp [Function.comp_def]⟩

theorem display_U : (P.display w).U.1 = leg (𝔖.step₀ S) (insert 0 I) w.A w.B (fitZero w) := rfl
theorem display_V : (P.display w).V.1 = leg (𝔖.step₁ S) I w.B w.A (triangularLiftFirstLeg w) := rfl
theorem display_g (s) : (P.display w).g s = P.g.1.map (𝔖.F.ofK 𝔖.k) * ((fitZero w).1 * wt (𝔖.ι₀ S) Iᶜ).map (𝔖.val s) := rfl

theorem display_map (a : S →ₐ[𝔖.k] T) : P.display (w.map a.toRingHom) = (P.display w).map a := by
  have u := map_triangularLift (𝔖.step₁ S) w.B w.A (𝔖.step₁ T) (𝔖.map_ι₁ a) (𝔖.map_ι₀ a)
  have v := map_triangularLift (𝔖.step₀ S) w.A w.B (𝔖.step₀ T) (𝔖.map_ι₀ a) (𝔖.map_ι₁ a)
  refine Display.ext (Units.ext ?_) (Units.ext ?_) (funext fun s => ?_)
  · rw [display_U, fitZero, Frame.map_A, Frame.map_B, ← u, ← map_leg (𝔖.step₀ S) _ _ _ _ _ _ (𝔖.map_ι₁ a)]; rfl
  · rw [display_V, triangularLiftFirstLeg, Frame.map_A, Frame.map_B, ← v, ← map_leg (𝔖.step₁ S) _ _ _ _ _ _ (𝔖.map_ι₀ a)]; rfl
  · rw [Display.map_g, display_g, display_g, Matrix.map_mul, Matrix.map_mul, val_wt, val_wt, fitZero, Frame.map_A, Frame.map_B, ← u]; rfl

theorem display_meet (P' : 𝔖.Part I') (w' : 𝔖.Frames I' S) (A : w'.A = w.A) (B : w'.B = w.B) (splits : ∀ t, (t ∈ I ↔ t ∈ I') ∨ w.Splits t)
    (e : ∀ i j, P'.g.1 i j * (if j ∈ I then (unifUnit 𝔖.F.O 𝔖.F.K).1 else 1) = P.g.1 i j * if j ∈ I' then (unifUnit 𝔖.F.O 𝔖.F.K).1 else 1) :
    P'.display w' = P.display w := by
  have h (t) : (t ∈ I' ↔ t ∈ I) ∨ w.A ∈ splitting S t ∧ w.B ∈ splitting S t :=
    (splits t).imp .symm fun h => ⟨mem_splitting.2 fun i n => (h i n).1, mem_splitting.2 fun i n => (h i n).2⟩
  refine Display.ext (Units.ext ?_) (Units.ext ?_) (funext fun s => ?_) <;> simp only [display_U, display_V, display_g, fitZero, triangularLiftFirstLeg, A, B]
  · exact leg_congr fun t => (h t).imp (by simp +contextual) fun h => ⟨h.1, h.2, fit_mem_splitting h.2 h.1⟩
  · exact leg_congr fun t => (h t).imp_right fun h => ⟨h.2, h.1, fit_mem_splitting h.1 h.2⟩
  have c := entry_cases fun t => (h t).imp_right fun h => fit_mem_splitting (s := 𝔖.step₁ S) h.2 h.1
  generalize (triangularLift (𝔖.step₁ S) w.B w.A).1 = a at c
  have u : 𝔖.F.ofK 𝔖.k (unifUnit 𝔖.F.O 𝔖.F.K) = 𝔖.ϖL := (𝔖.F.ofK_algebraMap ..).trans ϖL_eq.symm
  ext1 i j
  simp only [Matrix.map_mul, val_wt, coe_weights]
  rw [mul_apply, mul_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  have e := congr(𝔖.F.ofK 𝔖.k $(e i l))
  simp only [map_mul, apply_ite (𝔖.F.ofK 𝔖.k), u, map_one] at e
  simp only [mul_diagonal, map_apply]
  have := 𝔖.ϖL_ne_zero
  obtain rfl | z | z := c l j
  · grind
  · simp [z]
  · grind
end

variable (w : 𝔖.Frames I 𝔖.k) {w' : 𝔖.Frames I 𝔖.k}

def pair : Pair 𝔖.F 𝔖.k (𝔖.m + 1) := (P.display w).pair

theorem basis_display : (P.display w).basis = 𝔖.F.extendGL 𝔖.k P.g * 𝔖.toL (fitZero w) * weights I :=
  Units.ext (by rw [Display.coe_basis, display_g, Matrix.map_mul, val_wt, ← mul_assoc]; rfl)

theorem mul_toL_mul_weights_smul_std (g : GL 𝔖.N 𝔖.L) (a : GL 𝔖.N (𝔖.W₀ 𝔖.k)) (K : Finset 𝔖.N) : (g * 𝔖.toL a * weights K) • 𝔖.std = .ofSub _ g (cols (down a) K) :=
  weights_smul g (.map (𝔖.point (.id _ _)).toRingHom a) K

theorem pair_lower : (P.pair w).lower = .ofSub _ (𝔖.F.extendGL 𝔖.k P.g) (Submodule.span 𝔖.k (w.A.1.col '' I)) := by
  rw [pair, Display.pair_lower, basis_display, mul_toL_mul_weights_smul_std, down_triangularLift, cols]

theorem upper_eq : (P.pair w).upper = .ofSub _ (𝔖.F.extendGL 𝔖.k P.g) (cols (.map (frob (𝔖.ι₀ 𝔖.k) 𝔖.F.f) w.A) (insert 0 I)) := by
  have e := (P.display w).σ_basis
  have a : 𝔖.σGL (𝔖.F.extendGL 𝔖.k P.g) = 𝔖.F.extendGL 𝔖.k P.g := by ext; exact 𝔖.F.σK_ofK _
  have b : 𝔖.σGL (weights I) = weights (insert 0 I) * 𝔖.d := Units.ext <| by
    rw [Units.val_mul, coe_d, ← val_wt (insert 0 I) (.id _ _), ← Matrix.map_mul, P.wt_mul_first, val_wt]
    ext; simp [coe_weights, diagonal_apply, apply_ite 𝔖.σL]
  rw [basis_display, map_mul, map_mul, a, b, σ_toL, ← mul_assoc, mul_left_inj] at e
  have e := congr($e • 𝔖.std)
  rw [mul_toL_mul_weights_smul_std, mul_smul, toL_smul_std] at e
  rw [pair, Display.pair_upper, ← e, ← down_triangularLift (𝔖.step₁ 𝔖.k) w.B w.A]; rfl

theorem pair_upper :
    (P.pair w).upper = .ofSub _ (𝔖.F.extendGL 𝔖.k P.g) (Submodule.span 𝔖.k ((w.A.1.map (· ^ 𝔖.F.q)).col '' (insert 0 I : Finset _))) := by
  rw [upper_eq, 𝔖.F.q_eq]; rfl

theorem keeps_frob {K : Finset 𝔖.N} {A B : GL 𝔖.N 𝔖.k} (f : 𝔖.k →+* 𝔖.k) :
    Keeps K ((GeneralLinearGroup.map f A)⁻¹ * .map f B).1 ↔ Keeps K (A⁻¹ * B).1 := by
  rw [← map_inv, ← map_mul]; exact forall₄_congr fun _ _ _ _ => map_eq_zero f

theorem range_pair {z} : (∃ w, P.pair w = z) ↔ z.LiesOnComponent₂ (P.g • .std ..) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨w, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [pair_lower, Lat.extend, Lat.map_scale, ← Lat.extend, Lat.extend_smul_std]; exact Lat.le_ofSub
    · rw [pair_upper, Lat.extend_smul_std]; exact Lat.ofSub_le
  obtain ⟨U, V, l, f, u, v, rfl⟩ := Pair.on_iff_ofSub.1 h
  have c : Module.finrank 𝔖.k U = I.card := by have := P.level; omega
  let φ := frob (𝔖.ι₀ 𝔖.k)
  have sur (e) := (gl_bijective (𝔖 := 𝔖) (f := φ e) ⟨RingHom.injective _, fun a => IsAlgClosed.exists_pow_nat_eq a (pow_pos 𝔖.F.p_pos e)⟩).2
  obtain ⟨B, rfl, b⟩ := (sur (𝔖.F.f - 2 + 1)).exists.1 (exists_cols l P.zero c (c ▸ v))
  obtain ⟨A, a, a'⟩ := (sur 𝔖.F.f).exists.1 (exists_cols (U := cols (.map (φ 𝔖.F.f) (.map (φ (𝔖.F.f - 2 + 1)) B)) I) (V := V)
    (Submodule.span_le.2 (Set.image_subset_iff.2 fun j m => by have := f _ (Submodule.subset_span ⟨j, m, rfl⟩); rwa [𝔖.F.q_eq] at this))
    P.zero finrank_cols (c ▸ v))
  replace a := (keeps_frob _).1 (cols_eq.1 a.symm)
  refine ⟨⟨A, B, ?_, a⟩, Pair.ext ((pair_lower ..).trans (congrArg _ (cols_eq.2 a).symm)) ((upper_eq ..).trans (congrArg _ a'))⟩
  have := cols_eq.1 (a'.trans b.symm)
  rw [show GeneralLinearGroup.map (φ 𝔖.F.f) A = .map (φ (𝔖.F.f - 2 + 1)) (.map (φ 1) A) by
    ext; simp [φ, ← pow_mul, ← 𝔖.F.q_eq, ← 𝔖.p_mul_r'], keeps_frob] at this
  convert this; ext; simp [φ, mul_apply]

variable {w}

theorem pair_eq_iff : P.pair w = P.pair w' ↔ w.Same w' := by
  rw [eq_comm, Pair.ext_iff, pair_lower, pair_lower, upper_eq, upper_eq, Lat.ofSub_inj, Lat.ofSub_inj, ← cols, ← cols, cols_eq, cols_eq, keeps_frob]
  refine ⟨fun ⟨a, a'⟩ => ⟨a, a', (keeps_frob _).1 (cols_eq.1 ((cols_eq.2 (keeps₁ w')).trans ((cols_eq.2 a).trans (cols_eq.2 (keeps₁ w)).symm))),
    cols_eq.1 ((cols_eq.2 (keeps₀ w')).symm.trans ((cols_eq.2 ((keeps_frob _).2 a')).trans (cols_eq.2 (keeps₀ w))))⟩, fun h => ⟨h.A, h.A'⟩⟩

theorem exists_gauge (same : w.Same w') : ∃ h : 𝔖.Gauge 𝔖.k, P.display w = h • P.display w' ∧
    Opp I (down (lin₀ h)).1 (w.A⁻¹ * w'.A).1 ∧ Opp (insert 0 I) (down (lin₁ h)).1 (w.B⁻¹ * w'.B).1 := by
  obtain ⟨h, e⟩ := Display.pair_eq_iff.1 ((P.pair_eq_iff.2 same).symm)
  have key {ι : 𝔖.F.𝔽 →+* 𝔖.k} {K : Finset 𝔖.N} {a b H : GL 𝔖.N (Witt ι)} (e : a.1 * wt ι Kᶜ * H.1 = b.1 * wt ι Kᶜ) :
      Opp K (down H).1 ((down a)⁻¹ * down b).1 := by
    rw [← map_inv, ← map_mul]
    exact opp_of_wt (by rw [Units.val_mul, mul_assoc, ← e, mul_assoc, Units.inv_mul_cancel_left])
  have a : (fitZero w).1 * wt _ Iᶜ * (lin₀ h).1 = (fitZero w').1 * wt _ Iᶜ := Matrix.map_injective val_id_injective <| by
    have := congr(($(inv_smul_eq_iff.2 e)).g (.id _ _))
    rw [Display.smul_g, inv_inv, display_g, display_g, mul_assoc, ← Matrix.map_mul] at this
    exact (𝔖.F.extendGL 𝔖.k P.g).isUnit.mul_left_cancel this
  have b : (triangularLiftFirstLeg w).1 * wt _ (insert 0 I)ᶜ * (lin₁ h).1 = (triangularLiftFirstLeg w').1 * wt _ (insert 0 I)ᶜ := by
    have u : lin₁ h * (P.display w').U = (P.display w).U * Φ₀ h := by simp [e, Display.smul_U]
    have v : wt _ 𝔖.firstᶜ * (Φ₀ h).1 = (lin₀ h).1.map (𝔖.step₀ 𝔖.k).φ * wt _ 𝔖.firstᶜ := (𝔖.step₀ 𝔖.k).wt_mul_Φ h.1.1
    rw [← (P.display w').U.mul_left_inj, mul_assoc, ← Units.val_mul, u, Units.val_mul, ← mul_assoc, display_U, display_U,
      fit_mul_wt_mul_leg (keeps₀ w) (down_triangularLift ..), fit_mul_wt_mul_leg (keeps₀ w') (down_triangularLift ..)]
    have := congr(($a).map (𝔖.step₀ 𝔖.k).φ * wt (𝔖.ι₁ 𝔖.k) 𝔖.firstᶜ)
    simp only [Matrix.map_mul, map_wt, mul_assoc, ← v] at this
    rw [← mul_assoc (wt _ Iᶜ), P.wt_mul_compl] at this
    exact ϖ_smul_injective (by simpa only [smul_mul_assoc, mul_smul_comm, mul_assoc] using this)
  exact ⟨h, e, by simpa only [down_triangularLift] using key a, by simpa only [down_triangularLift] using key b⟩

end RamanujanBound.Tube.Setup.Part
