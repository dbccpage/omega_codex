import Gln.GaussianModel.SteinbergForms.AbelianVarieties.AlgebraAction.FrobeniusTwist
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.AlgebraAction.Place
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HasseNorm.TwistInvariants

noncomputable section
namespace SteinbergForms.Abelian
open Module Function Scheme Scheme.Hom NumberField
open scoped ComplexOrder
set_option linter.unusedSectionVars false

variable [Datum] {s : Set Col} {P : QPlace} {c : Col} {X : Model (point s) order P} {φ ψ : X.fibre.Hom X.fibre} {f g : Mats → Mats}

local notation "gen" => (Cyclic.gen : D)

theorem QPlace.Over.omits (h : P.Over c) : Omits lams P.p := h.p_eq ▸ omits_lams_prime

theorem gen_ne_zero : gen ≠ 0 := fun h => by simpa [h, Cyclic.param_ne_zero] using (Cyclic.gen_pow (B := D)).symm

def conjGen : End ℚ D := .mulRight ℚ gen⁻¹ * .mulLeft ℚ gen

theorem conjGen_apply (a) : conjGen a = gen * a * gen⁻¹ := rfl

theorem ofM_mul_inv (x : M) : ofM x * gen⁻¹ = gen⁻¹ * ofM (frob x) := .symm (SemiconjBy.inv_symm_left₀ (Cyclic.gen_mul x))

theorem conjGen_mul (a) (x : M) : conjGen (a * ofM x) = conjGen a * ofM (frob x) := by simp only [conjGen_apply, mul_assoc, ofM_mul_inv]

theorem conjGen_pow : conjGen ^ n = 1 := by
  have (k : ℕ) (a : D) : (conjGen ^ k) a = gen ^ k * a * (gen ^ k)⁻¹ := by
    induction k with
    | zero => simp
    | succ k ih => simp [pow_succ', ih, conjGen_apply, mul_assoc]
  ext a; simp [this, Cyclic.gen_pow, Algebra.commutes _ a, Cyclic.param_ne_zero]

theorem exists_generator (h : P.p = ℓ) (norm : ∀ σ : Qbar →+* Qbar, ∀ x ∈ P.K, σ x ∈ P.K) (models : ∀ s, Nonempty (Model (point s) order P)) (X : Model (point s) order P) :
    ∃ (u : X.fibre.Hom X.fibre) (r : Col → ℝ), u.Frob 1 ∧ (∀ e ∈ commutingEndomorphisms, ∀ e', conjGen * e = e' * conjGen → Intertwines u.addr e e') ∧ (∀ c, 0 < r c) ∧
      ∀ z : Col → ℂ, (∀ c, ‖z c‖ ^ 2 = r c) → RealPull u (mats gen * · * (diagOf z * mats gen⁻¹)) := by
  obtain ⟨σ, f⟩ := P.exists_frobenius
  obtain ⟨s', τ, t⟩ : ∃ (s' : Set Col) (τ : Col ≃ Col), ∀ c, (type s c).comp (frob : M →+* M) = type s' (τ c) := ⟨_, .prodCongr (.refl _) (.addRight 1), type_frob s⟩
  obtain ⟨Y⟩ := models s'
  obtain ⟨φ, r, fr, sc⟩ := exists_twist X Y f (norm σ) τ fun c => by rw [QPlace.comp_eq_frob h f, t]
  have st : Set.MapsTo conjGen order order := Submodule.span_le (p := order.comap (conjGen.restrictScalars ℤ)) |>.2 <| by
    rintro _ ⟨k, rfl⟩
    refine Submodule.subset_span (Set.mem_range.2 ⟨(k.1, (⟨_, map_isIntegral_int frob k.2.2⟩ : 𝓞 M)), .trans ?_ (conjGen_mul ..).symm⟩)
    rw [conjGen_apply, ← pow_mul_comm', mul_inv_cancel_right₀ gen_ne_zero]; rfl
  have l (a) : (conjGen ^ m) (conjGen a) = a := congr($((pow_succ conjGen m).symm.trans conjGen_pow) a)
  have l' (a) : conjGen ((conjGen ^ m) a) = a := congr($((pow_succ' conjGen m).symm.trans conjGen_pow) a)
  obtain ⟨u, hu⟩ := (action s').exists_hom ((action s).restrict (frob : M →+* M)) (action_pure s') (Set.range_subset_iff.2 fun i => ⟨(_, 0), (t i.1).symm⟩) conjGen
    fun x a => conjGen_mul a x
  obtain ⟨w, hw⟩ := ((action s).restrict (frob : M →+* M)).exists_hom (action s')
    (fun _ _ => by simp only [Torus.Action.restrict_type, action_type, t]; exact type_ne_conj _ _ _) (Set.range_subset_iff.2 fun i => ⟨(τ.symm i.1, 0), by simp [t]⟩)
    (conjGen ^ m) fun x a => LeftInverse.injective l (by rw [l', action_act, conjGen_mul, l']; rfl)
  obtain ⟨κ, is⟩ := Y.exists_is X u (hu ▸ st)
  obtain ⟨κ', is'⟩ := X.exists_is Y w fun a k => by rw [hw, End.pow_apply]; exact st.iterate m k
  refine ⟨κ.comp φ, r, (Frob.of_inverse (ψ := κ') (k := 1) (by simp) (ext_tame (by simp [is.eq, is'.eq, hu, hw, l]))).comp fr,
    fun e m e' k => (sc.linear e m).comp (is.intertwines (hu ▸ LinearMap.congr_fun k)), sc.pos, fun z e => ?_⟩
  simpa only [mul_assoc] using (is.realPull (hu ▸ conjGen_apply) frob ofM_mul_inv).comp (sc.realPull e)

theorem RealPull.pow (h : RealPull φ f) (k : ℕ) : RealPull (φ ^ (k + 1)) f^[k + 1] := by
  induction k with
  | zero => simpa
  | succ k ih => rw [pow_succ]; exact ih.comp h

theorem RealPull.unique (a : RealPull φ f) (b : RealPull φ g) {H} (c : Columns H) (h : (point s).Ample order H) (x) : quad s H (f x) = quad s H (g x) := by
  obtain ⟨G, c₁, r₁, p₁, e₁⟩ := a H c h.rational
  obtain ⟨G', c₂, r₂, p₂, e₂⟩ := b H c h.rational
  obtain ⟨inj, S, k⟩ := h.rational.exists_end h.1 (r₁.sub r₂) 1
  have m : S ∈ commutingEndomorphisms := mem_linears.2 fun x a => inj _ _ fun b => by
    obtain ⟨x, rfl⟩ := (IsCMField.complexConj M).surjective x
    simp [← c.form_mul, ← c₁.form_mul, ← c₂.form_mul, k]
  have z (u : (point s).Hom (point s)) (d : X.fibre.State) : d.cls (u.cls (G - G')) = 0 := by
    obtain ⟨k, ε, z, i⟩ := X.exists_nsmul_is X u
    simpa [← p₁ _, ← p₂ _, z.ne'] using i.nsmul_cls (r₁.sub r₂) d
  obtain ⟨u, hu⟩ := exists_linear s m; obtain ⟨v, hv⟩ := exists_linear s (add_mem (one_mem _) m)
  have e : 2 • u.cls H = v.cls (G - G') - (Torus.Hom.id (point s)).cls (G - G') - u.cls (G - G') := (point s).ext_form fun a b => by
    simp only [Torus.nsmul_form, Torus.sub_form (H' := Torus.Hom.cls _ _), Torus.Hom.form_cls, hu, hv, LinearMap.add_apply, End.one_apply, Torus.form_add_left,
      Torus.form_add_right, Torus.Hom.id_map, LinearMap.id_apply, Nat.cast_ofNat] at k ⊢
    linarith [k a (S b), k b (S a), Torus.form_comm (A := point s) h.1.1 (S a) (S b), Torus.form_comm (A := point s) (r₁.sub r₂).1 (S a) b]
  obtain ⟨l, ε, w, i⟩ := X.exists_nsmul_is X u
  obtain ⟨t, y, disc⟩ := exists_discrete X.fibre X.fibre h h
  obtain rfl := disc ε fun d => by
    rw [d.sys_eq _ h, i.nsmul_cls h.rational, show d.cls (u.cls H) = 0 from two_nsmul_eq_zero.1 (by rw [← map_nsmul, e]; simp only [map_sub, z, sub_self]), mul_zero]
    exact mul_nonneg y.le (d.nonneg (X.fibre.regular h))
  obtain rfl : S = 0 := Tame.map_ext P.p order fun a => by
    have := i ((l : ℚ)⁻¹ • a)
    simp only [map_smul, Tame.nsmul_div w, hu] at this; simpa using this.symm
  rw [← e₁, ← e₂, (point s).ext_form (H := G) (G := G') fun a b => by simpa [sub_eq_zero] using (k a b).symm]

theorem twisted_pow (z : Col → ℂ) : (diagOf z * mats gen⁻¹) ^ n = diagOf (fun c => ∏ j, z (c.1, j)) * mats (gen ^ n)⁻¹ := by
  have comm (z : Col → ℂ) : mats gen⁻¹ * diagOf z = diagOf (fun c => z (c.1, c.2 - 1)) * mats gen⁻¹ :=
    SemiconjBy.units_inv_symm_left (a := (Units.mk0 _ gen_ne_zero).map mats.toMonoidHom) <| show mats gen * _ = _ * mats gen by
      ext w i j; by_cases e : j = i + 1 <;> simp [diagOf, mats_apply, Cyclic.matM_gen, e, mul_comm]
  have (k : ℕ) : (diagOf z * mats gen⁻¹) ^ k = diagOf (fun c => ∏ j ∈ Finset.range k, z (c.1, c.2 - j • 1)) * mats gen⁻¹ ^ k := by
    induction k with
    | zero => ext1; simp [diagOf]
    | succ k ih =>
      rw [pow_succ', ih, mul_assoc, ← mul_assoc (mats _), comm, mul_assoc, ← pow_succ', ← mul_assoc]
      congr 1; ext1; simp [diagOf, Finset.prod_range_succ', succ_nsmul', sub_sub, mul_comm]
  rw [this, ← map_pow, inv_pow]; congr 2; ext c
  rw [Finset.prod_range]
  exact Fintype.prod_equiv (.subLeft c.2) _ _ fun j => by
    rw [show j.1 • (1 : Fin n) = j from j.induction (zero_smul ..) fun k ih => (succ_nsmul ..).trans ((congrArg (· + 1) ih).trans Fin.coeSucc_eq_succ)]; rfl

theorem Scheme.Hom.Is.v_le {x y : M} (a : φ.Is ((action s).act x)) (b : ψ.Is ((action s).act y)) {e : ℕ} (f : φ.Frob e) (g : ψ.Frob e) (τ : M →+* Qbar) :
    P.v (τ y) ≤ P.v (τ x) := by
  obtain ⟨η, -, h⟩ := g.germ
  obtain ⟨k, ω, co, e⟩ := f.divide ψ η h
  have e (v) : ω.addr (toTame _ _ (v * ofM x)) = toTame _ _ (v * ofM (k • y)) := by
    rw [map_nsmul, mul_smul_comm, map_nsmul, ← action_act s, ← action_act s, ← a, ← b]; exact congr(($e).addr _).trans (by rw [nsmul_addr]; rfl)
  obtain ⟨w, i, q⟩ : ∃ w, IsIntegral ℤ w ∧ k • y = x * w := by
    obtain rfl | z := eq_or_ne x 0
    · exact ⟨0, isIntegral_zero, (action s).act.injective (Tame.map_ext P.p order fun a => (e a).symm.trans (by simp))⟩
    have is : ω.Is ((action s).act (x⁻¹ * k • y)) := fun a => by simpa only [mul_assoc, ← map_mul, inv_mul_cancel₀ z, map_one, mul_one] using! e (a * ofM x⁻¹)
    obtain ⟨w, i, q⟩ := X.exists_is_ofM ω fun e m => is.intertwines fun a => (mem_linears.1 m _ a).symm
    exact ⟨w, i, (inv_mul_eq_iff_eq_mul₀ z).1 ((action s).act.injective (Tame.map_ext P.p order fun a => (is a).symm.trans (q a)))⟩
  exact le_of_eq_of_le (by simpa [P.v_natCast_eq.2 co] using congr(P.v (τ $q))) (mul_le_of_le_one_right' (P.v_le_of_isIntegral (map_isIntegral_int τ i)))

def Realises (o : Omits lams P.p) (φ : X.fibre.Hom X.fibre) (α : Alg D Scal → Alg D Scal) : Prop := ∀ a, φ.addr (o.point order a) = o.point order (α a)

theorem realises_of (o : Omits lams P.p) {x y : Alg D Scal} (h : ∀ a, φ.addr (toTame _ _ a) = o.point order (x * Alg.of _ a * y)) : Realises o φ (x * · * y) := fun a => by
  obtain ⟨d, u, v⟩ := ((o.eventually_point order 1 a 1).and (o.eventually_point order x a y)).exists
  simp only [one_mul, mul_one] at u
  rw [← u, o.point_of, h, v]

structure Generator (h : P.Over c) (X : Model (point {c}) order P) where
  rep : D' →+* Alg D Scal
  twist : (Alg D Scal)ˣ
  commute (x : M) : Commute twist.1 (Alg.of _ (ofM x))
  agree_rep (δ : D') : agree (twist * rep δ * twist⁻¹.1) = addr δ
  root : F
  pres : Hasse.Pres frob⁻¹ n (root / Cyclic.param D) D'
  pres_ι : pres.ι = ofM
  hom : X.fibre.Hom X.fibre
  realises : Realises h.omits hom (Alg.of _ gen * · * rep pres.j)
  real : RealPull hom (mats gen * · * realMat (rep pres.j))
  π : F
  exp : ℕ
  weil : X.Weil (action {c}) (algebraMap F M π) (n * exp)
  v_π (τ : M →+* Qbar) : P.v (τ (algebraMap F M π)) = P.v (τ (algebraMap F M root)) ^ exp

set_option maxHeartbeats 800000 in
theorem nonempty_generator (h : P.Over c) (norm : ∀ σ : Qbar →+* Qbar, ∀ x ∈ P.K, σ x ∈ P.K) (models : ∀ s, Nonempty (Model (point s) order P)) (X) :
    Nonempty (Generator h X) := by
  classical
  have o := h.omits
  obtain ⟨u, r, fr, lin, pos, real⟩ := exists_generator h.p_eq norm models X
  obtain ⟨x, -, is⟩ := X.exists_is_ofM (u ^ n) fun e me => by
    have (k : ℕ) : ∃ e' ∈ commutingEndomorphisms, conjGen ^ k * e = e' * conjGen ^ k ∧ Intertwines (u ^ k).addr e e' := by
      induction k with
      | zero => exact ⟨e, me, by simp, Is.intertwines (u := 1) (by simp [Is]) fun _ => rfl⟩
      | succ k ih =>
        obtain ⟨f, mf, a, b⟩ := ih
        obtain ⟨g, l⟩ : ∃ g, conjGen * f = g * conjGen := ⟨conjGen * f * conjGen ^ m, by rw [mul_assoc, ← pow_succ, conjGen_pow, mul_one]⟩
        refine ⟨g, mem_linears.2 (frob.surjective.forall.2 fun x => ((End.isUnit_iff _).1 (.of_pow_eq_one conjGen_pow n_ne_zero)).2.forall.2 fun a => ?_),
          by rw [pow_succ']; exact SemiconjBy.mul_left l a, by rw [pow_succ']; exact b.comp (lin f mf g l)⟩
        simp only [← conjGen_mul, show ∀ a, g (conjGen a) = conjGen (f a) from LinearMap.congr_fun l.symm, mem_linears.1 mf]
    simpa [conjGen_pow, me] using this n
  have semi (x) := lin _ (act_mem (s := {c}) x) ((action {c}).act (frob x)) (LinearMap.ext (conjGen_mul · x))
  obtain ⟨π₀, k, weil⟩ := X.exists_weil _ (action_pure {c})
  have zk := weil.pos
  have weil := mul_comm k n ▸ weil.pow (NeZero.pos n)
  generalize π₀ ^ n = π at weil
  have val (τ : M →+* Qbar) : P.v (τ π) = P.v (τ x) ^ k := by
    obtain ⟨φ, a, -, b⟩ := weil.exists_hom
    have i := is.pow k
    have f := (fr.pow n).pow k
    rw [← map_pow] at i; rw [one_mul] at f
    simpa using (i.v_le a f b τ).antisymm (a.v_le i b f τ)
  have nx : x ≠ 0 := fun e => by simpa [e, zk.ne', weil.ne_zero] using val (embeddingQbar c.1)
  obtain ⟨x, rfl⟩ := exists_of_frob_eq (x := x) <| (action {c}).act.injective <| Tame.map_ext P.p order fun b => by
    obtain ⟨k, z, i⟩ := semi x
    obtain ⟨b, rfl⟩ : ∃ a, k • a = b := ⟨_, Tame.nsmul_div z b⟩
    obtain ⟨a, e⟩ := toTame_surjective ((u ^ m).addr (toTame _ _ (b * ofM x⁻¹)))
    have e : u.addr (toTame _ _ a) = toTame _ _ b := e ▸ ((pow_succ' u m ▸ is : (u * u ^ m).Is _) _).trans (by simp [nx])
    rw [map_nsmul, map_nsmul, ← i a b e, map_nsmul, map_nsmul, ← is, ← is, ← e]; exact congr(k • ($(pow_mul_comm' u n)).addr _).symm
  obtain ⟨σ, f⟩ := P.exists_frobenius
  have per (k τ) : turn (M := M) σ (n * k) τ = τ := RingHom.ext fun x => by rw [QPlace.turn_eq h.p_eq f, pow_mul, frob_pow_n, one_pow]; rfl
  obtain ⟨n₀, n₁, n₂⟩ := h.norms f (π := x) fun τ => (pow_left_inj₀ zero_le zero_le zk.ne').1 <| by
    rw [← val, (power {c}).shimura_taniyama (QPlace.separates_ell h.p_eq) f (order_frame _ P.prime)
      (Model.Weil.isFrobenius (β := power {c}) weil fun a m => leAt_refl _ (mul_mem_order m weil.integral)) (per k), h.p_eq,
      Torus.Power.steps_mul (t := by simpa using per 1 τ), pow_mul]
  obtain ⟨j, zj, e⟩ := P.exists_pow_eq (map_isIntegral_int frob weil.integral) weil.integral (by rw [← frob_conj, ← map_mul, weil.mul_conj]; simp) weil.mul_conj
    (QPlace.v_frob h.p_eq · π)
  obtain ⟨π', eπ⟩ := exists_of_frob_eq ((map_pow ..).trans e)
  have cen (a : F) : mats (algebraMap F D a) = diagOf fun c => complexEmbeddingOver c.1 (algebraMap F M a) := by
    rw [← (ofM : M →ₐ[F] D).commutes]; ext1; simp only [mats_ofM, AlgEquiv.commutes, diagOf]
  have scal (a : Mats) (z : InfinitePlace F → ℂ) : a * diagOf (z ·.1) = z • a := by ext; simp [diagOf, mul_comm]
  have size (w) : ‖∏ j, (√(r (w, j)) : ℂ)‖ = ‖complexEmbeddingOver w (algebraMap F M x)‖ := by
    obtain ⟨H, dg, amp⟩ := exists_ample_diag {c} order
    have col : Columns H := fun _ _ z => dg fun e => z (e ▸ rfl)
    have it (d g a : Mats) (k : ℕ) : (d * · * g)^[k] a = d ^ k * a * g ^ k := by
      induction k with
      | zero => simp
      | succ k ih => rw [iterate_succ_apply', ih, pow_succ' d, pow_succ]; simp only [mul_assoc]
    have q (z : InfinitePlace F → ℂ) : quad {c} H (z • Pi.single w 1) = ‖z w‖ ^ 2 * quad {c} H (Pi.single w 1) := by
      rw [show z • (Pi.single w 1 : Mats) = (fun _ => z w : InfinitePlace F → ℂ) • Pi.single w 1 by ext1 u; by_cases e : u = w <;> simp [e], ← scal,
        ← col.quad_transfer (s := {c}) fun _ => rfl, ← smul_quad]
      congr 1; ext; simp [transfer]
    have := ((real (fun c => √(r c)) fun c => by simp [(pos c).le]).pow m).unique
      (Is.realPull (u := (action {c}).toHom _) is (d := 1) (g := ofM (algebraMap F M x)) (by simp) (.id M) fun _ => (Commute.all ..).map ofM) col amp (Pi.single w 1)
    rw [it, twisted_pow, ← map_pow, ← mul_assoc, mul_assoc (mats _), scal _ fun w => ∏ j, (√(r (w, j)) : ℂ), show ∀ a, mats (gen ^ n) * a = a * mats (gen ^ n) from
      fun a => by rw [Cyclic.gen_pow, cen]; ext; simp [diagOf, mul_comm], mul_assoc, ← map_mul, mul_inv_cancel₀ (pow_ne_zero _ gen_ne_zero), map_one, mul_one, one_mul,
      AlgHom.commutes, cen, scal _ (complexEmbeddingOver · _), q, q] at this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (mul_right_cancel₀ (re_herm_pos amp.1 (by simp)).ne' this)
  obtain ⟨z, nz, pz⟩ : ∃ z : Col → ℂ, (∀ c, ‖z c‖ ^ 2 = r c) ∧ ∀ w, ∏ j, z (w, j) = complexEmbeddingOver w (algebraMap F M x) :=
    ⟨fun c => √(r c) * if c.2 = 0 then complexEmbeddingOver c.1 (algebraMap F M x) / ∏ j, (√(r (c.1, j)) : ℂ) else 1,
      fun c => by beta_reduce; split <;> simp [-norm_prod, size, (pos c).le, (map_ne_zero _).1 nx],
      fun w => by simp [Finset.prod_mul_distrib, -mul_ite, mul_div_cancel₀, Finset.prod_ne_zero_iff, Real.sqrt_ne_zero', pos]⟩
  obtain ⟨N, ε, zN, iε⟩ := X.exists_nsmul_is X (mulHom {c} gen⁻¹ 1 (.inr ⟨1, map_one _⟩))
  have iε : ε.Is (LinearMap.mulLeft ℚ (N • gen⁻¹)) := fun a => (iε a).trans (by simp [mul_assoc])
  obtain ⟨y, my⟩ := o.exists_multiplies (f := (ε.comp u).addr) fun d => (lin _ (mulLeft_mem d) (.mulLeft ℚ (gen * d * gen⁻¹))
    (by ext; simp [conjGen_apply, mul_assoc, gen_ne_zero])).comp (iε.intertwines fun a => by simp [-nsmul_eq_mul, mul_assoc, gen_ne_zero])
  obtain ⟨y, ry, sy⟩ : ∃ y, Realises o u (Alg.of _ gen * · * y) ∧ ∀ x, Agree P.p (Alg.of _ (ofM x) * y) (y * Alg.of _ (ofM (frob x))) := by
    obtain ⟨y, rfl⟩ : ∃ t : Alg D Scal, N • t = y := ⟨Alg.of _ ((N : ℚ)⁻¹ • 1) * y, by rw [← smul_mul_assoc, ← map_nsmul, Tame.nsmul_div zN]; simp⟩
    obtain ⟨L, ε', zL, i⟩ := X.exists_nsmul_is X (mulHom {c} gen 1 (.inr ⟨1, map_one _⟩))
    have r := realises_of (φ := ε') o (x := Alg.of _ (L • gen)) (y := 1) fun a => by rw [i, mul_one, ← map_mul, o.point_of]; simp [mul_assoc]
    refine ⟨y, realises_of o fun a => ?_, fun x v k n => ?_⟩
    · obtain ⟨a, rfl⟩ : ∃ b, (N * L) • b = a := ⟨_, Tame.nsmul_div (mul_pos zN zL) a⟩
      obtain ⟨b, e⟩ := toTame_surjective (u.addr (toTame _ _ a))
      have := congrArg ε'.addr (o.multiplies_iff.1 my a)
      rw [r, comp_addr, AddMonoidHom.comp_apply, ← e, iε, i] at this
      simpa [-nsmul_eq_mul, gen_ne_zero, e, smul_smul, mul_comm L, mul_assoc] using this
    have := my.agree o ((semi x).comp (iε.intertwines (e' := .mulRight ℚ _) fun a => (mul_assoc ..).symm)) v k n
    simp only [mul_smul_comm, smul_mul_assoc, map_nsmul] at this
    simp only [nsmul_eq_mul, ← map_natCast (Alg.of (B := D) _)] at this
    exact ((Nat.cast_ne_zero (R := D).2 zN.ne').isUnit.map _).mul_left_cancel this
  have py : Agree P.p (y ^ n) (Alg.of _ (algebraMap F D (x / Cyclic.param D))) := o.agree (Λ := order) fun a => by
    have (k : ℕ) : Realises o (u ^ k) (Alg.of _ (gen ^ k) * · * y ^ k) := by
      induction k with
      | zero => simp [Realises]
      | succ k ih => intro a; rw [pow_succ' u, Hom.mul_def, comp_addr, AddMonoidHom.comp_apply, ih, ry, pow_succ' gen, pow_succ]; simp only [map_mul, mul_assoc]
    have := this n (Alg.of _ ((gen ^ n)⁻¹ * a))
    simp only [← map_mul, mul_inv_cancel_left₀ (pow_ne_zero n gen_ne_zero), o.point_of, is.eq] at this ⊢
    rw [← this, Cyclic.gen_pow, ← map_inv₀, Algebra.commutes, div_eq_inv_mul]; simp [mul_assoc]
  obtain ⟨e, inf, fin⟩ := exists_idempotent lams ℓ
  have iff {x y : Alg D Scal} : Agree P.p x y ↔ e • x = e • y := by
    rw [h.p_eq]
    exact ⟨fun a => Addr.ext_fin (Addr.realUnit_smul_eq_iff.2 (by simp [inf])) fun v k => by by_cases m : (ℓ : 𝓞 F) ∈ v.asIdeal <;> simp [fin, m, a v k],
      fun a v k n => by simpa [fin, n] using congrArg (Addr.fin v k) a⟩
  obtain ⟨δ, t, comm, sδ, pδ, eδ, rδ⟩ := exists_conj_addr inf fin (fun x => iff.1 (sy x)) (iff.1 py) n₀ n₁ n₂ (r := diagOf z * mats gen⁻¹)
    (fun x => by
      rw [realMat_of_eq, realMat_of_eq, mul_assoc, ← map_mul, ← ofM_mul_inv, map_mul, ← mul_assoc, ← mul_assoc]
      congr 1; ext1; simp [mats_ofM, diagOf, mul_comm])
    (by simp only [twisted_pow, pz, realMat_of_eq, Cyclic.gen_pow, div_eq_mul_inv, map_mul, cen x, map_inv₀ (algebraMap F D)])
  obtain ⟨rep, hr⟩ : ∃ rep : D' →+* Alg D Scal, ∀ δ, rep δ = t⁻¹.1 * agree.symm (addr δ) * t.1 :=
    ⟨(MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct t⁻¹)).comp ((agree.symm : Addr →+* _).comp addr), fun _ => rfl⟩
  rw [← hr] at eδ rδ
  exact ⟨rep, t, comm, fun δ => by simp [hr, mul_assoc], x, ⟨ofM, δ, (Hasse.semi_inv ofM).2 sδ, pδ⟩, rfl, u,
    fun a => (ry a).trans (o.point_congr fun v k n => by simp only [map_mul, iff.2 eδ v k n]), rδ ▸ real z nz, π', k * j,
    by rw [eπ, ← mul_assoc]; exact weil.pow zj, fun τ => by simp only [eπ, map_pow, val, pow_mul]⟩

end SteinbergForms.Abelian
