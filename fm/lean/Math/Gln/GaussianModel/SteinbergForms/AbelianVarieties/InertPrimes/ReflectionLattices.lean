import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.TatePigeonhole
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.LatticeVolumes

noncomputable section
namespace SteinbergForms.Abelian
open Module Function Filter Scheme Scheme.Hom NumberField
open scoped ComplexOrder
set_option linter.unusedSectionVars false

variable {V W ι κ M : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] [Fintype κ] [Field M] [NumberField M] [IsCMField M]
  {A : Torus V ι} {B : Torus W κ} [A.Algebraic] [B.Algebraic] {Λ : Submodule ℤ V} {Λ' : Submodule ℤ W} [Λ.IsLattice ℚ] [Λ'.IsLattice ℚ] {P : QPlace}

instance isLattice_prod : (Λ.prod Λ').IsLattice ℚ :=
  ⟨(Submodule.IsLattice.fg (A := ℚ)).prod (Submodule.IsLattice.fg (A := ℚ)), by
    rw [Submodule.prod_coe, Submodule.span_prod_eq ℚ Λ.zero_mem Λ'.zero_mem]; simp [Submodule.IsLattice.span_eq_top]⟩

theorem QPlace.integralAt_of_le (P : QPlace) {x : M} (h : ∀ σ : M →+* Qbar, P.v (σ x) ≤ 1) : IntegralAt P.p x := by
  have m := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℚ) x)
  have l : (minpoly ℚ x).map (algebraMap ℚ Qbar) ∈ Polynomial.liftsRing P.v.integer.subtype := by
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (m.map _)]
    refine multiset_prod_mem _ (Multiset.forall_mem_map_iff.2 fun a r => sub_mem (Polynomial.X_mem_lifts _) ?_)
    obtain ⟨σ, rfl⟩ := (Set.ext_iff.1 (Embeddings.range_eval_eq_rootSet_minpoly M Qbar x) a).2 (by classical exact Multiset.mem_toFinset.2 r)
    exact Polynomial.C_mem_lifts P.v.integer.subtype ⟨_, h σ⟩
  have c (i) : ((minpoly ℚ x).coeff i).den.Coprime P.p := Nat.coprime_comm.1 <| P.prime.coprime_iff_not_dvd.2 fun d => by
    obtain ⟨a, e⟩ := (Polynomial.lifts_iff_coeff_lifts _).1 l i
    rw [Polynomial.coeff_map] at e; generalize (minpoly ℚ x).coeff i = q at d e
    refine P.prime.ne_one (Nat.eq_one_of_dvd_coprimes q.reduced (P.v_natCast_lt.1 ?_) d)
    have : P.v q.num < 1 := by
      rw [← Rat.cast_intCast, ← q.mul_den_eq_num, Rat.cast_mul, map_mul, Rat.cast_natCast, ← eq_ratCast (algebraMap ℚ Qbar), ← e]
      exact mul_lt_of_le_one_of_lt a.2 (P.v_natCast_lt.2 d)
    obtain k | k := q.num.natAbs_eq <;> rw [k] at this <;> simpa only [Int.cast_neg, Int.cast_natCast, Valuation.map_neg] using this
  let k := ∏ i ∈ (minpoly ℚ x).support, ((minpoly ℚ x).coeff i).den
  have co : k.Coprime P.p := .prod_left fun i _ => c i
  obtain ⟨f, e⟩ := (Polynomial.mem_lifts (f := algebraMap ℤ ℚ) (.C (k : ℚ) * minpoly ℚ x)).1 <| (Polynomial.lifts_iff_coeff_lifts _).2 fun i => by
    by_cases z : (minpoly ℚ x).coeff i = 0
    · exact ⟨0, by simp [z]⟩
    obtain ⟨j, e⟩ : _ ∣ k := Finset.dvd_prod_of_mem _ (Polynomial.mem_support_iff.2 z)
    exact ⟨((minpoly ℚ x).coeff i).num * j, by rw [Polynomial.coeff_C_mul, e]; simp [mul_right_comm _ (j : ℚ)]⟩
  have := isIntegral_leadingCoeff_smul f x (by rw [← Polynomial.aeval_map_algebraMap ℚ, e]; simp)
  rw [show f.leadingCoeff = k from Int.cast_injective (α := ℚ) (by
    rw [← eq_intCast (algebraMap ℤ ℚ), ← Polynomial.leadingCoeff_map_of_injective Int.cast_injective, e, m.leadingCoeff_C_mul]; rfl)] at this
  exact ⟨k, co, by simpa⟩

theorem QPlace.exists_pow_eq (P : QPlace) {x y : M} {s : ℕ} (i : IsIntegral ℤ x) (j : IsIntegral ℤ y) (a : x * IsCMField.complexConj M x = P.p ^ s)
    (b : y * IsCMField.complexConj M y = P.p ^ s) (v : ∀ σ : M →+* Qbar, P.v (σ x) = P.v (σ y)) : ∃ k > 0, x ^ k = y ^ k := by
  have n : (P.p : M) ^ s ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 P.prime.ne_zero)
  have z : y ≠ 0 := left_ne_zero_of_mul (b.trans_ne n)
  obtain ⟨k, c, h⟩ : IntegralAt P.p (x / y) := P.integralAt_of_le fun σ => by simp [v, z]
  obtain ⟨u, w, e⟩ := (c.pow_right s).isCoprime
  obtain ⟨k, p, e⟩ := Embeddings.pow_eq_one_of_norm_eq_one M ℂ (x := x / y) (by
    convert (h.zsmul u).add ((i.mul (map_isIntegral_int (IsCMField.complexConj M) j)).zsmul w)
    have e := congr(($e : M))
    push_cast [← b] at e
    simp only [zsmul_eq_mul]; field_simp; linear_combination -x * e) fun σ => (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 <| Complex.ofReal_injective <| by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← IsCMField.complexEmbedding_complexConj, ← map_mul, map_div₀, div_mul_div_comm, a, b, div_self n]; simp
  exact ⟨k, p, eq_of_div_eq_one (div_pow x y k ▸ e)⟩

namespace Model
variable (X : Model A Λ P)

def Scalar (s : ℕ) : Prop := 0 < s ∧ (P.p ^ s • Hom.id X.fibre).germ = .pow (P.p ^ (2 * s))

theorem exists_scalar [Nonempty ι] (α : A.Action M) (pure : α.Pure) {φ} (f : P.Frobenius 1 φ)
    (c : ∀ σ : M →+* Qbar, φ.comp σ = σ.comp (IsCMField.complexConj M : M →+* M)) : ∃ s, X.Scalar s := by
  obtain ⟨π, s, w⟩ := X.exists_weil α pure
  obtain ⟨k, z, e⟩ := P.exists_pow_eq (y := ((P.p ^ s : ℕ) : M)) (w.integral.pow 2) (isIntegral_natCast _) (w.pow two_pos).mul_conj (by simp [pow_mul, sq]) fun σ => by
    rw [Nat.cast_pow, ← w.mul_conj, sq, map_mul, map_mul, map_mul, map_mul]; exact congrArg _ ((f.v_eq _).symm.trans congr(P.v ($(c σ) π)))
  obtain ⟨ψ, i, g, -⟩ := ((w.pow two_pos).pow z).exists_hom
  rw [e, ← Nat.cast_pow, ← pow_mul, map_natCast] at i
  rw [i.unique (φ' := P.p ^ (s * k) • .id _) fun a => by rw [nsmul_addr]; exact (map_nsmul (toTame Λ P.p) _ a).symm] at g
  exact ⟨s * k, mul_pos w.pos z, g.trans (by congr 2; ring)⟩

variable {X}

theorem Scalar.mul {s k} (h : X.Scalar s) (z : 0 < k) : X.Scalar (s * k) :=
  ⟨mul_pos h.1 z, by simpa only [← one_def, smul_pow, one_pow, ← pow_mul, mul_assoc] using pow_germ h.2 k⟩

theorem Scalar.prod {Y : Model B Λ' P} {s t} (a : X.Scalar s) (b : Y.Scalar t) (Z : Model (A.prod B) (Λ.prod Λ') P) : ∃ s, Z.Scalar s := by
  obtain ⟨l, u⟩ := X.exists_is Z (.inl A B) (by simp)
  obtain ⟨r, v⟩ := Y.exists_is Z (.inr A B) (by simp)
  obtain ⟨k, z, σ, f, h, x, y⟩ := P.exists_fixing (Z.eventually_frobenius.and (u.eventually_comm.and v.eventually_comm)) (2 * (s * t))
  rw [mul_assoc] at f
  obtain ⟨-, φ, -, -, g, -⟩ := h _ f
  have a' := (a.mul b.1).mul z
  have x := x _ f _ φ a'.2 g
  have y := y _ f _ φ ((mul_comm t s ▸ b.mul a.1).mul z).2 g
  refine ⟨_, a'.1, (congrArg germ (ext_tame fun c => ?_)).trans g⟩
  generalize P.p ^ (s * t * k) = q at x y
  have := congr(($x).addr (toTame _ _ c.1) + ($y).addr (toTame _ _ c.2))
  simp only [comp_addr, nsmul_addr, id_addr, AddMonoidHom.comp_apply, AddMonoidHom.nsmul_apply, AddMonoidHom.id_apply, map_nsmul, u.eq, v.eq, ← nsmul_add, ← map_add] at this
  simpa using this.symm

theorem Scalar.exists_frequently {s} (h : X.Scalar s) (odd : P.p ≠ 2)
    (models : ∀ (L : Submodule ℤ V) [L.IsLattice ℚ], LeAt P.p Λ L → LeAt P.p L Λ → Nonempty (Model A L P)) {G} (amp : A.Ample Λ G)
    (T : ℕ → End ℚ V) (m : ℕ → ℕ) (co : ∀ j, (m j).Coprime P.p) (sq : ∀ j a, T j (T j a) = m j ^ 2 • a) (int : ∀ j, ∀ a ∈ Λ, T j a ∈ Λ)
    (form : ∀ j a b, A.form G (T j a) (T j b) = m j ^ 2 * A.form G a b) {I : Type} [Finite I] (e : I → A.Hom A) (st : ∀ k, ∀ a ∈ Λ, (e k).map a ∈ Λ)
    (onto : ∀ k, Surjective (e k).map) (comm : ∀ j k a, T j ((e k).map a) = (e k).map (T j a)) :
    ∃ i, ∃ᶠ j in atTop, ∃ γ : X.fibre.Hom X.fibre, (∀ d : X.fibre.State, (d.push γ).cls G = (m i * m j) ^ 2 * d.cls G) ∧
      ∀ a b, γ.addr (toTame _ _ a) = toTame _ _ b → (∀ k, γ.addr (toTame _ _ ((e k).map a)) = toTame _ _ ((e k).map b)) ∧
        (m j ^ 2 • a ∈ Λ → toTame Λ P.p (T j b) = 0) := by
  classical
  have := A.finite
  have pos (j) := Tame.pos_of_coprime (co j)
  let u (j) := LinearEquiv.ofInjectiveEndo (T j) (LeftInverse.injective (g := fun a => ((m j ^ 2 : ℕ) : ℚ)⁻¹ • T j a) fun a => by
    simp only [sq]; rw [smul_comm, Tame.nsmul_div (pow_pos (pos j) 2)])
  obtain ⟨L, _, mem⟩ : ∃ (L : ℕ → Submodule ℤ V) (_ : ∀ j, (L j).IsLattice ℚ), ∀ j a, a ∈ L j ↔ T j a ∈ Λ := ⟨_, fun j => isLattice_comap Λ (u j), fun _ _ => .rfl⟩
  have le (j) : Λ ≤ L j := fun a h => (mem j a).2 (int j a h)
  have back (j a) (h : a ∈ L j) : m j ^ 2 • a ∈ Λ := sq j a ▸ int j _ ((mem j a).1 h)
  have ge (j) : LeAt P.p (L j) Λ := fun a h => Tame.mem_iff.2 ⟨_, (co j).pow_left 2, back j a h⟩
  choose Y log using fun j => X.exists_log_eq (models (L j) (fun a h => Tame.mem_iff.2 ⟨1, by simp, by simpa using le j h⟩) (ge j)).some (le j) (ge j)
  have vol (j H) : A.vol (L j) (m j ^ 2 • H) = A.vol Λ H := by
    have : |(u j).toLinearMap.det| = (m j ^ 2) ^ Fintype.card ι := (mul_self_inj (abs_nonneg _) (by positivity)).1 <| by
      rw [abs_mul_abs_self, ← map_mul, show (u j).toLinearMap * (u j).toLinearMap = ((m j ^ 2 : ℕ) : ℚ) • 1 from
        LinearMap.ext fun a => (sq j a).trans (Nat.cast_smul_eq_nsmul ℚ _ a).symm, LinearMap.det_smul, A.finrank_eq]
      simp [two_mul, pow_add]
    rw [Torus.vol_nsmul, Torus.vol, Torus.vol, A.covol_eq_det (u j) (le j) (mem j), this]; simp [mul_assoc]
  have ample (j) {H} (a : A.Ample Λ H) (f : ∀ a b, A.form H (T j a) (T j b) = m j ^ 2 * A.form H a b) : A.Ample (L j) (m j ^ 2 • H) :=
    ⟨(a.nsmul (pow_pos (pos j) 2)).1, fun x y z w => by rw [Torus.nsmul_form, Nat.cast_pow, ← f]; exact a.2 _ ((mem ..).1 y) _ ((mem ..).1 w)⟩
  have cls (k) (c : ℕ) : (e k).cls (c • G) = c • (e k).cls G := map_nsmul (e k).clsMap ..
  obtain ⟨i, f⟩ := X.exists_frequently odd (mul_pos two_pos h.1) h.2 le ge Y log (fun j => ample j amp (form j)) (vol · G) e
    (fun j k a => by simpa only [mem, comm] using st k _)
    (fun j k => cls k _ ▸ ample j ⟨amp.1.conjTranspose_mul_mul_same <| Matrix.mulVec_injective_iff_isUnit.2 <| Matrix.mulVec_surjective_iff_isUnit.1 fun z =>
      A.denseRange_emb.induction_on z ((e k).mat.map toC).mulVecLin.range.closed_of_finiteDimensional ((onto k).forall.2 fun a => ⟨_, ((e k).emb_map a).symm⟩),
      fun a x b y => by rw [Torus.Hom.form_cls]; exact amp.2 _ (st k a x) _ (st k b y)⟩ (by simp [Torus.Hom.form_cls, ← comm, form]))
    (C' := fun k => A.vol Λ ((e k).cls G + G)) fun j k => by rw [cls, ← nsmul_add, vol]
  refine ⟨i, f.mono fun j ⟨φ, states, c⟩ => ?_⟩
  obtain ⟨α, x⟩ := X.exists_is (Y i) (.id A) (le i)
  obtain ⟨β, y⟩ := (Y j).exists_is X (.scalar A (m j ^ 2 : ℕ)) fun a h => (Nat.cast_smul_eq_nsmul ℚ (m j ^ 2) a).symm.subst (back j a h)
  have y : β.Is fun a => m j ^ 2 • (Torus.Hom.id A).map a := fun a => (y a).trans (congrArg _ (Nat.cast_smul_eq_nsmul ℚ _ a))
  refine ⟨β.comp (φ.comp α), fun d => ?_, fun a b h => ?_⟩
  · have := states (d.push α)
    rw [State.sys_eq _ _ (ample j amp (form j)), State.Θ_eq _ (ample i amp (form i)), map_nsmul, map_nsmul, x.cls amp.rational] at this
    rw [d.push_comp, d.push_comp, y.nsmul_cls amp.rational]
    simp [Torus.Hom.cls] at this ⊢; linear_combination m j ^ 2 * this
  obtain ⟨v, t⟩ := toTame_surjective (φ.addr (toTame _ _ a))
  simp only [comp_addr, AddMonoidHom.comp_apply, x.eq, Torus.Hom.id_map, LinearMap.id_apply, ← t, c _ _ _ t.symm, y.eq] at h ⊢
  have k (w : End ℚ V) (l : ∀ a ∈ Λ, w a ∈ Λ) : toTame Λ P.p (w (m j ^ 2 • v)) = toTame Λ P.p (w b) := by
    obtain ⟨g, e⟩ := Tame.exists_lift (Λ := Λ) ((toTame Λ P.p).comp w.toAddMonoidHom) fun a h => toTame_of_mem (l a h)
    exact (e _).symm.trans ((congrArg g h).trans (e b))
  refine ⟨fun i => by rw [← k _ (st i), map_nsmul (e i).map], fun n => ?_⟩
  obtain ⟨r, w⟩ := (toTame_eq_zero (Λ := L j) (p := P.p) (a := m j ^ 2 • v)).1 (by rw [map_nsmul, t, ← map_nsmul, ← map_nsmul, toTame_of_mem (le i n), map_zero])
  rw [← k _ (int j)]; exact toTame_eq_zero.2 ⟨r, by rwa [← map_nsmul, ← mem]⟩

end Model
end SteinbergForms.Abelian
