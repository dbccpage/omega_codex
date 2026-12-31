import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Points.ConjugatingClasses
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.SpecialFibre.LatticeVolumes

noncomputable section
namespace SteinbergForms.Abelian
open NumberField Function Module Scheme Scheme.Hom GaussianFoundations.Ideles Filter
open scoped ComplexOrder Matrix
set_option linter.unusedSectionVars false

variable [Datum] {s s' s'' : Set Col} {H H' : Matrix Ix Ix ℂ} {Λ Λ' Λ'' L L' : Submodule ℤ D} [Λ.IsLattice ℚ] [Λ'.IsLattice ℚ] [Λ''.IsLattice ℚ] [L.IsLattice ℚ]
  [L'.IsLattice ℚ] {P : QPlace} {X : Model (point s) Λ P} {Y : Model (point s') Λ' P} {Z : Model (point s'') Λ'' P} {φ : X.fibre.Hom Y.fibre}
  {S : Finset (Place F)} {t : Alg D (Away S)} {p : ℕ} [Fact p.Prime]

theorem columns_of_form (h : ∀ a b x, (point s).form H a (b * ofM x) = (point s).form H (a * ofM (IsCMField.complexConj M x)) b) : Columns H := fun k l z => by
  classical
  obtain ⟨x, n⟩ := DFunLike.ne_iff.1 ((type_injective s).ne z)
  have : (((action s).toHom x).mat.map toC)ᴴ * H = H * ((action s).toHom (IsCMField.complexConj M x)).mat.map toC := (point s).ext_form fun a b => by
    have := h a b x
    simp only [Torus.form, ← action_act s, ← Torus.Action.toHom_map, Torus.Hom.emb_map] at this
    simpa only [Torus.form, herm, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec] using this
  have := congr($this k l)
  simpa [toComplex_complexConj, mul_comm (H k l), (starRingEnd ℂ).injective.eq_iff, toC.injective.eq_iff, n] using this

theorem quad_smul (c : ℝ) (a) : quad s H (c • a) = c ^ 2 * quad s H a := by simp only [quad, map_smul, herm_real_left, herm_real_right, Complex.re_ofReal_mul]; ring
theorem smul_quad (c : ℝ) (a) : quad s (c • H) a = c * quad s H a := by simp [quad, herm, Matrix.smul_mulVec]

theorem posDef_of_quad (h : H.IsHermitian) (p : H'.PosDef) {g : Mats} (u : IsUnit g) (e : ∀ a, quad s H a = quad s' H' (a * g)) : H.PosDef :=
  .of_dotProduct_mulVec_pos h <| (coords s).surjective.forall.2 fun a n => Complex.pos_iff.2
    ⟨(re_herm_pos p (by simpa [u.mul_left_eq_zero] using n)).trans_eq (e a).symm, (im_herm_self h _).symm⟩

theorem quad_cls (u : (point s).Hom (point s')) {g : Mats → Mats} (c : Continuous g) (e : ∀ a, mats (u.map a) = g (mats a)) (H a) :
    quad s (u.cls H) a = quad s' H (g a) := by
  rw [quad, Torus.Hom.cls, herm_conj_mul, quad, (dense_mats D).induction_on (p := fun a => u.mat.map toC *ᵥ coords s a = coords s' (g a)) a
    (isClosed_eq (continuous_const.matrix_mulVec (coords s).toContinuousLinearEquiv.continuous) ((coords s').toContinuousLinearEquiv.continuous.comp c))
    fun a => e a ▸ (u.emb_map a).symm]

def RealPull (φ : X.fibre.Hom Y.fibre) (g : Mats → Mats) : Prop :=
  ∀ H', Columns H' → (point s').Rational H' → ∃ H, Columns H ∧ (point s).Rational H ∧ Pull φ H' H ∧ ∀ a, quad s H a = quad s' H' (g a)

theorem Scales.realPull {r} (h : Scales φ r) {z : Col → ℂ} (e : ∀ c, ‖z c‖ ^ 2 = r c) : RealPull φ (· * diagOf z) :=
  fun _ c k => ⟨_, c.transfer, h.rational c k, h.pull c k, c.quad_transfer e⟩

theorem RealPull.comp {ψ : Y.fibre.Hom Z.fibre} {f g} (b : RealPull ψ g) (a : RealPull φ f) : RealPull (ψ.comp φ) fun a => g (f a) := fun _ c r =>
  let ⟨_, c, r, p, e⟩ := b _ c r; let ⟨H, c, r, q, k⟩ := a _ c r
  ⟨H, c, r, fun d => by rw [d.push_comp, p, q], fun a => (k a).trans (e _)⟩

theorem RealPull.of_nsmul {k : ℕ} {g} (h : RealPull (k • φ) g) (z : 0 < k) : RealPull φ fun a => (k : ℝ)⁻¹ • g a := fun _ c r' => by
  obtain ⟨H, c, r, p, e⟩ := h _ c r'
  refine ⟨_, fun _ _ z => by simp [c _ _ z], r.smul ((k : ℚ)⁻¹ ^ 2), fun d => ?_, fun a => by rw [smul_quad, quad_smul, e]; simp⟩
  rw [Rat.cast_smul_eq_qsmul, map_smul, ← p, d.push_nsmul _ _ r']; simp [Rat.smul_def, z.ne']

theorem Scheme.Hom.Is.realPull {u : (point s).Hom (point s')} (h : φ.Is u.map) {d g : D} (e : ∀ a, u.map a = d * a * g) (θ : M →+* M)
    (n : ∀ x, ofM x * g = g * ofM (θ x)) : RealPull φ (mats d * · * mats g) := fun H c r => by
  have k (x) : θ (IsCMField.complexConj M x) = IsCMField.complexConj M (θ x) :=
    let τ := type s (Classical.arbitrary _); τ.injective (toC.injective ((toComplex_complexConj (τ.comp θ) x).trans (toComplex_complexConj τ _).symm))
  refine ⟨u.cls H, columns_of_form (s := s) fun a b x => ?_, r.pull u.emb_map, h.cls r, quad_cls u (by fun_prop) (by simp [e]) H⟩
  simpa only [Torus.Hom.form_cls, e, mul_assoc, n, k] using c.form_mul (d * a * g) (d * b * g) (θ x)

theorem Multiplies.nsmul {f : tame Λ p →+ tame Λ' p} (o : Omits S p) (h : Multiplies t f) (k : ℕ) : Multiplies (k • t) (k • f) :=
  o.multiplies_iff.2 fun a => by rw [mul_smul_comm, map_nsmul, ← o.multiplies_iff.1 h]; rfl

theorem Multiplies.agree {f : tame Λ p →+ tame Λ' p} (o : Omits S p) (h : Multiplies t f) {x y : D} (i : Intertwines f (.mulRight ℚ x) (.mulRight ℚ y)) :
    Agree p (Alg.of _ x * t) (t * Alg.of _ y) := o.agree (Λ := Λ') fun a => by
  obtain ⟨k, z, i⟩ := i
  obtain ⟨a, rfl⟩ : ∃ b, k • b = a := ⟨_, Tame.nsmul_div z a⟩
  obtain ⟨b, u, v⟩ := ((o.eventually_point Λ' 1 (Alg.of _ a * t) 1).and (o.eventually_point Λ' 1 _ (Alg.of _ y))).exists
  simp only [one_mul, mul_one, ← map_mul, o.point_of] at u v
  simp only [map_nsmul, smul_mul_assoc, ← mul_assoc, ← map_mul, ← v, ← o.multiplies_iff.1 h]
  exact i a b ((o.multiplies_iff.1 h a).trans u.symm)

theorem push_eq {X₀ : Model (Abelian.point s) L P} {Y₀ : Model (Abelian.point s') L' P} {ψ : X₀.fibre.Hom Y₀.fibre} {ι : X.fibre.Hom X₀.fibre} {k l : ℕ}
    (o : Omits S P.p) (a : Multiplies t φ.addr) (b : Multiplies (k • t) ψ.addr) (i : ι.Is (l • ·)) (r : (Abelian.point s').Rational H) (d : X.fibre.State) :
    ((d.push ι).push ψ).cls H = (k * l) ^ 2 * (d.push φ).cls H := by
  obtain ⟨j, κ, z, c⟩ := Y.exists_nsmul_is Y₀ (.id _)
  have e : j • ψ.comp ι = (k * l) • κ.comp φ := ext_tame fun x => by
    have m := ((Multiplies.of_iff (f := κ.addr) (d := j) o).2 fun a => by rw [c]; exact congrArg _ (nsmul_eq_mul' a j)).point o
    simp only [nsmul_addr, comp_addr, AddMonoidHom.nsmul_apply, AddMonoidHom.comp_apply, i.eq, map_nsmul, o.multiplies_iff.1 a, o.multiplies_iff.1 b, m, map_natCast,
      ← nsmul_eq_mul', mul_smul_comm]
    module
  have := congr((d.push $e).cls H)
  rw [d.push_nsmul _ _ r, d.push_nsmul _ _ r, d.push_comp, d.push_comp, c.nsmul_cls r, mul_left_comm] at this
  exact (mul_left_cancel₀ (by positivity) this).trans (by simp [Torus.Hom.cls])

theorem Multiplies.exists_level {X₀ : Model (Abelian.point s) order P} {Y₀ : Model (Abelian.point s') order P} {ψ : X₀.fibre.Hom Y₀.fibre} {k : ℕ} (o : Omits S P.p)
    (h : Multiplies (k • t) ψ.addr) (c : k.Coprime P.p) (X : Model (Abelian.point s) Λ P) (Y : Model (Abelian.point s') Λ' P) (a : Standard P.p Λ) (b : Standard P.p Λ')
    (l : Carries Λ Λ' P.p t) : ∃ φ : X.fibre.Hom Y.fibre, Multiplies t φ.addr := by
  obtain ⟨i, ι, ci, u, -⟩ := X.exists_frob_zero X₀ a.2 a.1
  obtain ⟨j, κ, cj, v, -⟩ := Y₀.exists_frob_zero Y b.1 b.2
  have m := ((Multiplies.of_iff (f := κ.addr) (d := j) o).2 fun a => by rw [v]; exact congrArg _ (nsmul_eq_mul' a j)).point o
  have co := (ci.mul_left cj).mul_left c
  have e (a) : (κ.comp (ψ.comp ι)).addr (toTame _ _ a) = o.point Λ' (Alg.of _ ((i * j * k) • a) * t) := by
    simp only [comp_addr, AddMonoidHom.comp_apply, u.eq, map_nsmul, o.multiplies_iff.1 h, m, map_natCast, ← nsmul_eq_mul', mul_smul_comm, smul_mul_assoc]; module
  obtain ⟨φ, f⟩ := exists_nsmul_eq (κ.comp (ψ.comp ι)) co fun a z => by
    obtain ⟨a, m, rfl⟩ := Tame.exists_div (Tame.pos_of_coprime co) z
    rw [e, Tame.nsmul_div (Tame.pos_of_coprime co), o.carries_iff.1 l a m]
  refine ⟨φ, o.multiplies_iff.2 fun a => ?_⟩
  rw [← Tame.nsmul_div (Tame.pos_of_coprime co) a, ← e, ← f, map_nsmul, map_nsmul, nsmul_addr]; rfl

open Classical in
variable (S p) in
theorem exists_idempotent : ∃ e : Away S, Away.inf e = 0 ∧ ∀ v h, Away.fin v h e = if (p : 𝓞 F) ∈ v.asIdeal then 0 else 1 := by
  obtain ⟨T, m⟩ := (Ideal.finite_factors (I := .span {(p : 𝓞 F)}) (by simpa using NeZero.ne p)).exists_finset
  refine ⟨1 - Adelic.realUnit S - ∑ v ∈ T, Scal.single S v 1, by simp, fun v h => ?_⟩
  have k (w) : Away.fin v h (Scal.single S w 1) = if v = w then 1 else 0 := by split; exacts [by subst v; simp, Scal.fin_single_ne h ‹_› 1]
  split <;> simp [*]

open Classical in
variable (p) in
theorem exists_patch (x : Alg D (Away S)) (g : Mats) : ∃ t : Alg D (Away S), realMat t = g ∧
    ∀ v h, Addr.fin v h t = if (p : 𝓞 F) ∈ v.asIdeal then 1 else Addr.fin v h x := by
  obtain ⟨e, -, f⟩ := exists_idempotent S p
  exact ⟨1 + e • (x - 1) + Adelic.real D S (g - realMat (1 + e • (x - 1))), by rw [map_add, realMat_realAddr, add_sub_cancel], fun v h => by
    rw [map_add, Addr.fin_realAddr]; split <;> simp [*]⟩

end SteinbergForms.Abelian
