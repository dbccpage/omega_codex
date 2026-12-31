import Gln.GaussianModel.SteinbergForms.Theta.Torus.Basic

noncomputable section
namespace SteinbergForms.Theta.Polarised
open Filter Topology GaussianFoundations Maass Abelian MvPowerSeries Matrix
open Fintype (card)
open scoped ComplexOrder

set_option linter.unusedSectionVars false

variable {V V' ι α β : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup V'] [Module ℚ V'] [Fintype ι] [Nonempty ι] {A : Torus V ι} {B : Torus V' ι} [A.Algebraic] [B.Algebraic]
  {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) [HasAdic W] (γ : Qbar →+* Qbar) {y y' : Polarised A} {z : Polarised B} {w w' : ℝ}

theorem exists_pullback (τ) (φ : A.Hom B) (lat : ∀ a ∈ y.Λ, φ.map a ∈ z.Λ) (pos : (φ.cls z.pol).PosDef) (h : 0 < w) (t : V') :
    ∃ (b : z.Basis τ w) (F : ∀ i, Fin (b.dim i) → _) (Λ : Submodule ℤ V) (H : _), Λ.IsLattice ℚ ∧ Λ ≤ y.Λ ∧ Monomials A Λ H F ∧ Classes A y.Λ (w • φ.cls z.pol) H ∧
      (∀ᶠ i in τ.𝒰, ∀ u, F i u ∈ A.Θ y.Λ (H i)) ∧ (∀ᶠ i in τ.𝒰, LinearIndependent Qbar (F i)) ∧
      ∀ᶠ i in τ.𝒰, ∀ a, ∃ c ≠ (0 : Qbar), ∀ x : _ → Qbar, ∑ u, x u • F i u a = c • (Germ.ofMatrix φ.mat).pull (∑ u, x u • b.sec i u (φ.map a + t)) := by
  classical
  have inj : (φ.mat.map toC).mulVec.Injective := fun u v e => mulVec_injective_iff_isUnit.2 pos.isUnit (by simp only [Torus.Hom.cls, ← mulVec_mulVec, e])
  obtain ⟨P, p⟩ : IsUnit φ.mat := by
    have := mulVec_injective_iff_isUnit.1 inj
    rw [isUnit_iff_isUnit_det] at this ⊢; exact .of_map toC _ (toC.map_det φ.mat ▸ this)
  obtain ⟨k, k0, kt⟩ := exists_nsmul_mem z.Λ t
  obtain ⟨M, _, e⟩ := exists_lattice_smul z.Λ (q := (k : ℚ)⁻¹) (by positivity)
  have le : M ≤ z.Λ := fun v h => by simpa [← Nat.cast_smul_eq_nsmul ℚ, k0.ne'] using nsmul_mem ((e v).1 h) k
  obtain ⟨H, c⟩ := exists_classes B z.Λ τ (Submodule.smul_mem _ (w / k) z.real)
  obtain ⟨b, cls⟩ := Classes.exists_basis (y := z) (H := fun i => k • H i) (by convert c.nsmul k using 1; match_scalars; field) h
  let f : Matrix ι ι ℂ →ₗ[ℝ] Matrix ι ι ℂ := .mulRight ℝ (φ.mat.map toC) ∘ₗ .mulLeft ℝ (φ.mat.map toC)ᴴ
  have div {X} (m : X ∈ classes B z.Λ) : φ.cls X ∈ classes A y.Λ := ⟨isHermitian_conjTranspose_mul_mul _ m.1, fun a u b v => φ.form_cls X a b ▸ m.2 _ (lat a u) _ (lat b v)⟩
  have jets : ∀ᶠ i in τ.𝒰, ∀ a, ∃ c ≠ (0 : Qbar), ∀ x : _ → Qbar,
      ∑ u, x u • φ.pull (B.translate (b.cls i) t (b.sec i u)) a = c • (Germ.ofMatrix φ.mat).pull (∑ u, x u • b.sec i u (φ.map a + t)) :=
    (b.classes h).1.mono fun i m a => ⟨phase (B.form (b.cls i) t (φ.map a)), (map_ne_zero toC).1 (by simp [toComplex_phase ((m.2.rational m.1).rat ..)]), fun x => by
      simp [Torus.Hom.pull_apply, Finset.smul_sum, smul_comm (x _)]⟩
  obtain ⟨s, C, fin, amp, mono⟩ := b.monomials
  refine ⟨b, fun i u => φ.pull (B.translate (b.cls i) t (b.sec i u)), _, fun i => φ.cls (b.cls i), isLattice_inf_comap y.Λ M φ.map, inf_le_left,
    ⟨_, C, fin.image fun x => (φ.cls x.1, φ.pull (B.translate x.1 t x.2)), Set.forall_mem_image.2 fun x m => ?_, mono.mono fun i h u => ?_⟩,
    ⟨(b.classes h).1.mono fun _ => div, by simpa only [Function.comp_def, f.map_smul] using! (f.continuous_of_finiteDimensional.tendsto _).comp b.tendsto_cls⟩, ?_, ?_, jets⟩
  · obtain ⟨a, m⟩ := amp x m
    exact ⟨.mono ⟨a.1.conjTranspose_mul_mul_same inj, (div ⟨a.1.1, a.2⟩).2⟩ inf_le_left, have := isLattice_inf_comap y.Λ M φ.map
      φ.pull_mem_Θ (fun _ => And.right) (B.translate_mem_Θ a.rational (B.Θ_mono le m) fun v h => by simpa [k0.ne'] using a.2.int kt ((e v).1 h))⟩
  · obtain ⟨m, a, l, e, g⟩ := h u
    refine ⟨m.map _, Multiset.forall_mem_map_iff.2 fun x h => Set.mem_image_of_mem _ (a x h), by simpa, ?_⟩
    dsimp only; rw [← e, ← g]; clear e g l
    refine And.right (a := B.Rational (m.map Prod.fst).sum) ?_
    induction m using Multiset.induction with
    | empty => exact ⟨.zero, f.map_zero.symm, funext fun _ => by
        simp [Torus.Hom.pull_apply, show phase 0 = 1 from toC.injective (by simp [toComplex_phase ⟨0, Rat.cast_zero.symm⟩])]⟩
    | cons x m ih =>
      rw [Multiset.forall_mem_cons] at a
      obtain ⟨r, e, g⟩ := ih a.2
      have q := (amp x a.1).1.rational
      simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, e, g]
      refine ⟨q.add r, (f.map_add ..).symm, funext fun v => ?_⟩
      simp only [Pi.mul_apply, Torus.Hom.pull_apply, Torus.translate_apply, ← map_mul, smul_mul_smul_comm]
      congr 2; apply toC.injective
      rw [map_mul, toComplex_phase (q.rat ..), toComplex_phase (r.rat ..), toComplex_phase ((q.add r).rat ..), ← Complex.exp_add]; simp; ring_nf
  · filter_upwards [b.mem, c.1] with i m c u
    refine φ.pull_mem_Θ lat (B.translate_mem_Θ ?_ (m u) fun v h => ?_) <;> rw [cls]
    exacts [(c.2.rational c.1).nsmul k, by simpa [-nsmul_eq_mul] using c.2.int kt h]
  filter_upwards [b.mem, b.indep, jets] with i m indep j
  obtain ⟨c, n, j⟩ := j 0
  refine Fintype.linearIndependent_iff.2 fun x e => Fintype.linearIndependent_iff.1 indep x
    (B.eq_zero_of_jet (a := t) (sum_mem fun u _ => Submodule.smul_mem _ _ (m u)) ?_)
  have := congr((Germ.ofMatrix P⁻¹.1).pull $((smul_eq_zero_iff_right n).1 ((j x).symm.trans (by simpa using congrFun e 0))))
  rw [← Abelian.Germ.comp_pull, Abelian.Germ.ofMatrix_comp, ← p] at this; simpa using this

section
variable [Finite α] (φ : A.Hom B) (lat : ∀ a ∈ y.Λ, φ.map a ∈ z.Λ) (pos : (φ.cls z.pol).PosDef) (h : 0 < w) (h' : 0 < w') (t : V')
include lat pos h h'

theorem count_hom (l : (w' • y.pol - w • φ.cls z.pol).PosSemidef) (a : α → V) (ν ν' : α → ℝ) (Y) :
    let p := B.vol z.Λ (w • z.pol) / A.vol y.Λ (w' • y.pol)
    let d := ((y.family W γ w').comap fun k => (a k, ν' k)).count Y - p * ((z.family W γ w).comap fun k => (φ.map (a k) + t, ν k)).count Y
    ((∀ k, ∀ n > (0 : ℝ), ∀ f ∈ z.ideal (ν k * n), (Germ.ofMatrix φ.mat).pull f ∈ y.ideal (ν' k * n)) → 0 ≤ d) ∧
    ((∀ k, ∀ n > (0 : ℝ), ∀ f, (Germ.ofMatrix φ.mat).pull f ∈ y.ideal (ν' k * n) → f ∈ z.ideal (ν k * n)) → d ≤ 1 - p) ∧ p ≤ 1 := by
  obtain ⟨b, F, Λ, H, _, -, m, c, sec, indep, jets⟩ := exists_pullback τ φ lat pos h t
  obtain ⟨R, -, f⟩ := exists_isFull W (b.sized h).poly (b.sized h).nonempty Set.countable_empty
  have key := count_monomials γ f m sec c (b.sized h) h' indep l (fun k => (a k, ν' k)) Y
  have := div_pos (b.sized h).1 (A.vol_pos (Λ := y.Λ) (y.posDef.smul h'))
  dsimp only; rw [← b.equiv γ h f]
  refine ⟨fun i => key.1.trans ?_, fun i => key.2.trans' ?_, sub_nonneg.1 (key.1.trans key.2)⟩
  all_goals
    refine sub_le_sub_left (mul_le_mul_of_nonneg_left (Config.count_ofSubspaces_mono (fun k => jets.mono fun n j x => ?_) Y) this.le) _
    obtain ⟨c, z, e⟩ := j (a k)
    rw [y.mem_vanishingCombinations, e, Submodule.smul_mem_iff _ z]; exact i k _ (mod_cast τ.N_pos n) _

theorem span_hom (l : (w' • y.pol - w • φ.cls z.pol).PosDef) (i : ∀ ν f, (Germ.ofMatrix φ.mat).pull f ∈ y.ideal ν ↔ f ∈ z.ideal ν) (p : Option α → V × ℝ) (Y) :
    ((z.family W γ w).comap fun k => (φ.map (p k).1 + t, (p k).2)).span Y ≤ ((y.family W γ w').comap p).span Y := by
  obtain ⟨b, F, Λ, H, _, -, m, c, sec, -, jets⟩ := exists_pullback τ φ lat pos h t
  obtain ⟨R, -, f⟩ := exists_isFull W (b.sized h).poly (b.sized h).nonempty Set.countable_empty
  refine ((((b.equiv γ h f).symm.comap _).trans (Config.equiv_of_ker (funext fun k => ?_))).span_eq Y).trans_le ((inside γ f m sec c (b.sized h) h' l p).span Y)
  have : ∀ᶠ n in τ.𝒰, y.vanishingCombinations F (p k) n = b.ker (φ.map (p k).1 + t, (p k).2) n := jets.mono fun n j => Submodule.ext fun x => by
    obtain ⟨c, z, e⟩ := j (p k).1
    rw [y.mem_vanishingCombinations, e, Submodule.smul_mem_iff _ z]; exact i ..
  exact (admissibleCommonKer_mono (this.mono fun _ => ge_of_eq)).antisymm (admissibleCommonKer_mono (this.mono fun _ => le_of_eq))
end

section
variable [Finite α] (h : 0 < w) (h' : 0 < w') (e : y.Λ = y'.Λ) (l : (w' • y'.pol - w • y.pol).PosSemidef) (a : α → V) {ν ν' : α → ℝ}
include h h' e l

theorem below_of_le (i : ∀ k, ∀ n > (0 : ℝ), y.ideal (ν k * n) ≤ y'.ideal (ν' k * n)) :
    ((y.family W γ w).comap fun k => (a k, ν k)).Below ((y'.family W γ w').comap fun k => (a k, ν' k)) (1 - A.vol y.Λ (w • y.pol) / A.vol y.Λ (w' • y'.pol)) := fun Y => by
  classical
  have c : (Torus.Hom.id A).cls y.pol = y.pol := by simp [Torus.Hom.cls]
  obtain ⟨u, -, p⟩ := count_hom W γ (y := y') (z := y) (.id A) (by simp [e]) (c.symm ▸ y.posDef) h h' 0 (c.symm ▸ l) a ν ν' Y
  replace u := u (by simpa using! i)
  simp only [← e, Torus.Hom.id_map, LinearMap.id_apply, add_zero] at u p
  nlinarith [Config.count_le_one ((y.family W γ w).comap fun k => (a k, ν k)) Y]

theorem below_of_ge (i : ∀ k, ∀ n > (0 : ℝ), y'.ideal (ν' k * n) ≤ y.ideal (ν k * n)) :
    ((y'.family W γ w').comap fun k => (a k, ν' k)).Below ((y.family W γ w).comap fun k => (a k, ν k)) (1 - A.vol y.Λ (w • y.pol) / A.vol y.Λ (w' • y'.pol)) := fun Y => by
  classical
  have c : (Torus.Hom.id A).cls y.pol = y.pol := by simp [Torus.Hom.cls]
  obtain ⟨-, u, p⟩ := count_hom W γ (y := y') (z := y) (.id A) (by simp [e]) (c.symm ▸ y.posDef) h h' 0 (c.symm ▸ l) a ν ν' Y
  replace u := u (by simpa using! i)
  simp only [← e, Torus.Hom.id_map, LinearMap.id_apply, add_zero] at u p
  nlinarith [Config.count_nonneg ((y.family W γ w).comap fun k => (a k, ν k)) Y]
end

variable (y)

theorem ideal_scale (t ν : ℝ) : (y.scale t).ideal ν = y.ideal (Real.exp t * ν) := by
  ext; simp only [mem_ideal, weight_eq, scale_weight, scale_frame, ← mul_div_assoc, ← Finset.sum_div, div_lt_iff₀' (Real.exp_pos t)]

theorem family_scale (t : ℝ) (h : 0 < w) : ((y.scale t).family W γ w).Equiv ((y.family W γ (Real.exp t * w)).comap fun a => (a.1, Real.exp t * a.2)) := fun α _ p Y => by
  have e : (Real.exp t * w) • y.pol = w • (y.scale t).pol := by rw [scale_pol]; module
  have a := below_of_le W γ (y := y.scale t) (y' := y) h (mul_pos (Real.exp_pos t) h) rfl (by rw [e, sub_self]; exact .zero) (p · |>.1) (ν := (p · |>.2))
    (ν' := fun k => Real.exp t * (p k).2) (by simp [ideal_scale, mul_assoc]) Y
  have b := below_of_ge W γ (y := y.scale t) (y' := y) h (mul_pos (Real.exp_pos t) h) rfl (by rw [e, sub_self]; exact .zero) (p · |>.1) (ν := (p · |>.2))
    (ν' := fun k => Real.exp t * (p k).2) (by simp [ideal_scale, mul_assoc]) Y
  rw [e, div_self (A.vol_pos ((y.scale t).posDef.smul h)).ne', sub_self, add_zero] at a b
  exact a.antisymm b

structure Isogeny (y : Polarised A) (z : Polarised B) extends A.Hom B where
  lattice : ∀ a ∈ y.Λ, map a ∈ z.Λ
  pol : toHom.cls z.pol = y.pol
  ideal (ν f) : (Germ.ofMatrix mat).pull f ∈ y.ideal ν ↔ f ∈ z.ideal ν

namespace Isogeny
variable {y} (φ : Isogeny y z)

theorem vol_eq (w : ℝ) : Function.Bijective φ.map ∧
    A.vol y.Λ (w • y.pol) = y.Λ.toAddSubgroup.relIndex (z.Λ.comap (φ.map.restrictScalars ℤ)).toAddSubgroup * B.vol z.Λ (w • z.pol) := by
  classical
  have inj : (φ.mat.map toC).mulVec.Injective := fun u v e => mulVec_injective_iff_isUnit.2 y.posDef.isUnit (by simp only [← φ.pol, Torus.Hom.cls, ← mulVec_mulVec, e])
  have := A.finite; have := B.finite
  let e := φ.map.linearEquivOfInjective (fun a b e => A.emb_injective (inj (by rw [← φ.emb_map, ← φ.emb_map, e]))) (A.finrank_eq.trans B.finrank_eq.symm)
  let T := (LinearEquiv.ofInjectiveEndo ((φ.mat.map toC).mulVecLin.restrictScalars ℝ) inj).toContinuousLinearEquiv
  have : (z.Λ.comap (φ.map.restrictScalars ℤ)).IsLattice ℚ := isLattice_comap z.Λ e
  have cov : B.covol z.Λ = Complex.normSq (φ.mat.map toC).det * A.covol (z.Λ.comap (φ.map.restrictScalars ℤ)) := by
    obtain ⟨n, b, -, s⟩ := A.exists_basis (z.Λ.comap (φ.map.restrictScalars ℤ))
    have t : B.lattice z.Λ = .span ℤ (Set.range ((A.realBasis b).map T.toLinearEquiv)) := by
      rw [← ZSpan.map, ← s, ← Submodule.map_comp]; ext
      simp only [Submodule.mem_map, e.surjective.exists]; exact exists_congr fun a => and_congr .rfl (Eq.congr_left (φ.emb_map a))
    simp only [Torus.covol, s, t, ZLattice.covolume_eq_measure_fundamentalDomain _ _ (ZSpan.isAddFundamentalDomain ..), ← ZSpan.map_fundamentalDomain, MeasureTheory.Measure.real]
    erw [MeasureTheory.Measure.addHaar_image_linearMap _ ((φ.mat.map toC).mulVecLin.restrictScalars ℝ)]
    rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply, ← toLin'_apply', LinearMap.det_toLin']; simp [Complex.normSq_nonneg]
  refine ⟨e.bijective, ?_⟩
  rw [Torus.vol_smul, Torus.vol_smul, Torus.vol, Torus.vol, cov, A.covol_of_le (Λ := z.Λ.comap (φ.map.restrictScalars ℤ)) (Λ' := y.Λ) φ.lattice, ← φ.pol, Torus.Hom.cls,
    det_mul, det_mul, det_conjTranspose, mul_right_comm (star _), Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.re_ofReal_mul]; ring

theorem equiv (i : ∀ a, φ.map a ∈ z.Λ → a ∈ y.Λ) (b : V') (h : 0 < w) : (y.family W γ w).Equiv ((z.family W γ).comap (φ.map · + b) w) := fun α _ p Y => by
  obtain ⟨u, v, -⟩ := count_hom W γ φ.toHom φ.lattice (φ.pol ▸ y.posDef) h h b (by rw [φ.pol, sub_self]; exact .zero) (p · |>.1) (p · |>.2) (p · |>.2) Y
  rw [(φ.vol_eq w).2, AddSubgroup.relIndex_eq_one.2 (by exact i), Nat.cast_one, one_mul, div_self (B.vol_pos (z.posDef.smul h)).ne', one_mul] at u v
  exact sub_eq_zero.1 (((v fun _ _ _ _ => (φ.ideal ..).1).trans (sub_self _).le).antisymm (u fun _ _ _ _ => (φ.ideal ..).2))

end SteinbergForms.Theta.Polarised.Isogeny
