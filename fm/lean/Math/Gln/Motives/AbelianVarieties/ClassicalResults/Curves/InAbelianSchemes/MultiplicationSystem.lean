import Gln.Motives.AbelianVarieties.ClassicalResults.Curves.InAbelianSchemes.Basic

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Cv
open ShtukaTheory.Abelian Matrix Filter Topology MvPolynomial Pre
open AppellHumbert₂ (E Period)

namespace MulSystem

theorem eval₂_smul {R S σ : Type} [CommRing R] [CommRing S] [Fintype σ] (φ : R →+* S) {F : MvPolynomial σ R} {e : ℕ}
    (he : F.IsHomogeneous e) (c : S) (p : σ → S) : eval₂ φ (c • p) F = c ^ e * eval₂ φ p F := by
  rw [eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' : ∑ i, d i = e := by
    rw [← he (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd']
  ring

theorem exists_point {K B : Type} [Field K] [IsAlgClosed K] [CommRing B] [IsDomain B] [Algebra K B] [Algebra.FiniteType K B]
    {x : B} (hx : x ≠ 0) : ∃ α : B →ₐ[K] K, α x ≠ 0 := by
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := K)
  obtain ⟨m, ⟨-, hm⟩, hxm⟩ := Ideal.eq_jacobson_iff_notMem.1 (this.out (Ideal.isPrime_bot (α := B)).isRadical) x hx
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing K (B ⧸ m)
  let β : (B ⧸ m) →ₐ[K] K := IsAlgClosed.lift
  refine ⟨β.comp (Ideal.Quotient.mkₐ K m), fun h => hxm ?_⟩
  exact Ideal.Quotient.eq_zero_iff_mem.1 ((map_eq_zero β).1 h)

theorem taylor_injective {K B σ : Type} [Field K] [CommRing B] [IsDomain B] [Algebra K B] (t : σ → B)
    (ht : (aeval (R := K) t).toRingHom.Finite) (b : B →+* MvPowerSeries σ K) (hX : ∀ k, b (t k) = .X k)
    (hC : ∀ c, b (algebraMap K B c) = .C c) : Function.Injective b := by
  let := (aeval (R := K) t).toRingHom.toAlgebra
  have : Module.Finite (MvPolynomial σ K) B := ht
  have e : b.comp (aeval (R := K) t).toRingHom = coeToMvPowerSeries.ringHom :=
    MvPolynomial.ringHom_ext (fun c => by simp [hC]) fun k => by simp [hX]
  rw [RingHom.injective_iff_ker_eq_bot]
  refine Ideal.eq_bot_of_under_eq_bot (R := MvPolynomial σ K) (eq_bot_iff.2 fun P hP => ?_)
  have h : b.comp (aeval (R := K) t).toRingHom P = 0 := hP
  rw [e] at h
  exact coe_eq_zero_iff.1 h

theorem eq_zero_of_eventually {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {D : F → ℂ} (hD : Differentiable ℂ D)
    (h : ∀ᶠ z in 𝓝 0, D z = 0) (z : F) : D z = 0 := by
  have hl : Differentiable ℂ fun t : ℂ => t • z := differentiable_id.smul_const z
  have h1 : AnalyticOnNhd ℂ (fun t : ℂ => D (t • z)) Set.univ := fun t _ => (hD.comp hl).analyticAt t
  have h2 : Tendsto (fun t : ℂ => t • z) (𝓝 0) (𝓝 0) := by simpa using hl.continuous.tendsto 0
  have := congrFun (h1.eq_of_eventuallyEq (g := fun _ => 0) analyticOnNhd_const (h2.eventually h)) 1
  simpa using this

theorem differentiable_eval₂ {F R σ : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [CommRing R] (φ : R →+* ℂ)
    {θ : σ → F → ℂ} (hθ : ∀ i, Differentiable ℂ (θ i)) (P : MvPolynomial σ R) :
    Differentiable ℂ fun z => eval₂ φ (θ · z) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp only [eval₂_add]; exact hP.add hQ
  | mul_X P i hP => simp only [eval₂_mul, eval₂_X]; exact hP.mul (hθ i)

variable {R : Type} [CommRing R] {n g : ℕ} {M : Pre R n}

theorem exists_coords (hM : M.IsModel g) {S : Type} [CommRing S] {φ : R →+* S} (P : M.Pt φ) (𝔭 : Ideal S) (h𝔭 : 𝔭.IsPrime) :
    ∃ h ∉ 𝔭, ∃ r : V n S, ∀ (T : Type) [CommRing T] (α : S →+* T) (χ : R →+* T) (P' : M.Pt χ), IsUnit (α h) → M.Maps α P P' →
      M.Has P' (α ∘ r) := by
  obtain ⟨h, hh, H⟩ := hM.cover P 𝔭 h𝔭
  have m := maps_map (α := algebraMap S (Localization.Away h)) rfl P
  obtain ⟨p, hp⟩ := H _ _ _ _ (IsLocalization.Away.algebraMap_isUnit h) m
  obtain ⟨c, hc⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers h) p
  choose r hr using hc
  have hp' := hM.has_smul hp (IsLocalization.map_units (Localization.Away h) c).unit
  have e : (IsLocalization.map_units (Localization.Away h) c).unit • p = algebraMap S _ ∘ r :=
    funext fun i => by
      rw [Function.comp_apply, hr i, Algebra.smul_def, Pi.smul_apply, Units.smul_def, IsUnit.unit_spec, smul_eq_mul]
  rw [e] at hp'
  refine ⟨h, hh, r, fun T _ α χ P' hu hP => ?_⟩
  have e' := IsLocalization.Away.lift_comp (S := Localization.Away h) h hu
  have := hM.has_map (m.of_comp (hP.congr e'.symm)) hp'
  rwa [← Function.comp_assoc, ← RingHom.coe_comp, e'] at this

end MulSystem
open MulSystem

theorem mulSystem_of {R : Type} [CommRing R] {n g : ℕ} {M : Pre R n} (hM : M.IsModel g) (hB : RepBasic M) (hS : RepSmooth M)
    (hF : PencilFinite M g) (hE : PencilExpand M g) : MulSystem M g := by
  intro s φ₀ N κ _ m e _ hm
  obtain ⟨A⟩ := hB.nonempty (RingHom.id R) s.σ (Empty.elim : Empty → V n R) 1 (by simp)
  have hA : M.Has A.Q A.p := by simpa using A.fits.1
  have h0 : M.Has (1 • (0 : M.Pt (RingHom.id R))) s.o := by simpa using s.origin.1
  obtain ⟨χ, ⟨hχ, mχ⟩, -⟩ := A.univ R (RingHom.id R) (RingHom.id R) 0 s.o rfl ⟨h0, s.origin.2.1, fun k => k.elim⟩
  obtain ⟨b, hb0, hbX, hbC⟩ := (hE s.σ s.τ s.υ s.pencil R (RingHom.id R) 1 (by simp) R).1 A χ (by
    rintro (_ | k)
    · exact (hM.rep_fn A mχ h0 s.origin.2.1 _).trans s.zero
    · exact (hM.rep_fn A mχ h0 s.origin.2.1 _).trans (s.origin.2.2 k))
  obtain ⟨h, hh, r, hr⟩ := exists_coords hM (N • A.Q) (RingHom.ker (φ₀.comp χ)) (RingHom.ker_isPrime _)
  obtain ⟨H, hH⟩ := (hB.one A).1 h
  let W : κ → Fin (n + 1) → A.B := fun c k => aeval A.p (m c) * r k
  refine ⟨χ h, Fin (n + 1) × Fin (n + 1) × (Option (Fin (g - 1)) →₀ ℕ), fun x y =>
    (if y.1 = x.1 then MvPowerSeries.coeff x.2.2 (b (W y.2 x.2.1)) else 0) -
      (if y.1 = x.2.1 then MvPowerSeries.coeff x.2.2 (b (W y.2 x.1)) else 0), hh, fun φ Ω u hφ q => ?_⟩
  intro Q
  obtain ⟨A'⟩ := hB.nonempty φ s.σ (Empty.elim : Empty → V n R) 1 (by simp)
  obtain ⟨γ, ⟨-, mγ⟩, -⟩ := A.univ A'.B ((algebraMap ℂ A'.B).comp φ) _ A'.Q A'.p rfl A'.fits
  have eb : ((MvPowerSeries.map φ).comp b).comp ((algebraMap R A.B).comp (RingHom.id R)) = MvPowerSeries.C.comp φ :=
    RingHom.ext fun c => by
      have : χ (algebraMap R A.B c) = c := RingHom.congr_fun hχ c
      simp [hbC, this]
  have mb := maps_map eb A.Q
  obtain ⟨b', ⟨hb', mb'⟩, -⟩ := A'.univ _ MvPowerSeries.C _ _ _ rfl (hM.fits_map (mb.nsmul 1) A.fits)
  have hb'C (c) : b' (algebraMap ℂ A'.B c) = .C c := RingHom.congr_fun hb' c
  have ebγ : b'.comp γ = (MvPowerSeries.map φ).comp b :=
    hM.rep_ext A ((mγ.comp mb').base.trans eb.symm) (mγ.comp mb') mb
  have ebγ' (x) : b' (γ x) = MvPowerSeries.map φ (b x) := RingHom.congr_fun ebγ x
  have : Nontrivial A'.B := b'.domain_nontrivial
  have := hS.domain A'
  have : IsDomain A'.B := NoZeroDivisors.to_isDomain _
  have : Algebra.FiniteType ℂ A'.B := .of_surjective _ (hB.one A').1
  have inj : Function.Injective b' := taylor_injective _ ((hF s.σ s.τ s.υ s.pencil ℂ φ 1 (by simp)).1 A') b' (fun k => by
    have : γ (A.tu s.τ s.υ k) = A'.tu s.τ s.υ k := hM.rep_fn A mγ A'.fits.1 A'.fits.2.1 _
    rw [← this, ebγ', hbX, MvPowerSeries.map_X]) hb'C
  let w : Fin (n + 1) → Fin (n + 1) → A'.B := fun i k =>
    ∑ c, algebraMap ℂ _ (q (i, c)) * γ (W c k) - ∑ c, algebraMap ℂ _ (q (k, c)) * γ (W c i)
  have val (α : A.B →+* ℂ) (hα : α.comp ((algebraMap R A.B).comp (RingHom.id R)) = φ) (F : MvPolynomial (Fin (n + 1)) R) :
      α (aeval A.p F) = eval₂ φ (α ∘ A.p) F := by
    rw [aeval_def, eval₂_comp_left, ← hα]; rfl
  have key (α : A'.B →+* ℂ) (hα : α.comp (algebraMap ℂ A'.B) = RingHom.id ℂ) (z) (mα : M.Maps α A'.Q (u.e z))
      (hz : α (γ h) ≠ 0) (i k) : α (w i k) = 0 ↔ Q i z * u.θ k (N • z) = Q k z * u.θ i (N • z) := by
    have mz := mγ.comp mα
    obtain ⟨c, hc⟩ := (hM.has_iff (u.has z) (hM.has_map mz hA)).1 rfl
    obtain ⟨c', hc'⟩ := (hM.has_iff (u.has (N • z)) (hr ℂ (α.comp γ) φ _ (IsUnit.mk0 _ hz) (mz.nsmul N))).1 (map_nsmul _ _ _)
    have hW (a j) : α (γ (W a j)) = c ^ e * c' * (eval₂ φ (u.θ · z) (m a) * u.θ j (N • z)) := by
      have h1 := val (α.comp γ) mz.base (m a)
      rw [hc, Units.smul_def, eval₂_smul φ (hm a)] at h1
      have h2 : (α.comp γ) (r j) = c' * u.θ j (N • z) := congrFun hc' j
      change (α.comp γ) (aeval A.p (m a) * r j) = _
      rw [map_mul, h1, h2]; ring
    have hα' (x) : α (algebraMap ℂ A'.B x) = x := RingHom.congr_fun hα x
    have : α (w i k) = c ^ e * c' * (Q i z * u.θ k (N • z) - Q k z * u.θ i (N • z)) := by
      simp only [w, Q, map_sub, map_sum, map_mul α, hα', hW, mul_sub, Finset.sum_mul, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, mul_eq_zero, sub_eq_zero, or_iff_right (mul_ne_zero (pow_ne_zero _ c.ne_zero) c'.ne_zero)]
  trans ∀ i k, w i k = 0
  · simp only [funext_iff, Prod.forall]
    refine forall₂_congr fun i k => ?_
    rw [← map_eq_zero_iff b' inj, MvPowerSeries.ext_iff]
    refine forall_congr' fun d => Eq.congr ?_ rfl
    simp only [w, map_sub, map_sum, map_mul b', hb'C, ebγ', MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_map]
    simp only [mulVec, dotProduct, Matrix.map_apply, of_apply, map_sub, sub_mul, Finset.sum_sub_distrib, apply_ite φ, map_zero,
      ite_mul, zero_mul, Fintype.sum_prod_type_right, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    simp only [mul_comm]
  refine forall₂_congr fun i k => ⟨fun hw z => ?_, fun hz => ?_⟩
  · have hθ (j) : Differentiable ℂ (u.θ j) := (u.spans.1 j).differentiable
    have hN (j) : Differentiable ℂ fun z => u.θ j (N • z) := (hθ j).comp (differentiable_id.const_smul N)
    have hQ (j) : Differentiable ℂ (Q j) :=
      Differentiable.fun_sum fun a _ => (differentiable_eval₂ φ hθ (m a)).const_mul _
    refine sub_eq_zero.1 (eq_zero_of_eventually (D := fun z => Q i z * u.θ k (N • z) - Q k z * u.θ i (N • z))
      (((hQ i).mul (hN k)).sub ((hQ k).mul (hN i))) ?_ z)
    have hσ : Continuous fun z => lin φ s.σ (u.θ · z) :=
      continuous_finsetSum _ fun j _ => continuous_const.mul (hθ j).continuous
    have ho := (hM.origin_fits s φ).1
    obtain ⟨c, hc⟩ := (hM.has_iff ho.1 (u.has 0)).1 (map_zero _).symm
    have hσ0 : lin φ s.σ (u.θ · 0) = c := by rw [hc, Units.smul_def, lin_smul, ho.2.1, mul_one]
    have hσ1 : lin φ s.σ (u.θ · 0) ≠ 0 := hσ0 ▸ c.ne_zero
    have hp : ContinuousAt (fun z => (lin φ s.σ (u.θ · z))⁻¹ • fun j => u.θ j z) 0 :=
      (hσ.continuousAt.inv₀ hσ1).smul (continuous_pi fun j => (hθ j).continuous).continuousAt
    have hH' := (MvPolynomial.continuous_eval (MvPolynomial.map φ H)).continuousAt.comp hp
    have hH0 : eval ((lin φ s.σ (u.θ · 0))⁻¹ • fun j => u.θ j 0) (MvPolynomial.map φ H) ≠ 0 := by
      have mo := mχ.comp (Maps.zero (M := M) φ.comp_id)
      have h1 := val (φ.comp χ) mo.base H
      rw [hM.rep_p A mo (by simpa using ho.1) ho.2.1, hH] at h1
      rw [hσ0, hc, Units.smul_def, inv_smul_smul₀ c.ne_zero, eval_map, ← h1]
      exact hφ
    filter_upwards [hσ.continuousAt.eventually_ne hσ1, hH'.eventually_ne hH0] with z h1 h2
    have f1 : M.Has (1 • u.e z) ((lin φ s.σ (u.θ · z))⁻¹ • fun j => u.θ j z) := by
      rw [one_nsmul]; exact hM.has_smul (u.has z) (Units.mk0 _ (inv_ne_zero h1))
    have f2 : lin φ s.σ ((lin φ s.σ (u.θ · z))⁻¹ • fun j => u.θ j z) = 1 := by rw [lin_smul, inv_mul_cancel₀ h1]
    obtain ⟨α, ⟨hα, mα⟩, -⟩ := A'.univ ℂ (RingHom.id ℂ) φ (u.e z) _ φ.id_comp ⟨f1, f2, fun k => k.elim⟩
    refine sub_eq_zero.2 ((key α hα z mα ?_ i k).1 (by rw [hw, map_zero]))
    have h3 := val (α.comp γ) (mγ.comp mα).base H
    rw [hM.rep_p A (mγ.comp mα) f1 f2, hH, ← eval_map] at h3
    exact fun h4 => h2 (h3.symm.trans h4)
  · by_contra hw
    have hγ : γ h ≠ 0 := fun h1 => hφ (by
      have := congrArg MvPowerSeries.constantCoeff (ebγ' h)
      rw [h1, map_zero, map_zero, MvPowerSeries.constantCoeff_map] at this
      rw [← hb0]; exact this.symm)
    obtain ⟨α, hα⟩ := exists_point (K := ℂ) (mul_ne_zero hw hγ)
    rw [map_mul] at hα
    have e1 : α.toRingHom.comp (algebraMap ℂ A'.B) = RingHom.id ℂ := RingHom.ext fun c => α.commutes c
    have e2 : α.toRingHom.comp ((algebraMap ℂ A'.B).comp φ) = φ := RingHom.ext fun c => α.commutes _
    obtain ⟨z, hz'⟩ := u.surj (M.map α.toRingHom e2 A'.Q)
    exact left_ne_zero_of_mul hα ((key α.toRingHom e1 z ⟨e2, hz'.symm⟩ (right_ne_zero_of_mul hα) i k).2 (hz z))

end AbelianMotives.ClassicalResults₂.Cv
