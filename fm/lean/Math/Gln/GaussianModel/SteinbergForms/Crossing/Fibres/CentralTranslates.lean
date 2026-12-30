import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.FrobeniusIsogenyCongruence
import Gln.GaussianModel.SteinbergForms.Legs.Heights.Points.SharpHeight

noncomputable section
namespace SteinbergForms.Legs.Central
open NumberField Abelian CM Matrix Filter Topology Theta Maass SteinbergForms.Legs.Heights Module
open GaussianFoundations (Lin World)
open GaussianFoundations.Ideles (Place Idele Adele pnorm primeIdele integral ev realIdele arch)
open Maass.Legs.ReciprocityClassField.ClassField (adeleMap₃ adeleMap_algebraMap₆ exists_norm_ev_adeleMap_eq_pow arch_adeleMap₃ arch_adeleMap_eq_one ev_adeleMap_eq_one_iff)
open scoped Classical
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K']

theorem amap_mem_integral (f : K →+* K') {z} (h : z ∈ integral K) : adeleMap₃ f z ∈ integral K' := fun v =>
  let ⟨_, _, e⟩ := exists_norm_ev_adeleMap_eq_pow f v; (e z).trans_le (pow_le_one₀ (norm_nonneg _) (h _))

variable [Datum] (f : K →+* F)

structure IsQuad : Prop where
  two : finrank ℚ K = 2
  same (w a) : embeddingAtInfinitePlace w (f a) = baseFieldEmbedding₂ (f a)

theorem isQuad : IsQuad (algebraMap (IntermediateField.adjoin ℚ {imag}) F) := by
  obtain ⟨d, z, e⟩ := imag_sq
  refine ⟨?_, fun w a => congr($(IntermediateField.adjoin_algHom_ext ℚ (s := {imag}) (φ₁ := ((embeddingAtInfinitePlace w).comp (algebraMap _ F)).toRatAlgHom)
    (φ₂ := ((embeddingAtInfinitePlace place).comp (algebraMap _ F)).toRatAlgHom) (by rintro _ rfl; exact embeddingAtInfinitePlace_imag ..)) a)⟩
  rw [IntermediateField.adjoin.finrank (.of_finite ..), ← minpoly.eq_of_irreducible_of_monic (X_pow_sub_C_irreducible_of_prime Nat.prime_two (a := (-d : ℚ))
    fun b => ((neg_neg_of_pos (by positivity)).trans_le (sq_nonneg b)).ne') (by simp [e]) (Polynomial.monic_X_pow_sub_C _ two_ne_zero), Polynomial.natDegree_X_pow_sub_C]

def scal : Adele K →+* Full D := (algebraMap FullAdeleRing _).comp ((Away.proj ∅).comp (adeleMap₃ f))

def cent : Idele K →* (Full D)ˣ := Units.map (scal f).toMonoidHom

theorem val_centralElement (u) : (cent f u).1 = scal f u.1 := rfl
theorem subfieldIdeleHom_mul_comm (u g) : cent f u * g = g * cent f u := Units.ext (Algebra.commutes (Away.proj ∅ (adeleMap₃ f u.1)) g.1)
theorem subfieldIdeleHom_eq_central (u) : cent f u = central (Units.map ((Away.proj ∅).comp (adeleMap₃ f)).toMonoidHom u) := rfl

theorem scal_eq (z) : scal f z = adele Special.std.incl.toRingHom (adeleMap₃ ((algebraMap F M).comp f) z) := by rw [SteinbergRankThree.adeleMap_comp₂, adele_map_algebraMap]; rfl

theorem scal_algebraMap (a) : scal f (algebraMap K _ a) = Alg.of FullAdeleRing (algebraMap F D (f a)) := by simp [scal_eq, adeleMap_algebraMap₆, adele_algebraMap]

@[fun_prop] theorem continuous_centralElement : Continuous (cent f) := Continuous.units_map _ (show Continuous (scal f) by rw [funext (scal_eq f)]; fun_prop)

variable {f} (q : IsQuad f)
include q

theorem IsQuad.centralElement_realIdele (t) : cent f (realIdele K t) = dilate (-(finrank ℚ F * n / 2 * t)) := by
  refine Units.ext (congrArg (fun z => algebraMap FullAdeleRing _ (Away.proj ∅ z)) (SteinbergRankThree.adele_ext_iff.2 ⟨?_, fun v => by simp [ev_adeleMap_eq_one_iff]⟩))
  have := finrank_pos (R := ℚ) (M := F)
  rw [arch_adeleMap₃ f (GaussianFoundations.Ideles.arch_realIdele t), GaussianFoundations.Ideles.arch_realIdele, q.two]
  congr 2; push_cast; field_simp

theorem IsQuad.modulus_centralElement (u : Idele K) : modulus (cent f u) = Real.exp (-(finrank ℚ F * n / 2 * GaussianFoundations.Ideles.pos (u : GaussianFoundations.Ideles.Class K))) := by
  obtain ⟨g, e, r, -⟩ := Maass.Legs.ReciprocityClassField.ClassField.exists_class ((algebraMap F M).comp f)
  rw [show cent f u = Special.std.idele (Units.map (adeleMap₃ ((algebraMap F M).comp f)).toMonoidHom u) from Units.ext (scal_eq f u.1), Special.modulus_idele,
    GaussianFoundations.Ideles.inorm_eq_exp, ← e, Maass.Legs.ReciprocityClassField.ClassField.pos_map, r, q.two, ← finrank_mul_finrank ℚ F M, finrank_M]; simp

variable (f) in
def step (v : Place K) : (Full D)ˣ := cent f (realIdele K (Real.log (pnorm v)) / primeIdele v)

theorem IsQuad.modulus_step (v) : modulus (step f v) = 1 := by
  rw [step, div_eq_mul_inv, map_mul, map_mul, q.modulus_centralElement, q.modulus_centralElement]; simp [GaussianFoundations.Ideles.pos_mk, ← Real.exp_add]

variable {α : Type} [Finite α] {w δ : ℝ} {x : CM.Special} {B : Matrix Ix Ix Qbar} {χ : Col → x.K →+* Qbar}

set_option maxHeartbeats 800000 in
theorem IsQuad.eventually_whole (E : Eigenframe ∅ x x.emb B χ) (res : ∀ c, (χ c).comp (algebraMap F x.K) = embeddingAtInfinitePlace c.1) (g) (a : α → D × ℝ) :
    ∀ᶠ P in Prime.large, pnorm (P.under x.emb) = P.p → pnorm (P.under (baseFieldEmbedding₂.comp f)) = P.p → ∀ Q, P.Has Q → ∀ u X, At ∅ g a w u δ X → X.frame = B →
      ∃ Y, At ∅ (step f (P.under (baseFieldEmbedding₂.comp f)) * g) a w (u / Q.p) δ Y ∧ Congr.Whole Q long X Y := by
  obtain ⟨N, fine⟩ := exists_fine g a
  obtain ⟨l, l0, den⟩ := exists_smul_adele Special.std.incl
  have den {z} (m : z ∈ integral K) : (N * l) • scal f z ∈ Adelic.multiples D ∅ N := by
    simpa only [mul_one, mul_smul, scal_eq] using (smul_mem_multiples fine.pos.ne').2 (den _ (amap_mem_integral _ m))
  filter_upwards [eventually_lt N, eventually_lt (N * l), eventually_idempotent (baseFieldEmbedding₂.comp f), E.eventually_splits (w := w) (δ := δ) g a]
    with P lt lt' idem splits one deg Q has u X A frame
  obtain ⟨_, -, splits⟩ := splits one Q has 1 u X (by rwa [map_one, one_mul]) frame
  have cop := (Nat.coprime_of_lt_prime (mul_ne_zero fine.pos.ne' l0) lt' P.p.2).symm
  have mem : (P.p.1 : 𝓞 K) ∈ (P.under (baseFieldEmbedding₂.comp f)).asIdeal := by simpa using P.mem
  rw [← has.p_eq] at lt cop deg idem mem
  have under := has.under_eq (baseFieldEmbedding₂.comp f)
  generalize P.under (baseFieldEmbedding₂.comp f) = v at *
  have p0 : (0 : ℝ) < Q.p := mod_cast Q.prime.pos
  have m : (cent f (primeIdele v)⁻¹)⁻¹.1 - 1 ∈ Adelic.multiples D ∅ N := by
    have z : ((N * l : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (mul_ne_zero fine.pos.ne' l0)
    generalize N * l = j at den cop z
    convert den (z := algebraMap K _ (j : K)⁻¹ * ((primeIdele v).1 - 1)) fun v' => ?_ using 1
    · rw [← map_nsmul, nsmul_eq_mul, ← mul_assoc, ← map_natCast (algebraMap K _), ← map_mul, mul_inv_cancel₀ z, map_inv, inv_inv, val_centralElement]; simp only [map_one, one_mul, map_sub]
    obtain rfl | n := eq_or_ne v' v
    swap; · simp [GaussianFoundations.Ideles.ev_primeIdele_ne n]
    have one : ‖algebraMap K (v'.adicCompletion K) (j : 𝓞 K)‖ = 1 := (FinitePlace.norm_eq_one_iff_notMem _ _ _).2 fun m => v'.isPrime.notMem_of_isCoprime_of_mem cop.cast m mem
    rw [RingOfIntegers.coe_eq_algebraMap, map_natCast (algebraMap (𝓞 K) _)] at one
    rw [map_mul, norm_mul, GaussianFoundations.Ideles.ev_algebraMap, map_inv₀, norm_inv, one, inv_one, one_mul, sub_eq_add_neg, map_add]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (by simp [Nat.cast_inv_le_one])
  have limit (t t' : Idele K) (c : ℚ) (h : ∀ e : 𝓞 K, 1 - e ∈ v.asIdeal → (∀ y ∈ v.asIdeal, (Q.p : 𝓞 K) ∣ e * y) →
      algebraMap K _ (c * e + (1 - e)) * (t' / t).1 ∈ integral K) : IsLimit Q X.A (lattice (cent f t * g)) (lattice (cent f t' * g)) (X.diag long c c) := fun k => by
    obtain ⟨j, small⟩ := (((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one Q.v_lt).const_mul (Q.v (1 - c))).eventually_le_const (u := Q.v Q.p ^ k)
      (by simp [pos_iff_ne_zero, Q.prime.ne_zero])).exists
    obtain ⟨e, one, ⟨r, dvd⟩, two⟩ := idem j
    obtain ⟨φ, map, mat⟩ := E.hom (algebraMap F _ (f (c * e + (1 - e))))
    rw [A.torus]
    refine ⟨φ, fine.leAt cop map ?_, fun i i' => ?_⟩
    · convert den (h e one two) using 2
      rw [← map_inv, val_centralElement, val_centralElement, div_eq_mul_inv, Units.val_mul, ← mul_assoc, mul_comm _ t⁻¹.1, map_mul (scal f), map_mul (scal f), scal_algebraMap, mul_assoc, AlgHom.commutes]
    have near : Q.v (1 - baseFieldEmbedding₂ (f e)) ≤ Q.v Q.p ^ j := by
      have a := Q.v.map_one_sub_of_lt (Ordinary.mem_under.1 (under ▸ one))
      simp at a
      refine le_of_eq_of_le ?_ (mul_le_of_le_one_right' (a := Q.v Q.p ^ j) (Q.v_le_of_isIntegral (Ordinary.isIntegral_map (baseFieldEmbedding₂.comp f) r)))
      simpa [a] using congr(Q.v (baseFieldEmbedding₂ (f $dvd)))
    have u := (isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (frame ▸ X.injective))
    have s (c : Qbar) : (B * diagonal fun _ => c) * B⁻¹ = diagonal fun _ => c := by simp [← smul_one_eq_diagonal, mul_nonsing_inv _ u]
    have r (k a) : χ k (algebraMap F _ (f a)) = baseFieldEmbedding₂ (f a) := congr($(res k) _).trans (q.same ..)
    rw [← mul_nonsing_inv_cancel_right B φ.mat u, mat, Problem.diag, frame]
    simp only [r, ite_self, s, diagonal_apply]
    split; swap; · simp
    grw [← small, ← near, ← map_mul]
    exact (congrArg Q.v (by simp; ring)).le
  have real : realMat (cent f (primeIdele v)⁻¹).1 = 1 := by
    rw [val_centralElement, scal_eq, realMat_adele_congr _ (z := 1), map_one, map_one]; rw [map_one]; exact arch_adeleMap_eq_one _ (GaussianFoundations.Ideles.arch_eq_one_iff.2 (by simp))
  have mod : modulus (cent f (primeIdele v)⁻¹) ^ n = Q.p ^ Fintype.card Ix := by
    rw [q.modulus_centralElement, ← Real.exp_log p0, ← Real.exp_nat_mul, ← Real.exp_nat_mul, GaussianFoundations.Ideles.pos_mk, IsTotallyComplex.finrank]
    simp [deg, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces]; ring
  have up := limit 1 (primeIdele v)⁻¹ Q.p fun e m _ => by simpa using div_prime_mem (add_mem (Ideal.mul_mem_right e _ mem) m)
  have down := limit (primeIdele v)⁻¹ 1 (Q.p : ℚ)⁻¹ fun e _ h => by
    rw [one_div, inv_inv]
    refine mul_prime_mem fun y m => (h y m).elim fun z q => ⟨z + (1 - e) * y, ?_⟩
    have q : (e * y : K) = Q.p * z := by simpa using congrArg (algebraMap _ K) q
    simp [add_mul, mul_assoc, q, Q.prime.ne_zero]
  simp only [map_one, one_mul, ← A.lattice, Rat.cast_inv, Rat.cast_natCast] at up down
  have ratio : modulus (step f v * g) = modulus g := by rw [map_mul, q.modulus_step, one_mul]
  rw [step, div_eq_mul_inv, map_mul (cent f), q.centralElement_realIdele, mul_assoc] at ratio ⊢
  generalize cent f (primeIdele v)⁻¹ = k at *
  have e (z : Full D) : z * g.1 = z * (k * g).1 + z * (k * g).1 * (g⁻¹.1 * (k⁻¹.1 - 1) * g) := by simp [mul_assoc, mul_sub, sub_mul]
  have le : CM.lattice (k * g) ≤ X.Λ := fun z i => by rw [A.lattice, mem_lattice, e]; exact add_mem i (fine.lattice _ m _ i)
  replace real : realMat (k * g).1 = realMat g.1 := by simp [real]
  refine ⟨{ X with Λ := CM.lattice (k * g), lattice := inferInstance, ample := X.ample.mono le, site j := torsion (k * g) (a j).1, order j := (a j).2 / (u / Q.p) },
    ⟨A.w_pos, div_pos A.u_pos p0, by simp, A.torus, Submodule.ext fun z => mem_integers_congr fun v h => (fin_mul_dilate ..).symm,
      fun j => (mem_integers_congr fun v h => by rw [map_sub, map_sub, fin_mul_dilate]).2 (torsion_spec (k * g) (a j).1), ratio.symm ▸ A.weight, fun _ => rfl, ?_⟩,
    splits.two, ?_, fun j => ⟨N, (Nat.coprime_of_lt_prime fine.pos.ne' lt Q.prime).symm, (Submodule.Quotient.mk_eq_zero _).2 (smul_torsion_mem.2 (fine.order j))⟩,
    rfl, rfl, le, fun j => ?_, rfl, splits.proj, up, down⟩
  · have := finrank_pos (R := ℚ) (M := F)
    rw [polar_dilate, real, smul_comm, div_eq_inv_mul u, mul_smul, ← Real.exp_mul, show -(_ * Real.log _) * _ = -Real.log Q.p by rw [deg]; field_simp, Real.exp_neg, Real.exp_log p0]
    exact A.above.smul (by positivity)
  · have := vol_eq (s := ∅) (g := k * g) (by simp)
    rw [map_mul, mul_pow, mod, mul_assoc (_ ^ _), ← vol_eq A.fits, real, Torus.vol, Torus.vol, ← mul_assoc (_ ^ _)] at this
    have z := (Torus.vol_pos (A := point ∅) (Λ := CM.lattice 1) (polarised ∅ g 1).posDef).ne'
    simp only [polarised_pol, A.fits, ite_true] at z
    simp only [A.torus, A.lattice, Torus.vol, mul_right_cancel₀ (right_ne_zero_of_mul z) this]; ring
  have t := torsion_spec (k * g) (a j).1
  dsimp only; rw [A.lattice, mem_lattice, map_sub, sub_mul, e]
  convert sub_mem (add_mem t (add_mem (fine.lattice _ m _ t) (fine.site j _ m))) (A.site j) using 1
  rw [sub_mul _ (Alg.of FullAdeleRing (a j).1)]; abel

theorem IsQuad.precedes {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) [HasAdic W] (a : α → D × ℝ) (x : CM.Special) {g} (p : 0 < w) (l : 1 ≤ modulus g) :
    Precedes W (conf W w a ∅ g x.frame) (fun v γ t => conf W w a ∅ (step f v * g) x.frame γ (t + Real.log (pnorm v))) fun P v =>
      P.under (baseFieldEmbedding₂.comp f) = v ∧ pnorm v = P.p ∧ pnorm (P.under x.emb) = P.p := by
  obtain ⟨C, b⟩ := exists_bounded (polarised ∅ 1 1) p (a · |>.2)
  obtain ⟨B, χ, E, inj, same, res⟩ := exists_eigenframe x
  refine Problem.reduces_fixed (V := D) (ι := Ix) W C fun δ m => ?_
  obtain ⟨u, X, A, e⟩ : ∃ u X, At ∅ g a w u δ X ∧ X.frame = B :=
    let ⟨u, X, A, _⟩ := exists_at (s := ∅) (g := g) (by simp) 1 a p m.1; ⟨u, { X with frame := B, injective := inj }, ⟨A.1, A.2, A.3, A.4, A.5, A.6, A.7, A.8, A.9⟩, rfl⟩
  obtain ⟨h, small, h0⟩ := ((eventually_all.2 fun j => eventually_imp_distrib_left.2 fun p : 0 < X.order j =>
    (Ioo_mem_nhdsGT (half_pos (mul_pos m.1 p)) : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Set.Ioo 0 _)).and self_mem_nhdsWithin).exists
  obtain ⟨p₀, k⟩ := exists_of_large (q.eventually_whole (w := w) (δ := δ) E res g a)
  refine ⟨X, u, fun _ => A.gives W b (.inr ⟨l, 1, by simpa only [e, one_mul]⟩) .., h, h0, p₀, ?_⟩
  rintro _ ⟨v, γ, t⟩ P _ ⟨rfl, rfl, (eq : (γ⁻¹ • P).under _ = v), deg, one⟩ lt
  subst eq
  obtain ⟨Q, has⟩ := (γ⁻¹ • P).exists_has
  obtain ⟨Y, A', whole⟩ := k (γ⁻¹ • P) lt one deg Q has u X A e
  have p0 : (0 : ℝ) < Q.p := mod_cast Q.prime.pos
  refine ⟨γ, Q, has, by simp, Y, 1, ?_, Real.exp_pos t, ?_⟩
  · convert A'.gives W b (B := x.frame) (.inr ⟨by rwa [map_mul, q.modulus_step, one_mul], 1, by simpa only [whole.frame, e, one_mul]⟩) γ _ using 1
    dsimp only at deg ⊢
    rw [deg, ← has.p_eq, Real.exp_add, Real.exp_log p0]; field_simp
  rw [inv_mul_cancel, mul_div_cancel_right₀ _ (Real.exp_ne_zero t)]
  refine whole.specialises (funext fun i => by rw [A.weight, A'.weight, map_mul, q.modulus_step, one_mul]) (fun j => by rw [A.order, A'.order]; field_simp) m.1 m.2.le two_pos
    (fun i => ?_) fun j p => (small j p).2
  rw [A.weight]; split; exacts [(inv_le_one_of_one_le₀ l).trans_lt one_lt_two, one_lt_two]

end SteinbergForms.Legs.Central
