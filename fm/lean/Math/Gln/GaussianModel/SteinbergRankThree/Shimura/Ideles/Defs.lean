import Gln.GaussianModel.SteinbergRankThree.Shimura.Ideles.AdelicBasis
import Gln.GaussianModel.SteinbergRankThree.Shimura.Ideles.PadicCompletion
import Gln.GaussianModel.SteinbergRankThree.Shimura.Ideles.LocalIdeles

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations.Ideles NumberField Filter Topology
open Maass.Legs.ReciprocityClassField.ClassField (both ext_both both_self)

variable {K F M : Type} [Field K] [NumberField K] [Field F] [NumberField F] [Field M] [NumberField M] (f : K →+* F) (g : F →+* M)

theorem mem_primeUnder {w : Place F} {a : 𝓞 K} : a ∈ (primeUnder f w).asIdeal ↔ RingOfIntegers.mapRingHom f a ∈ w.asIdeal := .rfl
theorem primeUnder_comp (w : Place M) : primeUnder (g.comp f) w = primeUnder f (primeUnder g w) := rfl

theorem exists_pnorm_eq_under (w : Place F) : ∃ n ≠ 0, pnorm w = pnorm (primeUnder f w) ^ n := by
  let := f.toAlgebra
  have : w.1.LiesOver (primeUnder f w).1 := ⟨rfl⟩
  exact ⟨_, (w.1.inertiaDeg_pos (𝓞 K)).ne', (Ideal.absNorm_pow_inertiaDeg ..).symm⟩

theorem finite_primeUnder (v : Place K) : {w | primeUnder f w = v}.Finite := by
  refine (eventually_cofinite.1 (eventually_norm_nat F (N := pnorm v) (one_lt_pnorm v).ne_bot)).subset ?_
  rintro w (rfl : primeUnder f w = v)
  have := (norm_int_lt_iff w _).2 ((mem_primeUnder f).1 (Ideal.absNorm_mem (primeUnder f w).1))
  simp only [map_natCast] at this
  exact this.ne

theorem tendsto_primeUnder : Tendsto (primeUnder f) cofinite cofinite := .cofinite_of_finite_preimage_singleton (finite_primeUnder f)

@[irreducible] def adeleNorm (f : K →+* F) : Adele F →* Adele K := letI := (adeleMap₃ f).toAlgebra; Algebra.norm _

theorem adeleNorm_eq_det [Algebra K F] {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι K F) (x) :
    adeleNorm (algebraMap K F) x = (Matrix.of fun i j => adeleCoords b (x * algebraMap F _ (b j)) i).det := by
  let := (adeleMap₃ (algebraMap K F)).toAlgebra
  let e : Adele F ≃ₗ[Adele K] ι → Adele K := (adeleCoords b).toAddEquiv.toLinearEquiv fun c x => funext (adeleCoords_adeleMap_mul b c x)
  have h (j) : Module.Basis.ofEquivFun e j = algebraMap F _ (b j) := by
    rw [Module.Basis.coe_ofEquivFun]; exact (adeleCoords_symm b _).trans (by simp [Pi.single_apply])
  rw [adeleNorm, Algebra.norm_eq_matrix_det (.ofEquivFun e)]
  refine congrArg _ (Matrix.ext fun i j => ?_)
  rw [Algebra.leftMulMatrix_eq_repr_mul, h]; rfl

@[fun_prop] theorem continuous_adeleNorm : Continuous (adeleNorm f) := by
  let := f.toAlgebra
  refine (continuous_congr (adeleNorm_eq_det (Module.finBasis K F))).2 (.matrix_det (continuous_matrix fun i j => ?_))
  exact (continuous_apply i).comp ((continuous_adeleCoords _).comp (continuous_mul_const _))

theorem adeleNorm_both [Algebra K F] (a) : adeleNorm (algebraMap K F) (both F a) = both K (Algebra.norm K a.1, Algebra.norm K a.2) := by
  let b := Module.finBasis K F
  let m := Matrix.of fun i j => (Algebra.leftMulMatrix b a.1 i j, Algebra.leftMulMatrix b a.2 i j)
  have : m.det = ((Algebra.leftMulMatrix b a.1).det, (Algebra.leftMulMatrix b a.2).det) := Prod.ext ((RingHom.fst K K).map_det m) ((RingHom.snd K K).map_det m)
  rw [adeleNorm_eq_det b, Algebra.norm_eq_matrix_det b, Algebra.norm_eq_matrix_det b, ← this, RingHom.map_det]
  refine congrArg _ (Matrix.ext fun i j => ?_)
  rw [Matrix.of_apply, ← both_self, ← map_mul, adeleCoords_both]
  simp [m, Algebra.leftMulMatrix_eq_repr_mul]

theorem adeleNorm_algebraMap [Algebra K F] (a : F) : adeleNorm (algebraMap K F) (algebraMap F _ a) = algebraMap K _ (Algebra.norm K a) := by
  rw [← both_self, adeleNorm_both, both_self]

theorem adeleNorm_adeleMap [Algebra K F] : ∀ x, adeleNorm (algebraMap K F) (adeleMap₃ (algebraMap K F) x) = x ^ Module.finrank K F :=
  ext_both fun a b => by simp [adeleNorm_both, Algebra.norm_algebraMap, ← map_pow (both K)]

theorem adeleNorm_comp : ∀ x, adeleNorm (g.comp f) x = adeleNorm f (adeleNorm g x) := ext_both fun a b => by
  algebraize [f, g, g.comp f]
  show adeleNorm (algebraMap K M) _ = adeleNorm (algebraMap K F) (adeleNorm (algebraMap F M) _)
  simp only [adeleNorm_both, Algebra.norm_norm]

@[simp] theorem adeleNorm_id : ∀ x, adeleNorm (.id K) x = x := ext_both fun a b => by simpa using adeleNorm_both (K := K) (a, b)

theorem ev_adeleNorm_congr {v : Place K} {x y : Adele F} (h : ∀ w, primeUnder f w = v → ev w x = ev w y) :
    ev v (adeleNorm f x) = ev v (adeleNorm f y) := by
  let := f.toAlgebra
  simp only [show adeleNorm f = adeleNorm (algebraMap K F) from rfl, adeleNorm_eq_det (Module.finBasis K F), RingHom.map_det]
  exact congrArg _ (Matrix.ext fun i j => (ev_adeleCoords_eq_iff _).2 (fun w e => by rw [map_mul, map_mul, h w e]) i)

theorem arch_adeleNorm_congr {x y : Adele F} (h : arch x = arch y) : arch (adeleNorm f x) = arch (adeleNorm f y) := by
  let := f.toAlgebra
  simp only [show adeleNorm f = adeleNorm (algebraMap K F) from rfl, adeleNorm_eq_det (Module.finBasis K F), RingHom.map_det]
  exact congrArg _ (Matrix.ext fun i j => (arch_adeleCoords_eq_iff _).2 (by rw [map_mul, map_mul, h]) i)

def ideleNorm : Idele F →* Idele K := Units.map (adeleNorm f)

theorem val_ideleNorm (x) : (ideleNorm f x).1 = adeleNorm f x := rfl
@[fun_prop] theorem continuous_ideleNorm : Continuous (ideleNorm f) := Units.continuous_map (continuous_adeleNorm f)
theorem ideleNorm_comp (x) : ideleNorm (g.comp f) x = ideleNorm f (ideleNorm g x) := Units.ext (adeleNorm_comp ..)

theorem exists_classNorm : ∃ n : GaussianFoundations.Ideles.Class F →ₜ* GaussianFoundations.Ideles.Class K, ∀ x : Idele F, n x = ideleNorm f x :=
  letI := f.toAlgebra
  Maass.Legs.ReciprocityClassField.ClassField.exists_classMap _ (continuous_adeleNorm f) fun a => ⟨_, adeleNorm_algebraMap a⟩

def classNorm (f : K →+* F) : GaussianFoundations.Ideles.Class F →ₜ* GaussianFoundations.Ideles.Class K := (exists_classNorm f).choose

@[simp] theorem classNorm_mk (x : Idele F) : classNorm f x = ideleNorm f x := (exists_classNorm f).choose_spec x

@[simp] theorem classNorm_real (t) : classNorm f (real F t) = real K t := by
  let := f.toAlgebra
  have n : (Module.finrank K F : ℝ) ≠ 0 := mod_cast Module.finrank_pos.ne'
  have : (realIdele F t).1 = adeleMap₃ f (realIdele K (t / Module.finrank K F)) := by
    refine Adele.ext ?_ fun w => ((Maass.Legs.ReciprocityClassField.ClassField.ev_adeleMap_eq_one_iff f).2 (ev_realIdele ..)).symm
    rw [Maass.Legs.ReciprocityClassField.ClassField.arch_adeleMap₃ f (arch_realIdele _), arch_realIdele, ← Module.finrank_mul_finrank ℚ K F]
    congr 2; push_cast; ring
  refine (classNorm_mk ..).trans (congrArg _ (Units.ext ?_))
  rw [val_ideleNorm, this]
  refine (adeleNorm_adeleMap _).trans (Adele.ext ?_ (by simp))
  rw [map_pow, arch_realIdele, arch_realIdele, ← map_pow, ← Real.exp_nat_mul]
  congr 2; field_simp

@[simp] theorem pos_classNorm (c) : pos (classNorm f c) = pos c := by rw [Maass.Legs.ReciprocityClassField.ClassField.pos_map, classNorm_real, pos_real]

theorem classNorm_comp (c) : classNorm (g.comp f) c = classNorm f (classNorm g c) :=
  QuotientGroup.induction_on c fun x => by simp [ideleNorm_comp]

@[simp] theorem classNorm_id (c) : classNorm (.id K) c = c :=
  QuotientGroup.induction_on c fun _ => (classNorm_mk ..).trans (congrArg _ (Units.ext (adeleNorm_id _)))

@[simp] theorem inorm_ideleNorm (x) : inorm (ideleNorm f x) = inorm x := by rw [inorm_eq_exp, inorm_eq_exp, ← classNorm_mk, pos_classNorm]

theorem ideleNorm_atFin (w : Place F) (x) : ∃ y, ideleNorm f (atFin w x) = atFin (primeUnder f w) y ∧ ‖y.1‖ = ‖x.1‖ := by
  have e := eq_atFin (x := ideleNorm f (atFin w x)) (v := primeUnder f w) ((arch_adeleNorm_congr f (y := 1) (by rw [arch_atFin, map_one])).trans (by simp))
    fun v n => (ev_adeleNorm_congr f (y := 1) fun u e => ev_atFin_ne (by rintro rfl; exact n e.symm) _).trans (by simp)
  exact ⟨_, e, by rw [← inorm_atFin, ← e, inorm_ideleNorm, inorm_atFin]⟩

theorem norm_ev_adeleNorm (v : Place K) (x : Idele F) : ‖ev v (adeleNorm f x)‖ = ∏ w ∈ (finite_primeUnder f v).toFinset, ‖ev w x.1‖ := by
  rw [ev_adeleNorm_congr f (y := ∏ w ∈ (finite_primeUnder f v).toFinset, (atFin w (fin w x)).1), map_prod, map_prod, norm_prod]
  · refine Finset.prod_congr rfl fun w m => ?_
    obtain rfl : primeUnder f w = v := by simpa using m
    obtain ⟨y, e, n⟩ := ideleNorm_atFin f w (fin w x)
    rwa [← val_ideleNorm, e, ev_atFin]
  · intro w e
    rw [map_prod, Finset.prod_eq_single_of_mem w (by simpa) fun u _ n => ev_atFin_ne n.symm _, ev_atFin, fin_eq_ev]

theorem classNorm_primeClass {w : Place F} {n : ℕ} (h : pnorm w = pnorm (primeUnder f w) ^ n) :
    ∃ u : ((primeUnder f w).adicCompletion K)ˣ, ‖u.1‖ = 1 ∧ classNorm f (primeClass w) = primeClass (primeUnder f w) ^ n * (atFin _ u : GaussianFoundations.Ideles.Class K) := by
  obtain ⟨y, (e : ideleNorm f (primeIdele w) = _), k⟩ := ideleNorm_atFin f w _
  obtain ⟨u, a, b⟩ := exists_atFin_eq_pow (n := n) (k.trans ((norm_uniformiser w).trans (by rw [h]; simp)))
  exact ⟨u, a, by rw [primeClass, classNorm_mk, e, b]; rfl⟩

theorem eventually_classNorm_primeClass {N : ℕ} (z : N ≠ 0) : ∀ᶠ w : Place F in cofinite, ∀ n : ℕ, pnorm w = pnorm (primeUnder f w) ^ n →
    ∃ u ∈ U K N, classNorm f (primeClass w) = primeClass (primeUnder f w) ^ n * u :=
  ((tendsto_primeUnder f).eventually (eventually_atFin_mem_U K z)).mono fun _ m _ h => let ⟨u, a, b⟩ := classNorm_primeClass f h; ⟨_, m u a, b⟩

variable {p : ℕ} [Fact p.Prime] (j : F →+* ℚ_[p])

theorem exists_padicPlace : ∃ (w : Place F) (e : w.adicCompletion F ≃+* ℚ_[p]), (∀ x, ‖e x‖ = ‖x‖) ∧ ∀ a, e (algebraMap F _ a) = j a :=
  (exists_padicCompletion j).imp fun _ => And.right

def padicPlace : Place F := (exists_padicPlace j).choose

def padicEquiv : (padicPlace j).adicCompletion F ≃+* ℚ_[p] := (exists_padicPlace j).choose_spec.choose

@[simp] theorem norm_padicEquiv (x) : ‖padicEquiv j x‖ = ‖x‖ := (exists_padicPlace j).choose_spec.choose_spec.1 x
@[simp] theorem padicEquiv_algebraMap (a) : padicEquiv j (algebraMap F _ a) = j a := (exists_padicPlace j).choose_spec.choose_spec.2 a

theorem isometry_padicEquiv : Isometry (padicEquiv j) := AddMonoidHomClass.isometry_of_norm _ (norm_padicEquiv j)

theorem mem_padicPlace {a : 𝓞 F} : a ∈ (padicPlace j).asIdeal ↔ ‖j a‖ < 1 := by rw [← norm_int_lt_iff, ← norm_padicEquiv, padicEquiv_algebraMap]

theorem padicPlace_eq_iff {w : Place F} : padicPlace j = w ↔ ∀ a : 𝓞 F, a ∈ w.asIdeal ↔ ‖j a‖ < 1 := by
  simp only [eq_comm (b := w), IsDedekindDomain.HeightOneSpectrum.ext_iff, Ideal.ext_iff, mem_padicPlace, Iff.comm]

@[simp] theorem pnorm_padicPlace : pnorm (padicPlace j) = p := by
  obtain ⟨w, n, e, a, b⟩ := exists_padicCompletion j
  rwa [(padicPlace_eq_iff j (w := w)).2 fun x => by rw [← norm_int_lt_iff, ← a, b]]

theorem primeUnder_padicPlace : primeUnder f (padicPlace j) = padicPlace (j.comp f) :=
  ((padicPlace_eq_iff _).2 fun _ => (mem_primeUnder f).trans (mem_padicPlace j)).symm

def padicEv : Adele F →+* ℚ_[p] := (padicEquiv j).toRingHom.comp (ev _)

theorem padicEv_apply (x) : padicEv j x = padicEquiv j (ev _ x) := rfl
@[fun_prop] theorem continuous_padicEv : Continuous (padicEv j) := (isometry_padicEquiv j).continuous.comp (continuous_ev _)
@[simp] theorem padicEv_algebraMap (a) : padicEv j (algebraMap F _ a) = j a := padicEquiv_algebraMap j a
@[simp] theorem padicEv_adeleMap : ∀ x, padicEv j (adeleMap₃ f x) = padicEv (j.comp f) x := ext_both (by simp [padicEv_apply])

def padicIdele : ℚ_[p]ˣ →* Idele F := (atFin (padicPlace j)).comp (Units.map (padicEquiv j).symm.toMonoidHom)

@[simp] theorem padicEv_padicIdele (x) : padicEv j (padicIdele j x) = x := (congrArg (padicEquiv j) (ev_atFin _)).trans (by simp)
@[simp] theorem arch_padicIdele (x) : arch (padicIdele j x).1 = 1 := arch_atFin _
theorem ev_padicIdele_ne {w : Place F} (h : w ≠ padicPlace j) (x) : ev w (padicIdele j x).1 = 1 := ev_atFin_ne h _
@[simp] theorem inorm_padicIdele (x) : inorm (padicIdele j x) = ‖x.1‖ := (inorm_atFin _).trans (by rw [← norm_padicEquiv]; simp)

theorem ideleNorm_padicIdele (x) : ideleNorm f (padicIdele j x) = padicIdele (j.comp f) x := by
  obtain ⟨y, e⟩ : ∃ y, ideleNorm f (padicIdele j x) = atFin (padicPlace (j.comp f)) y := by
    rw [← primeUnder_padicPlace]; exact (ideleNorm_atFin ..).imp fun _ => And.left
  suffices padicEv (j.comp f) (ideleNorm f (padicIdele j x)) = x by
    rw [e, padicEv_apply, ev_atFin] at this
    exact e.trans (congrArg (atFin _) (Units.ext ((padicEquiv _).eq_symm_apply.2 this)))
  let := f.toAlgebra
  let b := Module.finBasis K F
  obtain ⟨z, h⟩ := add_left_surjective 1 (padicIdele j x).1
  obtain ⟨s, k⟩ : ∃ s : _ → Adele K, ∀ i, padicEv (j.comp f) (s i) = j (b i) := ⟨fun i => adeleAt _ ((padicEquiv (j.comp f)).symm (j (b i))), by simp [padicEv_apply]⟩
  have r (i) : z * algebraMap F _ (b i) = adeleMap₃ (algebraMap K F) (s i) * z := by
    rw [mul_comm, eq_sub_of_add_eq' h]
    refine Adele.ext (by simp) fun w => ?_
    obtain rfl | n := eq_or_ne w (padicPlace j)
    · rw [map_mul, map_mul]
      exact congrArg (· * _) ((padicEquiv j).injective ((padicEv_algebraMap ..).trans ((padicEv_adeleMap f j _).trans (k i)).symm))
    · simp [ev_padicIdele_ne j n]
  have d : adeleNorm f (1 + z) = 1 + s ⬝ᵥ adeleCoords b z := by
    rw [← Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Unit)]
    refine (adeleNorm_eq_det b _).trans (congrArg _ (Matrix.ext fun i l => ?_))
    rw [Matrix.of_apply, add_mul, r, map_add, Pi.add_apply, adeleCoords_adeleMap_mul]
    simp [Matrix.mul_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm, mul_comm]
  rw [← padicEv_padicIdele j x, val_ideleNorm, ← h, d]
  conv_rhs => rw [← sum_adeleCoords b z]
  simp [dotProduct, k, mul_comm, RingHom.algebraMap_toAlgebra]

theorem isClosedEmbedding_padicIdele : IsClosedEmbedding fun x => (padicIdele j x : GaussianFoundations.Ideles.Class F) :=
  let e := (IsometryEquiv.mk (padicEquiv j).toEquiv (isometry_padicEquiv j)).toHomeomorph
  (isClosedEmbedding_atFin _).comp (Units.mapContinuousMulEquiv ⟨(padicEquiv j).symm.toMulEquiv, e.symm.continuous, e.continuous⟩).toHomeomorph.isClosedEmbedding

end SteinbergRankThree
