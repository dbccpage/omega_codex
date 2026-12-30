import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Forms.FullGroupAction
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Forms.ChamberStabiliser
import Gln.GaussianModel.SteinbergForms.Definite.TestFunctions.NormEnlargement
noncomputable section
namespace SteinbergForms.Definite.Wang.Signs
open GaussianFoundations.Ideles Filter Topology MeasureTheory Crossing Forms Minors
open scoped MatrixGroups
variable [Datum] {U : Wide} {e : LeafGroup → ℝ} {h k : (Full D)ˣ} {N : ℕ}

def conjugation (h : Addrˣ) : LeafGroup ≃ₜ LeafGroup :=
  ⟨⟨LeafGroup.conj h, LeafGroup.conj h⁻¹, fun _ => by simp [← LeafGroup.conj_mul], fun _ => by simp [← LeafGroup.conj_mul]⟩, LeafGroup.continuous_conj _, LeafGroup.continuous_conj _⟩

theorem comp_mem_tame (m : e ∈ tame) {h} (lat : ∀ γ, γ ∈ lattice ↔ LeafGroup.conj h γ ∈ lattice) (a) : (fun u => e (a * LeafGroup.conj h u)) ∈ tame := by
  obtain ⟨⟨c, B, i, l⟩, int, f, K, m, b, near, lim⟩ := m
  let τ := (conjugation h).trans (.mulLeft a)
  have p : MeasurePreserving τ := (measurePreserving_mul_left _ a).comp (LeafGroup.measurePreserving_conj h)
  have eq (f x y) : kernel (f ∘ τ) x y = kernel f (LeafGroup.conj h x) (LeafGroup.conj h y * a⁻¹) :=
    finsum_eq_of_bijective _ ((conjugation h).toEquiv.subtypeEquiv lat).bijective fun γ => congrArg f (show a * LeafGroup.conj h _ = _ * LeafGroup.conj h γ * _ by simp [mul_assoc])
  refine ⟨⟨c.comp τ.continuous, _, p.integrable_comp_of_integrable i, (((τ.continuous.mul_const a⁻¹).tendsto' 1 1 (by simp [τ, conjugation])).eventually l).mono
    fun v l u => by simpa [τ, conjugation, mul_assoc] using l (τ u)⟩, p.integrable_comp_of_integrable int, (f · ∘ τ), fun x => K (LeafGroup.conj h x.1, LeafGroup.conj h x.2 * a⁻¹), ?_,
    fun i => ⟨(b i).1.comp τ.continuous, (b i).2.comp_homeomorph τ⟩, near.congr fun i => (p.integral_comp τ.measurableEmbedding _).symm,
    by simp only [eq]; exact lim.comp fun x : LeafGroup × LeafGroup => (LeafGroup.conj h x.1, LeafGroup.conj h x.2 * a⁻¹)⟩
  exact (Submodule.span_le (p := finiteRank.comap (LinearMap.funLeft ℝ ℝ fun x : LeafGroup × LeafGroup => (LeafGroup.conj h x.1, LeafGroup.conj h x.2 * a⁻¹)))).2
    (Set.range_subset_iff.2 fun w => Submodule.subset_span ⟨(w.1.compContinuous ⟨_, LeafGroup.continuous_conj h⟩, w.2.compContinuous ⟨_, (LeafGroup.continuous_conj h).mul_const a⁻¹⟩), rfl⟩) m

open SteinbergRankThree.Half Lam in
theorem torus_smul {d : Fin n → ℚ_[ℓ]ˣ} (unit : ∀ i, ‖(d i).1‖₊ = 1) {z} (r : z ∈ region (Hs m) 1) : torus d • z ∈ region (Hs m) 1 := by
  have row (i) : ‖z.form (torus d i)‖₊ = ‖z.vec i‖₊ := by simp [Hs.form, Fintype.linearCombination_apply, Matrix.diagonal_apply, nnnorm_smul, unit]
  have one : ‖z.factor (torus d)‖₊ = 1 := (row _).trans (by simp [z.vec_last])
  rw [mem_region_iff_height, Hs.height_le_iff] at r ⊢
  simp only [Hs.nnnorm_vec_smul, Hs.nnnorm_form_smul, one, div_one, row]
  exact ⟨r.1, fun a => le_of_eq_of_le (by simp [Pi.nnnorm_def, Matrix.vecMul_diagonal, unit]) (r.2 _)⟩

theorem exists_sl {K : Type} [CommRing K] {g : GL (Fin n) K} (one : g.det = 1) : ∃ s : SL(n, K), s.toGL = g := ⟨⟨g, congrArg Units.val one⟩, Units.ext rfl⟩

def room : Subgroup (GL (Fin n) ℚ_[ℓ]) := (Hs.normStabiliser (SteinbergRankThree.Half.region (Hs m) 1)).map Matrix.SpecialLinearGroup.toGL

theorem torus_conj {d : Fin n → ℚ_[ℓ]ˣ} (unit : ∀ i, ‖(d i).1‖₊ = 1) {g} : g ∈ room → torus d * g * (torus d)⁻¹ ∈ room := by
  rintro ⟨g, fix, rfl⟩
  obtain ⟨s, e⟩ := exists_sl (g := torus d * g.toGL * (torus d)⁻¹) (by simp)
  refine ⟨s, fun z r => show Lam.spread (s.toGL • z) z = 1 from ?_, e⟩
  have : Lam.spread (g.toGL • _) _ = 1 := fix _ (torus_smul (d := d⁻¹) (by simpa) r)
  rwa [← Lam.spread_smul (γ := torus d), map_inv, smul_inv_smul, ← mul_smul, ← mul_smul, ← e] at this

theorem conj_mem_lattice {d : D'ˣ} (int : ∀ i, unitMat d i ∈ Subgroup.normalizer room) {γ} : γ ∈ lattice → LeafGroup.conj (unitAddr d) γ ∈ lattice := by
  rintro ⟨γ, m, rfl⟩
  refine ⟨MulAut.conjNormal d γ, fun i _ => (Subgroup.mem_map_iff_mem Matrix.SpecialLinearGroup.toGL_injective).1 ?_, congrArg G.toGc (Subtype.ext (by simp))⟩
  rw [Γ.toGL_toSL, MulAut.conjNormal_apply, map_mul, map_mul, map_inv]
  exact (Subgroup.mem_normalizer_iff.1 (int i) _).1 ⟨_, m i trivial, Γ.toGL_toSL ..⟩

theorem exists_normalizer {g : GL (Fin n) ℚ_[ℓ]} (one : ‖g.det.1‖ = 1) : ∃ s : SL(n, ℚ_[ℓ]), ∀ x : SL(n, ℚ_[ℓ]), (x * s⁻¹).toGL ∈ room → x.toGL * g ∈ Subgroup.normalizer room := by
  obtain ⟨c, det, u⟩ : ∃ c, (torus c).det = g.det ∧ ∀ i, ‖(c i).1‖₊ = 1 := by
    generalize g.det = x at one
    exact ⟨Pi.mulSingle 0 x, Units.ext (by simp [← Units.coe_prod]), fun i => NNReal.eq (by by_cases z : i = 0 <;> simp [z, one])⟩
  obtain ⟨s, e⟩ := exists_sl (g := torus c * g⁻¹) (by rw [map_mul, map_inv, det, mul_inv_cancel])
  have : torus c ∈ Subgroup.normalizer room := Subgroup.mem_normalizer_iff.2 fun _ => ⟨torus_conj u, fun m => by simpa [mul_assoc] using torus_conj (d := c⁻¹) (by simpa) m⟩
  refine ⟨s, fun x m => ?_⟩
  have := mul_mem (room.le_normalizer m) this
  rwa [map_mul, map_inv, e, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_right] at this

theorem norm_flip {a : Mat ℚ_[ℓ]} (one : ‖a.det‖ = 1) : ∀ i, ‖(flipMat i a).det‖ = 1 := Fin.forall_fin_two.2
  ⟨by rw [flipMat_zero, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, norm_inv, one, inv_one], by rwa [flipMat_one]⟩

theorem mem_room {s t : LocalSL} (m : t * s⁻¹ ∈ deep) (i) : (t i * (s i)⁻¹).toGL ∈ room := Subgroup.mem_map_of_mem _ (m i trivial)

theorem exists_near (s : LocalSL) : ∃ γ, Γ.toSL γ * s⁻¹ ∈ deep :=
  Γ.denseRange_toSL.exists_mem_open (deep.isOpen.preimage (continuous_mul_const s⁻¹)) ⟨s, by simp⟩

theorem exists_integral {a : F} (unit : ∀ i, ‖embL i a‖ = 1) : ∃ d : D'ˣ, baseReducedNorm d.1 = a ∧ ∀ i, unitMat d i ∈ Subgroup.normalizer room := by
  obtain ⟨d, rfl⟩ := baseReducedNorm_surjective (B := D') a
  obtain ⟨d, rfl⟩ : IsUnit d := Ne.isUnit (by rintro rfl; simpa using unit 0)
  choose s m using fun i => exists_normalizer (g := unitMat d i) (by
    rw [Matrix.GeneralLinearGroup.val_det_apply, val_unitMat, norm_flip]; rw [det_matL, unit])
  obtain ⟨γ, k⟩ := exists_near s
  exact ⟨γ * d, by rw [Units.val_mul, map_mul, Γ.baseReducedNorm_eq_one, one_mul], fun i => by rw [map_mul, Pi.mul_apply, ← Γ.toGL_toSL]; exact m i _ (mem_room k i)⟩

@[simp] theorem val_conj_symm (h) (g : NormOneGroup D FullAdeleRing) : ((G.conj h).symm g).1 = h⁻¹ * g * h := MulAut.conjNormal_symm_apply ..

theorem finite_comp [FiniteDimensional ℂ (image e)] (δ a b) :
    FiniteDimensional ℂ (image fun u => e (Full.toGc a * LeafGroup.conj (Full.toAddr (Alg.unitOf FullAdeleRing δ)) u * Full.toGc b)) := by
  let σ := G.conj (Alg.unitOf FullAdeleRing δ)
  refine Submodule.finiteDimensional_of_le (S₂ := (image e).map (.funLeft ℂ ℂ (σ · * a⁻¹))) (Submodule.span_le.2 ?_)
  rintro _ ⟨φ, c, p, rfl⟩
  refine ⟨_, Submodule.subset_span ⟨fun x => φ (G.conj (Alg.unitOf FullAdeleRing δ)⁻¹ (x * b⁻¹)), by fun_prop,
    fun γ x => .trans (congrArg φ (Subtype.ext (by simp [mul_assoc]))) (p (MulAut.conjNormal δ⁻¹ γ) _), rfl⟩, funext fun x => ?_⟩
  rw [LinearMap.funLeft_apply, ← integral_mul_right_eq_self _ b, ← integral_mul_left_eq_self _ a, ← (G.measurePreserving_conj (Alg.unitOf FullAdeleRing δ)).integral_comp
    (equivOfBijective σ.toMonoidHom (G.continuous_conj continuous_const continuous_id) σ.bijective).toHomeomorph.measurableEmbedding]
  exact integral_congr_ae (.of_forall fun g => congrArg₂ _ (by simp only [map_mul, toGc_conj]) (congrArg φ (by simp [σ, mul_assoc])))

theorem finite_conj (t : IsTest U e) (unit : h ∈ CM.units) (b) : (fun u => e (LeafGroup.conj (Full.toAddr h) u * Full.toGc b)) ∈ tame ∧
    FiniteDimensional ℂ (image fun u => e (LeafGroup.conj (Full.toAddr h) u * Full.toGc b)) := by
  obtain ⟨k, m, x, δ, rfl⟩ : ∃ k ∈ U.group, ∃ (x : NormOneGroup D FullAdeleRing) (δ : Dˣ), k * (x.1 * Alg.unitOf FullAdeleRing δ) = h :=
    let ⟨k, m, e⟩ := U.onto (CM.det h⁻¹); let ⟨δ, x, e⟩ := exists_of_det e
    ⟨k⁻¹, inv_mem m, x⁻¹, δ⁻¹, inv_injective (by simp [← e, mul_assoc])⟩
  obtain ⟨b, rfl⟩ := (G.conj k).surjective b
  have drop (h) : (fun u => e (LeafGroup.conj (Full.toAddr (k * h)) u * Full.toGc (G.conj k b))) = fun u => e (LeafGroup.conj (Full.toAddr h) u * Full.toGc b) := by
    simp only [map_mul Full.toAddr k, LeafGroup.conj_mul, toGc_conj, ← map_mul (LeafGroup.conj (Full.toAddr k)), t.keeps _ m]
  rw [drop]
  constructor
  · rw [mul_mem_cancel_left (U.le_units m), mul_mem_cancel_left (Model.mem_units x)] at unit
    obtain ⟨d, norm, int⟩ := exists_integral (a := baseReducedNorm δ.1) fun i => by rw [norm_embL]; simpa using unit _ (mem_primesOverEll.2 (Hasse.ell_mem_lam i))
    obtain ⟨y, eq⟩ : ∃ y : G, y.1 * unitAddr d = Full.toAddr (x * Alg.unitOf FullAdeleRing δ) := ⟨⟨_, (MonoidHom.div_mem_ker_iff _).2 (Units.ext (by simp [Full.toAddr, norm]))⟩, div_mul_cancel ..⟩
    have := mul_mem_tame (comp_mem_tame ⟨t.1, t.isFinite⟩ (h := unitAddr d) (fun _ => ⟨conj_mem_lattice int,
      fun m => by simpa [← LeafGroup.conj_mul] using conj_mem_lattice (d := d⁻¹) (by simpa using int) m⟩) (G.toGc y)) (LeafGroup.conj (unitAddr d)⁻¹ ((G.toGc y)⁻¹ * Full.toGc b))
    simp only [map_mul, ← LeafGroup.conj_mul, mul_inv_cancel, LeafGroup.conj_one] at this
    simpa only [← eq, LeafGroup.conj_mul, LeafGroup.conj_val, mul_assoc] using this
  · have := t.finite
    have eq (u) : LeafGroup.conj (Full.toAddr (x.1 * Alg.unitOf FullAdeleRing δ)) u * Full.toGc b = Full.toGc x * LeafGroup.conj (Full.toAddr (Alg.unitOf FullAdeleRing δ)) u * Full.toGc (x⁻¹ * b) := by
      simp [LeafGroup.conj_mul, LeafGroup.conj_val, mul_assoc]
    rw [funext fun u => congrArg e (eq u)]; exact finite_comp ..

theorem steady_le {M} (d : N ∣ M) : steady M ≤ steady N := fun _ ⟨u, z, k, m, e⟩ => ⟨u, z, k, level_le d m, e⟩

def deeply : Filter (Full D)ˣ := ⨅ N ≠ 0, 𝓟 (steady N)

theorem deeply_iff {p : (Full D)ˣ → Prop} : (∀ᶠ h in deeply, p h) ↔ ∃ N ≠ 0, ∀ ⦃h⦄, h ∈ steady N → p h :=
  (hasBasis_biInf_principal' (p := (· ≠ 0)) (s := fun N => (steady N : Set (Full D)ˣ))
    (fun _ a _ b => ⟨_, mul_ne_zero a b, steady_le (dvd_mul_right ..), steady_le (dvd_mul_left ..)⟩) ⟨1, one_ne_zero⟩).eventually_iff

theorem deeply_steady (pos : N ≠ 0) : ∀ᶠ h in deeply, h ∈ steady N := deeply_iff.2 ⟨N, pos, fun _ => id⟩

theorem realMat_level (m : k ∈ Adelic.level D ∅ N) : realMat k.1 = 1 := by simpa [sub_eq_zero] using realMat_eq_zero.2 m.1.1

theorem deeply_of {p : (Full D)ˣ → Prop} (near : ∀ᶠ k in 𝓝 (1 : (Full D)ˣ), realMat k.1 = 1 → ∀ z, central z * k ∈ CM.units → p (central z * k)) : ∀ᶠ h in deeply, p h :=
  deeply_iff.2 <| (exists_level_subset near).imp fun _ => .imp_right fun sub _ ⟨u, z, _, m, e⟩ => e ▸ sub m (realMat_level m) z (e ▸ u)

theorem level_of {p : (Full D)ˣ → Prop} (d : ∀ᶠ h in deeply, p h) : ∃ N ≠ 0, ∀ ⦃h⦄, h ∈ Adelic.level D ∅ N → p h :=
  let ⟨_, a, le⟩ := deeply_iff.1 d; let ⟨_, b, sub⟩ := exists_level_subset units_mem_nhds
  ⟨_, mul_ne_zero a b, fun k m => le ⟨sub (level_le (dvd_mul_left ..) m), 1, k, level_le (dvd_mul_right ..) m, by simp⟩⟩

theorem central_of {p : (Full D)ˣ → Prop} (d : ∀ᶠ h in deeply, p h) {z} (u : central z ∈ CM.units) : p (central z) :=
  let ⟨_, _, le⟩ := deeply_iff.1 d; le ⟨u, z, 1, one_mem _, mul_one _⟩

theorem mem_units_of_reducedNorm_eq (u : h ∈ CM.units) (e : unitReducedNorm k = unitReducedNorm h) : k ∈ CM.units := fun v m => e ▸ u v m

theorem tendsto_conj (h) : Tendsto (h * · * h⁻¹) deeply deeply := tendsto_iInf.2 fun N => tendsto_iInf.2 fun pos => tendsto_principal.2 <| deeply_of <|
  (((show Continuous (h * · * h⁻¹) by fun_prop).tendsto' 1 1 (by simp)).eventually (Tests.eventually_mem_level pos)).mono fun k m one z u =>
    ⟨mem_units_of_reducedNorm_eq u (by simp), z, _, m (by rw [Units.val_mul, Units.val_mul, map_mul, map_mul, one, mul_one, ← map_mul]; simp),
      by simp only [mul_assoc, (commute_central z h).left_comm]⟩

theorem exists_period (t : IsTest U e) : ∃ N ≠ 0, ∀ k ∈ Adelic.level D ∅ N, ∀ z a, algebraMap F FullAdeleRing (a ^ n) = reducedNorm₂ (central z * k).1 →
    ∃ b : Fˣ, Period e (central (b.map (algebraMap F FullAdeleRing).toMonoidHom) * (central z * k)) := by
  obtain ⟨C, c, all⟩ := GaussianFoundations.Ideles.exists_compact (K := F)
  let π := Units.map (Away.proj (K := F) ∅).toMonoidHom
  let ι := Units.map (algebraMap F FullAdeleRing).toMonoidHom
  have near : ∀ᶠ k in 𝓝 1, ∀ z ∈ π '' C, k ∈ Adelic.level D ∅ 1 → ∀ a, algebraMap F FullAdeleRing (a ^ n) = reducedNorm₂ (central z * k).1 → ∃ b, Period e (central (ι b * z) * k) := by
    refine (c.image (Units.continuous_map Away.continuous_proj)).eventually_forall_of_forall_eventually fun y _ => ?_
    have c (y : FullAdeleRingˣ) : Continuous fun x : (Full D)ˣ × FullAdeleRingˣ => central (y * x.2) * x.1 := by fun_prop
    filter_upwards [((c 1).tendsto' (1, y) _ (by simp)).eventually (eventually_unitReducedNorm_eq (central y)), ((c y⁻¹).tendsto' (1, y) _ (by simp)).eventually (eventually_period t)]
    rintro ⟨k, z⟩ same period m a eq
    simp only [one_mul] at same period m eq ⊢
    replace same := same _ eq
    rw [← val_unitNrd, same, val_unitNrd, val_central, reducedNorm_algebraMap₅] at eq
    obtain ⟨b, rfl⟩ : IsUnit a := Ne.isUnit (by rintro rfl; exact (y ^ n).ne_zero (by simpa using eq.symm))
    replace eq : ι b ^ n = y ^ n := Units.ext (by simpa [ι] using eq)
    have one : central (ι b⁻¹ * y) ∈ NormOneGroup D FullAdeleRing := mem_G.2 (by
      rw [val_central, reducedNorm_algebraMap₅, ← Units.val_pow_eq_pow_val, mul_pow, map_inv, inv_pow, eq, inv_mul_cancel]; rfl)
    have := Period.mul ⟨one, fun u => t.central u ⟨fun w x => by simp only [val_central, Split.mat_algebraMap, Algebra.commute_algebraMap_right],
      fun v _ x => by simp only [val_central, Addr.fin_algebraMap, Algebra.commute_algebraMap_right]⟩⟩
      (period _ k m rfl (by rw [NormOneGroup, MonoidHom.mem_ker, map_mul central, mul_assoc, map_mul, same]; simp))
    exact ⟨b⁻¹, by simpa [mul_assoc] using this⟩
  refine (exists_level_subset near).imp fun N => .imp_right fun sub k m z a eq => ?_
  obtain ⟨δ, g, o⟩ := mem_Gt.1 (mem_tilde_iff_nrd.2 ⟨_, eq.symm⟩)
  obtain ⟨b, mem⟩ := all (Away.idele z) ((pow_eq_one_iff_of_nonneg (inorm_pos _).le n_ne_zero).1 (by
    simpa [modulus_level m, modulus_central_eq] using congrArg modulus o.symm))
  obtain ⟨c, p⟩ := sub m (ι b * z) ⟨_, mem, by
    rw [map_mul, mul_comm]; exact congrArg₂ _ (Units.ext rfl) (Units.ext (by simp [π, Away.val_idele, FullAdeleRing.idem]))⟩ (level_le (one_dvd N) m) (b * a) (by
    rw [mul_pow, map_mul, eq]; simp [ι, mul_assoc])
  exact ⟨c * b, by simpa only [map_mul, mul_assoc] using p⟩

theorem scalar_central (z) : Full.Scalar (central z) := ⟨fun w x => by simp only [val_central, Split.mat_algebraMap, Algebra.commute_algebraMap_right],
  fun v _ x => by simp only [val_central, Addr.fin_algebraMap, Algebra.commute_algebraMap_right]⟩

variable (e h) in
def Keeps : Prop := (∀ u, e (LeafGroup.conj (Full.toAddr h) u) = e u) ∧ ∀ g : NormOneGroup D FullAdeleRing, g.1 = h → ∀ u, e (u * Full.toGc g) = e u

theorem deeply_keeps (t : IsTest U e) : ∀ᶠ h in deeply, Keeps e h := by
  obtain ⟨N, pos, all⟩ := exists_period t
  filter_upwards [deeply_iff.2 U.level, deeply_steady pos]
  rintro _ u ⟨-, z, k, m, rfl⟩
  refine ⟨(t.keeps · u), fun g eq => ?_⟩
  obtain ⟨b, one, p⟩ := eq ▸ all k m z 1 (by rw [← eq, G.reducedNorm₂, one_pow, map_one])
  generalize b.map (algebraMap F FullAdeleRing).toMonoidHom = y at one p
  refine fun u => .trans (.symm ?_) (p u)
  rw [← t.central (g := ⟨_, (mul_mem_cancel_right g.2).1 one⟩) (u * Full.toGc g) (scalar_central y), mul_assoc, ← map_mul]
  exact congrArg (fun g => e (u * Full.toGc g)) (Subtype.ext (commute_central y g.1))

end SteinbergForms.Definite.Wang.Signs
