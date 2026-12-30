import Gln.Reciprocity.FontaineMazur.Automorphy.Defs
import Gln.Reciprocity.FontaineMazur.Automorphy.Poles.Units

noncomputable section

open NumberField IsDedekindDomain Filter Topology Matrix

namespace FontaineMazurTheory.Automorphy.Poles

variable (K : Type) [Field K] [NumberField K] {n : ℕ}

def unitaryTwistFunctions : Submonoid (Place K → ℂ) where
  carrier := {χ | (∀ v, ‖χ v‖ = 1) ∧ ∀ n (τ : Place K → Fin n → ℂ), IsCuspidal τ → IsCuspidal fun v i => χ v * τ v i}
  one_mem' := by simp
  mul_mem' h k := ⟨by simp [h.1, k.1], fun n τ c => by simpa [mul_assoc] using h.2 n _ (k.2 n τ c)⟩

abbrev principal : Kˣ →* (RamanujanSelberg.Ad K)ˣ := Units.map (algebraMap K (RamanujanSelberg.Ad K))

variable {K}

theorem mem_unitaryTwistFunctions (ω : (RamanujanSelberg.Ad K)ˣ →* Circle) (cont : Continuous ω) (triv : ∀ x, ω (principal K x) = 1) (χ : Place K → Circle)
    (loc : ∀ v n (g : GL (Fin n) _), ω (RamanujanSelberg.finitePlaceEmbedding v g).det = χ v ^ (-WithZero.log (Valued.v g.val.det))) :
    (fun v => (χ v : ℂ)) ∈ unitaryTwistFunctions K := by
  refine ⟨fun v => Circle.norm_coe _, fun n τ ⟨φ, hφ, sat⟩ => ⟨fun g => ω g.det * φ g, ?_, sat.mono fun v ⟨_, sph, eig⟩ => ?_⟩⟩
  · refine ⟨(continuous_subtype_val.comp (cont.comp GeneralLinearGroup.continuous_det)).mul hφ.cont, fun γ g => ?_,
      fun z => ?_, by simpa [Circle.norm_coe] using hφ.bdd, fun i h₁ h₂ μ _ D hD g => ?_, fun h => hφ.ne (funext fun g => by simpa using congrFun h g)⟩
    · rw [hφ.inv, map_mul, map_mul, GeneralLinearGroup.map_det, triv, one_mul]
    · obtain ⟨c, hc⟩ := hφ.cen z
      exact ⟨ω (RamanujanSelberg.blockScalarDiagonal n z : RamanujanSelberg.G K n).det * c, fun g => by simp only [hc, map_mul, Circle.coe_mul]; ring⟩
    · have (x : RamanujanSelberg.Blk n i → RamanujanSelberg.Ad K) : (RamanujanSelberg.uni x).det = 1 := Units.ext (by
        have zero (a b : Fin n) (h : b ≤ a) : RamanujanSelberg.blk x a b = 0 := dif_neg (by omega)
        change (1 + RamanujanSelberg.blk x).det = 1
        rw [det_of_upperTriangular fun a b (h : b < a) => by simp [zero a b h.le, h.ne']]
        simp [zero])
      simp only [map_mul, this, one_mul, MeasureTheory.integral_const_mul, hφ.cusp i h₁ h₂ μ D hD, mul_zero]
  have unit (k : RamanujanSelberg.KO v n) : ω (RamanujanSelberg.finitePlaceEmbedding v k.1).det = 1 := by
    obtain ⟨_, k, rfl⟩ := k
    have : Valued.v (GeneralLinearGroup.map (v.adicCompletionIntegers K).subtype k).val.det = 1 :=
      (congrArg _ (RingHom.map_det ..).symm).trans
        (HeightOneSpectrum.adicCompletionIntegers.isUnit_iff_valued_eq_one.1 k.det.isUnit)
    rw [loc, this]; simp
  refine ⟨by simp, fun k hk g => by simp only [map_mul, unit ⟨k, hk⟩, sph k hk, mul_one], fun ϖ hϖ i hi g => ?_⟩
  have orbit (h) (mem : h ∈ MulAction.orbit (RamanujanSelberg.KO v n) ((RamanujanSelberg.blockScalarDiagonal i ϖ : GL (Fin n) _) : _ ⧸ RamanujanSelberg.KO v n)) :
      ω (RamanujanSelberg.finitePlaceEmbedding v h.out).det = χ v ^ i := by
    obtain ⟨k, rfl⟩ := mem
    obtain ⟨k', eq⟩ := QuotientGroup.mk_out_eq_mul (RamanujanSelberg.KO v n) (k.1 * RamanujanSelberg.blockScalarDiagonal i ϖ)
    refine (congrArg (fun g => ω (RamanujanSelberg.finitePlaceEmbedding v g).det) eq).trans ?_
    simp only [map_mul, unit, one_mul, mul_one]
    rw [loc, show (RamanujanSelberg.blockScalarDiagonal i ϖ : GL (Fin n) _).val.det = ϖ.val ^ i by
      simp [RamanujanSelberg.blockScalarDiagonal, Finset.prod_ite, Fin.card_filter_val_lt, hi], map_pow, hϖ]
    simp
  have scale := Multiset.pow_smul_esymm (χ v : ℂ) i (Finset.univ.val.map (τ v))
  simp only [Multiset.map_map, smul_eq_mul, Function.comp_def] at scale
  trans ω g.det * χ v ^ i * RamanujanSelberg.hecke v (RamanujanSelberg.blockScalarDiagonal i ϖ) φ g
  · rw [RamanujanSelberg.hecke, RamanujanSelberg.hecke, mul_finsum_mem]
    exact finsum_mem_congr rfl fun h mem => by simp only [map_mul, orbit h mem, Circle.coe_mul, Circle.coe_pow]
  · rw [eig ϖ hϖ i hi, ← scale]; ring

private def finitePart (v : Place K) : RamanujanSelberg.Ad K →+* v.adicCompletion K := (AutomorphicRepresentationsGL.ev v).comp (RingHom.snd _ _)

private def infinitePart (w : InfinitePlace K) : RamanujanSelberg.Ad K →+* ℂ :=
  (InfinitePlace.Completion.extensionEmbedding w).comp ((Pi.evalRingHom _ w).comp (RingHom.fst (InfiniteAdeleRing K) _))

private theorem map_det_emb {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (ι : A →ₙ+* B) (f : B →+* C) (g : GL (Fin n) A)
    (k : A → C) (h : ∀ x, f (ι x) = k x) : f (RamanujanSelberg.emb ι g).det = (1 + (g.val - 1).map k).det := by
  change f (1 + (g.val - 1).map ι).det = _
  rw [f.map_det, map_add, map_one, ← funext h]; rfl

private theorem det_one_add {A C : Type} [CommRing C] (x : Matrix (Fin n) (Fin n) A) : (1 + x.map fun _ => (0 : C)).det = 1 :=
  (congrArg det (add_zero 1)).trans det_one

private theorem exists_divisor : ∃ d : (RamanujanSelberg.Ad K)ˣ → Place K →₀ ℤ, (∀ x y, d (x * y) = d x + d y) ∧ (∀ᶠ x in 𝓝 1, d x = 0) ∧
    (∀ x v, v.valuation K x.val = WithZero.exp (-d (principal K x) v)) ∧
    ∀ v n (g : GL (Fin n) _), d (RamanujanSelberg.finitePlaceEmbedding v g).det = .single v (-WithZero.log (Valued.v g.val.det)) := by
  classical
  have ne (v : Place K) (x : (RamanujanSelberg.Ad K)ˣ) : Valued.v (finitePart v x) ≠ 0 := ((x.isUnit.map (finitePart v)).map Valued.v).ne_zero
  have zero (v : Place K) (x : (RamanujanSelberg.Ad K)ˣ) (h : Valued.v (finitePart v x) ≤ 1) (h' : Valued.v (finitePart v (x⁻¹).val) ≤ 1) :
      -WithZero.log (Valued.v (finitePart v x)) = 0 := by
    rw [eq_one_of_one_le_mul_left h h' (by rw [← map_mul, ← map_mul, x.mul_inv, map_one, map_one])]; rfl
  obtain ⟨d, hd⟩ : ∃ d : (RamanujanSelberg.Ad K)ˣ → Place K →₀ ℤ, ∀ x v, d x v = -WithZero.log (Valued.v (finitePart v x)) :=
    ⟨fun x => .ofSupportFinite _ (eventually_cofinite.1 ((x.val.2.2.and (x⁻¹).val.2.2).mono fun v h => zero v x h.1 h.2)),
      fun _ _ => rfl⟩
  refine ⟨d, fun x y => Finsupp.ext fun v => ?_, ?_, fun x v => ?_, fun v n g => Finsupp.ext fun w => ?_⟩
  · simp only [Finsupp.add_apply, hd, Units.val_mul, map_mul, WithZero.log_mul (ne v x) (ne v y), neg_add]
  · have o : IsOpen {x : RamanujanSelberg.Ad K | ∀ v, Valued.v (finitePart v x) ≤ 1} :=
      (RestrictedProduct.isOpen_forall_mem fun v : Place K => Valued.isOpen_valuationSubring (v.adicCompletion K)).preimage
        (continuous_snd (X := InfiniteAdeleRing K))
    filter_upwards [(o.preimage Units.continuous_val).mem_nhds (by simp), (o.preimage Units.continuous_coe_inv).mem_nhds (by simp)]
      with x h h' using Finsupp.ext fun v => (hd x v).trans (zero v x (h v) (h' v))
  · rw [hd, neg_neg, WithZero.exp_log (ne _ _)]
    exact (v.valuedAdicCompletion_eq_valuation' x.val).symm
  · rcases eq_or_ne w v with rfl | h
    · rw [hd, RamanujanSelberg.finitePlaceEmbedding, map_det_emb _ _ g id 
        (by exact RestrictedProduct.single_eq_same (fun u : Place K => u.adicCompletionIntegers K) w)]; simp
    · rw [hd, RamanujanSelberg.finitePlaceEmbedding, map_det_emb _ _ g (fun _ => 0) 
        (by exact fun x => RestrictedProduct.single_eq_of_ne (fun u : Place K => u.adicCompletionIntegers K) x h), det_one_add]
      simp [h]

variable (K) in
theorem exists_characters : ∃ (J : Type) (_ : Finite J) (χ : J → Place K → ℂ), (∀ j, χ j ∈ unitaryTwistFunctions K) ∧
    ∀ v w, v ≠ w → ∀ e > 0, ∀ e' : ℕ, ∃ j, χ j v ^ e ≠ χ j w ^ e' := by
  obtain ⟨J, fin, c, cont, triv, sep⟩ := exists_infinity_types K
  obtain ⟨d, mul, near, val, loc⟩ := exists_divisor (K := K)
  choose gen self other using exists_generator (K := K)
  let γ : (RamanujanSelberg.Ad K)ˣ →* Kˣ := .mk' (fun x => (d x).prod (gen · ^ ·)) fun x y => by
    rw [mul, Finsupp.prod_add_index' (by simp) (by simp [_root_.zpow_add])]
  let arch : (RamanujanSelberg.Ad K)ˣ →* InfinitePlace K → ℂˣ := MonoidHom.pi fun w => Units.map (infinitePart w).toMonoidHom
  have c₁ : Continuous arch := continuous_pi fun w => Continuous.units_map _
    ((InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp ((continuous_apply w).comp continuous_fst))
  have c₂ : Continuous ((embeddings K).comp γ) := continuous_of_continuousAt_one _
    (EventuallyEq.continuousAt (y := 1) (near.mono fun x h => by simp [γ, h]))
  refine ⟨J, fin, fun j v => c j (embeddings K (gen v)), fun j => mem_unitaryTwistFunctions
    ((c j).comp ((embeddings K).comp γ / arch ^ classNumber K)) ((cont j).comp (c₂.div' (c₁.pow _))) (fun x => ?_) _
    fun v n g => ?_, fun v w ne e he e' => ?_⟩
  · have h : arch (principal K x) = embeddings K x := funext fun w => Units.ext
      (InfinitePlace.Completion.extensionEmbedding_coe w _)
    obtain ⟨u, hu⟩ := (exists_ofUnit_iff (γ (principal K x) / x ^ classNumber K)).2 fun v => by
      have : v.valuation K (γ (principal K x)) = v.valuation K (gen v) ^ d (principal K x) v := by
        simp only [γ, MonoidHom.mk'_apply, Finsupp.prod, Units.coe_prod, map_prod, Units.val_zpow_eq_zpow_val, map_zpow₀]
        exact Finset.prod_eq_single v (fun w _ h => by rw [other w v h.symm, _root_.one_zpow])
          fun h => by rw [Finsupp.notMem_support_iff.1 h, zpow_zero]
      rw [Units.val_div_eq_div_val, map_div₀, this, self, Units.val_pow_eq_pow_val, map_pow, val x, ← WithZero.exp_zsmul,
        ← WithZero.exp_nsmul, ← WithZero.exp_sub, WithZero.exp_eq_one]
      simp [mul_comm]
    rw [← triv j u, ← hu, map_div, map_pow, ← h]; rfl
  · have h : arch (RamanujanSelberg.finitePlaceEmbedding v g).det = 1 := funext fun w => Units.ext <|
      (map_det_emb _ (infinitePart w) g (fun _ => 0) fun _ => map_zero (InfinitePlace.Completion.extensionEmbedding w)).trans
        (det_one_add _)
    have k : γ (RamanujanSelberg.finitePlaceEmbedding v g).det = gen v ^ (-WithZero.log (Valued.v g.val.det)) := by
      simp only [γ, MonoidHom.mk'_apply, loc]; exact Finsupp.prod_single_index (zpow_zero _)
    simp only [MonoidHom.comp_apply, MonoidHom.div_apply, MonoidHom.pow_apply, h, k, one_pow, div_one, map_zpow]
  · by_contra! h
    obtain ⟨m, hm, unit⟩ := sep (gen v ^ e / gen w ^ e') fun j => by
      simp only [map_div, map_pow, div_eq_one]; exact Circle.ext (by simpa using h j)
    simpa [self, other w v ne, hm.ne', he.ne', classNumber_ne_zero] using congrArg WithZero.log ((exists_ofUnit_iff _).1 unit v)

end FontaineMazurTheory.Automorphy.Poles
