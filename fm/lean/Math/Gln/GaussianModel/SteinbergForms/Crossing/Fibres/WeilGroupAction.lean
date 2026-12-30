import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.CentralTranslates
import Gln.GaussianModel.SteinbergForms.Model.Defs
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.RamifiedAbsoluteValue

noncomputable section
namespace SteinbergForms.Legs.Central
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Filter Topology CM Polynomial
open GaussianFoundations.Ideles (Idele pnorm primeClass primeIdele realIdele ev)
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {K : Type} [Field K] [NumberField K] {f : K →+* F} {ε : ℝ}

theorem irreducible_param : Irreducible (X ^ n - Polynomial.C (algebraMap F M (Cyclic.param D))) := by
  have ne := X_pow_sub_C_ne_zero (NeZero.pos n) (algebraMap F M (Cyclic.param D))
  obtain ⟨g, irr, dvd⟩ := WfDvdMonoid.exists_irreducible_factor (not_isUnit_of_natDegree_pos _ (by rw [natDegree_X_pow_sub_C]; exact NeZero.pos n)) ne
  have := Fact.mk irr
  refine (associated_of_dvd_of_natDegree_le dvd ne ?_).irreducible irr
  have e := congr(Algebra.norm M $(sub_eq_zero.1 ((map_sub ..).symm.trans (AdjoinRoot.mk_eq_zero.2 dvd))))
  rw [_root_.map_pow, _root_.map_pow, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, Algebra.norm_algebraMap, (AdjoinRoot.powerBasis irr.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim] at e
  generalize Algebra.norm M (AdjoinRoot.mk g X) = y at e
  have a : ‖algebraMap F ((lam 0).adicCompletion F) (Cyclic.param D)‖ = ℓ := (norm_embL ..).symm.trans norm_param_zero
  obtain ⟨k, h⟩ := Ramified.exists_zpow (B := D) (v := lam 0) (.of (.inl a)) (c := y) (by rintro rfl; simpa [Cyclic.param_ne_zero] using e.symm)
  replace e := congr(absReducedNorm (lam 0) (ofM $e : D))
  simp only [_root_.map_pow, h, AlgHom.commutes, absReducedNorm_algebraMap, Inert.abv_apply, a] at e
  rw [pow_right_comm _ n, pow_left_inj₀ (by positivity) (by positivity) (NeZero.ne n), ← zpow_natCast, zpow_right_inj₀ (one_pos.trans SteinbergRankThree.Bop.one_lt) SteinbergRankThree.Bop.one_lt.ne'] at e
  rw [natDegree_X_pow_sub_C]
  exact Nat.le_of_dvd irr.natDegree_pos (Int.natCast_dvd_natCast.1 (e ▸ dvd_mul_left ..))

omit [C.Large] in
theorem exists_factors {γ} (h : γ ∈ (C.W.artin baseFieldEmbedding₂).group) :
    ∃ (x : CM.Special) (u : _), C.Z.pos u = 0 ∧ u ∈ (C.W.artin Special.std.emb).group ∧ u⁻¹ * γ ∈ (C.W.artin x.emb).group := by
  let := (Abelian.embeddingQbar place).toAlgebra
  have : Algebra.IsAlgebraic M Qbar := .tower_top (K := ℚ) M
  have : IsAlgClosure M Qbar := ⟨inferInstance, inferInstance⟩
  obtain ⟨α, root⟩ := IsAlgClosed.exists_pow_nat_eq (baseFieldEmbedding₂ (Cyclic.param D)) (NeZero.pos n)
  rw [C.W.mem_group] at h
  have min {α : Qbar} (e : α ^ n = baseFieldEmbedding₂ (Cyclic.param D)) := minpoly.eq_of_irreducible_of_monic (x := α) irreducible_param (by simp [e, sub_eq_zero]; rfl)
    (monic_X_pow_sub_C _ (NeZero.ne n))
  obtain ⟨σ, e⟩ := (Normal.minpoly_eq_iff_mem_orbit Qbar).1 ((min (α := C.W.gal γ α) (by rw [← _root_.map_pow, root, h])).symm.trans (min root))
  obtain ⟨u, eq⟩ := C.W.surjective (σ.restrictScalars ℚ)
  have : Fact (Irreducible (X ^ n - Polynomial.C (Cyclic.param D))) :=
    ⟨(monic_X_pow_sub_C _ (NeZero.ne n)).irreducible_of_irreducible_map (algebraMap F M) _ (by simpa using irreducible_param)⟩
  let b := AdjoinRoot.powerBasis this.out.ne_zero
  have := b.finite
  have := NumberField.of_module_finite F (AdjoinRoot (X ^ n - Polynomial.C (Cyclic.param D)))
  have dim := b.finrank.trans natDegree_X_pow_sub_C
  let i : AdjoinRoot (X ^ n - Polynomial.C (Cyclic.param D)) →ₐ[F] D := Ideal.Quotient.liftₐ _ (aeval (Cyclic.gen : D)) fun _ m => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 m; simp [Cyclic.gen_pow]
  let j := AdjoinRoot.lift (f := X ^ n - Polynomial.C (Cyclic.param D)) baseFieldEmbedding₂ α (by simp [root, eval₂_pow])
  obtain ⟨B, k⟩ := Special.exists_frame dim i (i := j) (AdjoinRoot.lift_comp_of _)
  refine ⟨⟨_, dim, i, j, B, (k · |>.1), (k · |>.2)⟩, C.Z.phase u, by simp, C.W.mem_group.2 fun a => by simp [C.Z.phase_apply, eq]; exact σ.commutes a, C.W.mem_group.2 fun a => ?_⟩
  have : (C.W.gal γ : Qbar →+* Qbar).comp j = (σ : Qbar →+* Qbar).comp j :=
    AdjoinRoot.ringHom_ext (RingHom.ext fun a => by simp [j, h]; exact (σ.commutes (algebraMap F M a)).symm) (by simpa [j] using e.symm)
  simpa [C.Z.phase_apply, eq, AlgEquiv.symm_apply_eq] using congr($this a)

omit [C.Large] in
theorem fixes_base {x : CM.Special} {γ} (h : γ ∈ (C.W.artin x.emb).group) (a) : C.W.gal γ (baseFieldEmbedding₂ a) = baseFieldEmbedding₂ a := by
  rw [← Heights.emb_algebraMap x]; exact C.W.mem_group.1 h _

namespace IsQuad
variable (q : IsQuad f) (T : C.Test) (x : CM.Special)
include q

theorem count_step {g} (l : ∀ b, 1 ≤ modulus (g * (T.label b).1)) {Y : Fin T.m → O.L.Sub Unit} (y : ∀ j, C.N.field (Y j)) (e : 0 < ε) : ∀ᶠ t in twisted C,
    pnorm (t.P.under x.emb) = t.P.p → pnorm (t.P.under (baseFieldEmbedding₂.comp f)) = t.P.p →
      (testConfiguration ∅ (step f (t.P.under (baseFieldEmbedding₂.comp f)) * g) x.frame T 1 (Real.log t.P.p)).count (C.N.act t.u <| Y ·) ≤ (testConfiguration ∅ g x.frame T 1 0).count Y + ε := by
  have r : Precedes O.W (testConfiguration ∅ g x.frame T) (fun v γ t => testConfiguration ∅ (step f v * g) x.frame T (γ * 1) (Real.log (pnorm v) + t)) fun P v =>
      P.under (baseFieldEmbedding₂.comp f) = v ∧ pnorm v = P.p ∧ pnorm (P.under x.emb) = P.p := by
    unfold testConfiguration; simp only [T.config_eq, mul_assoc, mul_one, add_comm (Real.log _), ← add_assoc]
    exact (Reduces.tensor (fun b => (q.precedes O.W _ x (T.degree_pos b) (l b)).translate (T.label b).2) fun _ _ _ _ r => r.2.1 ▸ Real.exp_pos _).comap _
  have pt (g) := isPoint_testConfiguration (s := ∅) (g := g) (B := x.frame) T (.inl rfl) (by simp)
  obtain ⟨S, s, o⟩ := HasLim.exists_on Y
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt e (T.m + 1)
  filter_upwards [r.count_le (pt g) y s p, eventually_all.2 fun j => Twist.crossing (y j) p] with t k c one deg
  have := k _ ⟨rfl, deg, one⟩ ((pt _).translate _ _) (C.N.act t.u <| Y ·) (fun j => C.N.act.mem _ (y j)) fun j => C.N.act.on _ (y j) (o j)
  grw [Finset.sum_le_sum (g := fun _ => δ) fun j _ => by rw [← C.N.act.mul_apply _ _ (y j)]; exact c j] at this
  simp [deg] at this; linarith

variable {γ : C.Z} {v : Idele K} (zero : C.Z.pos γ = 0) (mem : γ ∈ (C.W.artin x.emb).group) (rel : (γ, (v : Ideles.Class K)) ∈ (C.W.artin (baseFieldEmbedding₂.comp f)).rel)
include zero mem rel

theorem count_conj {g} (l : ∀ b, 1 ≤ modulus (g * (T.label b).1)) {Y : Fin T.m → O.L.Sub Unit} (y : ∀ j, C.N.field (Y j)) :
    (T.config (far O.W ((cent f v)⁻¹ * g) x.frame)).count (C.N.act γ <| Y ·) ≤ (T.config (far O.W g x.frame)).count Y := le_of_forall_pos_le_add fun ε e => by
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt e (T.m + T.n + 1)
  have near := eventually_all.2 fun b => ((by fun_prop : Continuous fun u : Idele K =>
    ((cent f (u * realIdele K (-Ideles.pos (u : Ideles.Class K))))⁻¹, Ideles.pos (u : Ideles.Class K))).tendsto' 1 (1, 0) (by simp)).eventually
      (family_near O.W (T.degree_pos b) (fun a => (T.site a, T.order a)) ∅ p)
  obtain ⟨V, a, cls⟩ := exists_class_near (C := C) (baseFieldEmbedding₂.comp f) (QuotientGroup.isOpenMap_coe.image_mem_nhds near)
  obtain ⟨V', b, one⟩ := exists_class_near (C := C) x.emb univ_mem
  have away : Tendsto (γ * C.Z.real ·) atTop (remote C.Z) := by simpa [Function.comp_def] using (tendsto_mul_remote γ 1).comp (tendsto_real_remote C.Z)
  obtain ⟨s, real, t, ⟨h, cls, one⟩, a, b, c⟩ := (((C.tendsto_real_ends (baseFieldEmbedding₂.comp f)).eventually (mem_ends _)).and (away.eventually (dense_twisted
    ((q.count_step T x l y p).and (cls.and one)) (inter_mem a (inter_mem b (eventually_all.2 fun j => Metric.tendsto_nhds.1 (C.N.act.tendsto_one (y j)) δ p)))))).exists
  obtain ⟨_, r⟩ := (SteinbergRankThree.Artin.mem_group _).1 (mul_mem mem (C.real_mem_group _ s))
  obtain ⟨deg, u, near, eq⟩ := cls (γ * C.Z.real s) (v * Ideles.real K s) (mul_mem rel real) a
  replace h := h (one _ _ r b).1 deg
  clear cls
  generalize t.P.under (baseFieldEmbedding₂.comp f) = 𝔭 at h deg eq
  have pos : Ideles.pos (u : Ideles.Class K) = s - Real.log t.P.p := by simp [eq, ← (C.W.artin _).pos_eq rel, zero, deg, div_eq_mul_inv, sub_eq_add_neg]
  obtain ⟨d, hd⟩ : u⁻¹ * (v * realIdele K s / primeIdele 𝔭) ∈ (Ideles.diag (K := K)).range := QuotientGroup.eq.1 eq
  have key : step f 𝔭 * (cent f (u * realIdele K (-Ideles.pos (u : Ideles.Class K))))⁻¹ = (cent f v)⁻¹ * cent f (Ideles.diag d) := by
    rw [step, ← map_inv, ← map_inv, ← _root_.map_mul, ← _root_.map_mul, hd, pos, deg, ← add_sub_cancel s (Real.log _), Ideles.realIdele_add]
    congr 1; simp only [add_sub_cancel, neg_sub]; apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_inv, ofMul_div]; abel
  rw [← (isPoint_testConfiguration T (.inl rfl) (by simp)).count_act (fun j => C.N.act.mem _ (y j)) _ _ (C.Z.real (-s)), testConfiguration_one] at h
  have below : (T.config (far O.W ((cent f v)⁻¹ * g) x.frame)).Below (testConfiguration ∅ (step f 𝔭 * g) x.frame T 1 (Real.log t.P.p + -s)) (∑ _ : Fin T.n, (0 + δ)) := by
    rw [testConfiguration, T.config_eq, T.config_eq]
    refine .comap (.tensor fun b => ?_) _
    have := near b (by simp) (step f 𝔭 * g * (T.label b).1) (by simp) x.frame 1 ((T.label b).2 + (Real.log t.P.p + -s))
    rw [mul_assoc _ g, ← map_inv, mul_assoc, ← subfieldIdeleHom_mul_comm, ← mul_assoc, map_inv, key, mul_assoc, subfieldIdeleHom_mul_comm f (Ideles.diag d), pos, ← mul_assoc, ← mul_assoc,
      show _ + (s - _) = (T.label b).2 by ring, ← mul_assoc] at this
    exact ((family_scalar O.W (T.degree_pos b) (k := cent f (Ideles.diag d)) (scal_algebraMap f d.1) ..).symm.below _).trans this
  grw [below _, Theta.Config.count_le_add _ _ fun j => C.N.act (C.Z.real (-s)) (C.N.act t.u (Y j)), Finset.sum_le_sum (s := .univ (α := Fin T.m)) (g := fun _ => δ) fun j _ => by
    grw [excess_le_dist₂, ← c j, ← (C.N.act (t.u * C.Z.real (-s))).dist_eq (C.N.act.mem _ (y j)) (y j)]; simp [y, mul_assoc, ← C.Z.real_add]]
  simp only [C.gal_real, inv_one, mul_one, Flow.pos_real] at h
  grw [h, show point O ∅ g x.frame = far O.W g x.frame from rfl]; simp; linarith

theorem genericCount_conj : C.genericCount ((T.map (actEmb C.N (γ, γ))).relabel fun l => ((cent f v)⁻¹ * l.1, l.2)) ≤ C.genericCount T :=
    le_of_forall_pos_le_add fun ε e => by
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt e (T.m + 2)
  obtain ⟨R, common⟩ := C.exists_common 1 T p x.frame
  have far := tendsto_mul_remote γ⁻¹ γ
  have marks (a) := (tends_iff far).1 ((tends_germ (T.mark a) tendsto_id).act (γ, γ) (.of_forall fun _ => germ_mem ..))
  obtain ⟨y, ratio, big, low, near⟩ := ((eventually_all.2 fun b => C.distant_ratio (T.label b).1).and (tendsto_comap.eventually ((tendsto_comap.eventually_ge_atTop R).and
    ((far.eventually (C.lt_countAt ((T.map (actEmb C.N (γ, γ))).relabel fun l => ((cent f v)⁻¹ * l.1, l.2)) (sub_lt_self _ p))).and
      (eventually_all.2 fun a => (marks a).eventually_le_const p))))).exists
  obtain ⟨d, high⟩ := common (fun _ => y) fun _ => big
  obtain ⟨c, r⟩ := (SteinbergRankThree.Artin.mem_group (C.W.artin baseFieldEmbedding₂)).1 (C.W.mem_group.2 (fixes_base mem))
  specialize low (Alg.unitOf FullAdeleRing d.1 * y.g) x.frame (by simpa [C.mem_pairs, det_unitOf] using mul_mem (mul_mem (inv_mem r) (C.mem_pairs.1 y.mem)) r)
  have one := (q.count_conj T x zero mem rel (g := Alg.unitOf FullAdeleRing d.1 * y.g) (by simpa using ratio) fun a => germ_mem (T.mark a) y.z).trans (high 0)
  replace low : C.genericCount ((T.map (actEmb C.N (γ, γ))).relabel fun l => ((cent f v)⁻¹ * l.1, l.2)) - δ <
      (T.config (CM.far O.W ((cent f v)⁻¹ * (Alg.unitOf FullAdeleRing d.1 * y.g)) x.frame)).count fun a => germ ((legs C.N).act (γ, γ) (T.mark a)) (γ⁻¹ * y.z * γ) := by
    rw [← map_inv, subfieldIdeleHom_mul_comm, map_inv]
    simpa only [Theta.Test.countAt, Theta.Test.config, Theta.Test.relabel, Theta.Test.map, CM.far, mul_assoc, actEmb_apply] using low
  dsimp only [id] at near
  grw [Theta.Config.count_le_add _ _ fun a => C.N.act γ (germ (T.mark a) y.z), one,
    Finset.sum_le_sum (g := fun _ => δ) fun j _ => (excess_le_dist₂ ..).trans ((dist_comm ..).trans_le (near j))] at low
  simp at low; linarith

theorem sameType : SameType (C.farLegs.act (γ, γ)) (fun q : NeutralPattern O × CM.Label => C.farValue q.1 q.2) fun q => C.farValue q.1 ((cent f v)⁻¹ * q.2.1, q.2.2) := by
  obtain ⟨d, c, reg⟩ := C.regular_farFamily
  have : Theta.HaveSameType C.farLegs.emb (C.farLegs.emb.comp (actEmb C.N (γ, γ))) C.farFamily fun l => C.farFamily ((cent f v)⁻¹ * l.1, l.2) := fun T => by
    rw [C.count_farFamily, ← (q.genericCount_conj T x zero mem rel).antisymm, ← C.count_farFamily, Theta.Test.count_relabel, Theta.Test.map_count]
    refine le_of_eq_of_le (congrArg _ ?_) (q.genericCount_conj (γ := γ⁻¹) (v := v⁻¹) _ x (by simpa) (inv_mem mem) (inv_mem rel))
    have (X : (LegField C.N).Sub Unit) : (legs C.N).act (γ⁻¹, γ⁻¹) ((legs C.N).act (γ, γ) X) = X := by
      rw [← (legs C.N).act.mul_apply _ _ (by simp), ← Prod.inv_mk, mul_inv_cancel, (legs C.N).act.one_apply (by simp)]
    simp [Theta.Test.relabel, Theta.Test.map, actEmb_apply, this]
  have := this.sameType (fun q : NeutralPattern O × CM.Label => q.1.map (Legs.const C.N)) (·.2) fun q => ⟨d, c, reg ..⟩
  have e (p : NeutralPattern O) u : (p.map (Legs.const C.N)).map (C.farLegs.emb.comp (actEmb C.N u)) = (p.map (Legs.const C.N)).map C.farLegs.emb := by
    rw [← Theta.Pattern.map_map, p.map_map, actEmb_const]
  simp only [e, TrueCover.value_farFamily] at this
  intro α _ p g K k
  obtain ⟨K, -, rfl⟩ := C.farLegs.range_emb.ge k
  simpa [act_emb, actEmb_apply] using this p g _ (C.farLegs.emb.range_self K)

end IsQuad

omit [Datum] in
theorem exists_units {I : Type} [Finite I] [Nonempty I] (w : I → Ideles.Place K) (c : Ideles.Class K) : ∃ v : Idele K, ↑v = c ∧ ∀ i, ‖ev (w i) v.1‖ = 1 := by
  obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective c
  have ne (i) : ‖ev (w i) v.1‖ ≠ 0 := norm_ne_zero_iff.2 (v.isUnit.map _).ne_zero
  obtain ⟨a, h⟩ := Maass.Legs.ReciprocityClassField.ClassField.dense_both.mem_nhds (eventually_all.2 fun i =>
    ((IsUltrametricDist.isOpen_sphere 0 (ne i)).preimage (f := ev (w i)) (by fun_prop)).eventually_mem (x := v.1) (by simp))
  simp at h
  have z : a.2 ≠ 0 := fun z => ne (Classical.arbitrary I) (by simp [← h, z])
  exact ⟨v * Ideles.diag (Units.mk0 _ z)⁻¹, QuotientGroup.mk_mul_of_mem _ ⟨_, rfl⟩, fun i => by simp [-map_inv, -norm_eq_zero, Ideles.diag, h, ne]⟩

end SteinbergForms.Legs.Central

namespace SteinbergForms.Scope
open GaussianFoundations Maass CM SteinbergForms.Legs.Central
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E : Lin} [Tensor E] [Complete E] (𝔰 : Scope C E)

theorem exists_diagonal_mem {γ} (h : γ ∈ (C.W.artin baseFieldEmbedding₂).group) (zero : C.Z.pos γ = 0) : ∃ z, ((γ, γ), central z) ∈ 𝔰.Sym := by
  have key (x : CM.Special) {γ} (mem : γ ∈ (C.W.artin x.emb).group) (zero : C.Z.pos γ = 0) : ∃ z, ((γ, γ), central z) ∈ 𝔰.Sym := by
    obtain ⟨K, _, _, f, q⟩ : ∃ (K : Type) (_ : Field K) (_ : NumberField K) (f : K →+* F), IsQuad f := ⟨_, _, inferInstance, _, isQuad⟩
    obtain ⟨c, rel⟩ := (SteinbergRankThree.Artin.mem_group (C.W.artin (baseFieldEmbedding₂.comp f))).1 (C.W.mem_group.2 fun _ => fixes_base mem _)
    obtain ⟨v, rfl, one⟩ := exists_units (fun w : Option primesOverEll => Maass.Legs.ReciprocityClassField.ClassField.below f (w.elim (lam 0) (·.1))) c
    suffices ((γ, γ), cent f v) ∈ 𝔰.Sym from ⟨_, subfieldIdeleHom_eq_central f v ▸ this⟩
    refine 𝔰.mem_of_sameType (fun w m => ?_) (by simp [q.modulus_centralElement, ((C.W.artin (baseFieldEmbedding₂.comp f)).pos_eq rel).symm.trans zero, zero]) ?_
    · simp [subfieldIdeleHom_eq_central, (Maass.Legs.ReciprocityClassField.ClassField.norm_ev_adeleMap_eq_one_iff f (v := w)).2 (one (some ⟨w, m⟩))]
    simpa only [TrueCover.Triple.label, zero, add_zero] using (q.sameType x zero mem rel).comp fun q : 𝔰.Coord => (q.1.1, q.2.1.1, q.2.2)
  obtain ⟨x, u, z, a, b⟩ := exists_factors h
  obtain ⟨c, a⟩ := key _ a z
  obtain ⟨d, b⟩ := key _ b (by simp [z, zero])
  exact ⟨c * d, by simpa using mul_mem a b⟩

end SteinbergForms.Scope
