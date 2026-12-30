import Mathlib
import Gln.ZilberPink.ModularEffective.Relations.Defs
import Gln.ZilberPink.Modular.Reduction.Main
import Gln.ZilberPink.Modular.Reduction.FieldEmbeddings

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularEffective

open ZilberPinkModularCurves MvPolynomial Finset

noncomputable section

namespace R

theorem level_le_of_modRel_of_not_isCM {N N' : ℕ} {x y : ℂ} (h : ModRel N x y) (h' : ModRel N' x y) (c : ¬ IsCMValue x) : N ≤ N' := by
  have hN := ZilberPinkModularCurves.J.MatrixRelationBasics.modRel_pos h
  obtain ⟨τ, τ', e, rfl, rfl⟩ := h
  obtain ⟨g, -, d, p, m⟩ := ZilberPinkModularCurves.J.matrixOfModularRel_holds N' τ τ' τ.im_pos τ'.im_pos (by simpa [ZilberPinkModularCurves.modularJComplex₂] using h')
  rw [e] at m
  have a : g 1 0 = 0 := by_contra fun a => c ⟨τ, N * g 1 0, N * g 1 1 - g 0 0, -g 0 1,
    mul_ne_zero (by exact_mod_cast hN.ne') a, by push_cast; linear_combination -m, rfl⟩
  rw [a, Int.cast_zero] at m
  have b : g 0 0 = N * g 1 1 := by_contra fun b => c ⟨τ, g 0 0 - N * g 1 1, g 0 1, 0, sub_ne_zero.2 b,
    by push_cast; linear_combination (τ : ℂ) * m, rfl⟩
  rw [Matrix.det_fin_two, a, b] at d p
  have : 0 < g 1 1 * g 1 1 := mul_self_pos.2 fun z => by simp [z] at p
  zify
  nlinarith

theorem isAlgebraic_of_modRel {L : Type} [Field L] [CharZero L] [Algebra L ℂ] {N : ℕ} {x y : ℂ} (h : ModRel N x y)
    (a : IsAlgebraic L x) : IsAlgebraic L y :=
  (ZilberPinkModular.Z.MainReduction₂.isAlg_of_sub _ (algebraicClosure L ℂ) (fun _ hz =>
    (Subfield.closure_le (t := (algebraicClosure L ℂ).toSubfield)).2 (Set.union_subset (by
      rintro _ ⟨c, rfl⟩
      exact mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 c.2).tower_top L))
      (Set.singleton_subset_iff.2 (mem_algebraicClosure_iff.2 a))) hz) (ZilberPinkModular.Z.FieldEmbeddingLifts.T6_holds N x y h)).restrictScalars L

theorem exists_constants_field_of_derivation {k : Type} [Field k] [Algebra k ℂ] (D : Derivation k ℂ ℂ) :
    ∃ (C : IntermediateField ℚ ℂ) (D' : Derivation C ℂ ℂ), (∀ z, z ∈ C ↔ D z = 0) ∧ ⇑D' = ⇑D ∧
      (∀ z : ℂ, IsAlgebraic C z → z ∈ C) ∧ IsAlgClosed C := by
  let S : Subfield ℂ :=
    { carrier := {z | D z = 0}
      mul_mem' := fun {a b} (x : D a = 0) (y : D b = 0) => show D _ = 0 by simp [x, y]
      add_mem' := fun {a b} (x : D a = 0) (y : D b = 0) => show D _ = 0 by simp [x, y]
      one_mem' := D.map_one_eq_zero
      zero_mem' := D.map_zero
      neg_mem' := fun {a} (x : D a = 0) => show D _ = 0 by simp [x]
      inv_mem' := fun a (x : D a = 0) => show D _ = 0 by simp [D.leibniz_inv, x] }
  obtain ⟨C, hC⟩ : ∃ C : IntermediateField ℚ ℂ, ∀ z, z ∈ C ↔ D z = 0 :=
    ⟨S.toIntermediateField fun q => SubfieldClass.ratCast_mem S q, fun _ => Iff.rfl⟩
  let D' : Derivation C ℂ ℂ :=
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c z => show D ((c : ℂ) * z) = (c : ℂ) * D z by simp [(hC _).1 c.2]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz }
  have cl : ∀ z : ℂ, IsAlgebraic C z → z ∈ C := fun z h => by
    have := D'.comp_aeval_eq z (minpoly C z)
    rw [minpoly.aeval, map_zero] at this
    exact (hC z).2 ((smul_eq_zero.1 this.symm).resolve_left
      ((minpoly.irreducible h.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval C z)))
  refine ⟨C, D', hC, rfl, cl, .of_exists_root _ fun p _ i => ?_⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ p i.degree_pos.ne'
  refine ⟨⟨z, cl z ⟨p, i.ne_zero, hz⟩⟩, (map_eq_zero (algebraMap C ℂ)).1 ?_⟩
  exact (Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval _ p).symm.trans hz

theorem ev_incl {K L : IntermediateField ℚ ℂ} (h : K ≤ L) {σ : Type} (y : σ → ℂ) (G : MvPolynomial σ K) :
    aeval y (map (IntermediateField.inclusion h).toRingHom G) = aeval y G := by
  rw [aeval_def, eval₂_map]
  rfl

theorem acl (K : IntermediateField ℚ ℂ) [Countable K] : ∃ k : IntermediateField ℚ ℂ, Countable k ∧ K ≤ k ∧
    algebraicClosure ℚ ℂ ≤ k ∧ (∀ z : ℂ, z ∈ k ↔ IsAlgebraic K z) ∧ ∀ z : ℂ, IsAlgebraic k z → IsAlgebraic K z :=
  ⟨(algebraicClosure K ℂ).restrictScalars ℚ, Cardinal.mk_le_aleph0_iff.1
    ((Algebra.IsAlgebraic.cardinalMk_le_max K (algebraicClosure K ℂ)).trans (max_le Cardinal.mk_le_aleph0 le_rfl)),
    fun z h => (algebraicClosure K ℂ).algebraMap_mem ⟨z, h⟩,
    fun _ h => mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 h).tower_top K), fun _ => mem_algebraicClosure_iff,
    fun z (h : IsAlgebraic (algebraicClosure K ℂ) z) => h.restrictScalars K⟩

theorem not_algebraicIndependent_pair_of_mem_clF {C : Type} [Field C] [Algebra C ℂ] {t : Fin 2 → ℂ} (w : ℂ) (h : ∀ i, t i ∈ ModularTori.RanksUltrapowersArcs.clF C {w}) :
    ¬ AlgebraicIndependent C t := fun a => by
  simpa using (ModularTori.RanksUltrapowersArcs.card_le_trdeg_of_algebraicIndependent t id a).trans (ModularTori.RanksUltrapowersArcs.trdeg_le_card_of_mem_closure t (fun _ : Unit => w) (by simpa using h))

theorem lev (rat : RationalStatement) (log : ModularLogarithms) (phi : EffectiveModularPolynomials) (K : IntermediateField ℚ ℂ) [Countable K] {x : Fin 2 → ℂ}
    (tr : Transcendental K (x 0)) {N : ℕ} (h : ModRel N (x 0) (x 1)) {G : MvPolynomial (Fin 2) K} (G0 : G ≠ 0)
    (z : aeval x G = 0) : N ≤ G.totalDegree := by
  obtain ⟨k, k1, k2, k3, k5, k4⟩ := acl K
  have ti : ∀ i, ∃ N, ModRel N (x i) (x 0) := Fin.forall_fin_two.2
    ⟨⟨1, ZilberPinkModular.Z.MainReduction₂.modRel_one_self _⟩, N, ZilberPinkModularCurves.J.modularRelSymm_holds₂ _ _ _ h⟩
  obtain ⟨D, t, P, Q, R, w, a, g, e, hD⟩ := log 2 k x ∅ {0} {0} ⟨k1, k3,
    fun i => iff_of_false (notMem_empty i) fun b => (ti i).elim fun _ c => tr (isAlgebraic_of_modRel c (k4 _ b)), subset_rfl,
    singleton_nonempty _, algebraicIndependent_unique_type_iff.2 (mt (k4 _) tr),
    fun i => (ti i).elim fun _ c => isAlgebraic_of_modRel (ZilberPinkModularCurves.J.modularRelSymm_holds₂ _ _ _ c)
      (isAlgebraic_algebraMap (⟨x 0, IntermediateField.subset_adjoin _ _ (Set.mem_image_of_mem x (by simp))⟩ :
        IntermediateField.adjoin k (x '' (({0} : Finset (Fin 2)) : Set (Fin 2))))),
    fun i _ => ⟨0, mem_singleton_self _, ti i⟩⟩
  obtain ⟨C, D', c1, c2, -⟩ := exists_constants_field_of_derivation D
  have kC : k ≤ C := fun u hu => (c1 u).2 (D.map_algebraMap ⟨u, hu⟩)
  obtain ⟨H, H1, H0⟩ : ∃ H : MvPolynomial (Fin 2) C, aeval t H = 0 ∧ H ≠ 0 := by
    have := mt algebraicIndependent_iff.2 (not_algebraicIndependent_pair_of_mem_clF (C := C) (t := t) (w none) fun i => by
      obtain ⟨-, -, b, c⟩ := hD i
      obtain ⟨c, d, f⟩ := c (notMem_empty i)
      rw [show a i = none from Option.eq_none_iff_forall_ne_some.2 fun b u => by simpa using c b u] at d f
      have u : ∀ e, g i e ∈ ModularTori.RanksUltrapowersArcs.clF C {w none} := fun e => IntermediateField.algebraMap_mem _ (⟨g i e, (c1 _).2 (b e)⟩ : C)
      have v : w none ∈ ModularTori.RanksUltrapowersArcs.clF C {w none} := ModularTori.RanksUltrapowersArcs.subset_algClosureIn _ rfl
      exact ModularTori.RanksUltrapowersArcs.mem_of_mul_eq (add_mem (mul_mem (u 0) v) (u 1)) (add_mem (mul_mem (u 2) v) (u 3)) d f)
    push Not at this
    exact this
  obtain ⟨N', n1, n2⟩ := rat C D' t P Q R H (map (IntermediateField.inclusion (k2.trans kC)).toRingHom G)
    (fun i => c2 ▸ ⟨mt (hD i).2.1.1 (notMem_empty i), (hD i).1⟩) H0
    ((map_ne_zero_iff _ (map_injective _ (RingHom.injective _))).2 G0) H1
    ((ev_incl _ _ G).trans ((ev_incl k2 _ G).symm.trans ((e _).2 ((ev_incl k2 _ G).trans z))))
  obtain ⟨Φ, -, f⟩ := phi N' (ZilberPinkModularCurves.J.MatrixRelationBasics.modRel_pos n2)
  have v : ∀ y : Fin 2 → ℂ, aeval y (map (algebraMap ℚ k) Φ) = 0 ↔ ModRel N' (y 0) (y 1) := fun y => by
    rw [aeval_map_algebraMap, ← f, show ![y 0, y 1] = y from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)]
  exact (level_le_of_modRel_of_not_isCM h ((v x).1 ((e _).1 ((v _).2 n2))) fun c => tr ((k5 _).1 (k3 (ZilberPinkModular.Z.MainReduction₂.mem_algebraicClosure_of_isCM c)))).trans
    (n1.trans (Finset.sup_mono (support_map_subset _ _)))

theorem lev' (rat : RationalStatement) (log : ModularLogarithms) (phi : EffectiveModularPolynomials) (K : IntermediateField ℚ ℂ) [Countable K] {ι : Type} {δ : ℕ} {ξ : ι → ℂ}
    (h1 : 1 ≤ δ) (c : ∀ S : Finset ι, AlgebraicIndependent K (fun i : S => ξ i) ∨ HasRelationOfDegreeLe₂ K δ ξ S) {i a : ι}
    (tr : Transcendental K (ξ i)) {N : ℕ} (h : ModRel N (ξ i) (ξ a)) : N ≤ δ := by
  classical
  obtain rfl | ne := eq_or_ne i a
  · exact (level_le_of_modRel_of_not_isCM h (ZilberPinkModular.Z.MainReduction₂.modRel_one_self _) fun c => tr
      ((mem_algebraicClosure_iff.1 (ZilberPinkModular.Z.MainReduction₂.mem_algebraicClosure_of_isCM c)).tower_top K)).trans h1
  have hf : Function.Injective ![i, a] := by
    intro u v
    fin_cases u <;> fin_cases v <;> simp [ne, ne.symm]
  have v : ξ i ∈ ModularTori.RanksUltrapowersArcs.clF K {ξ i} := ModularTori.RanksUltrapowersArcs.subset_algClosureIn _ rfl
  obtain ⟨G, g1, g2, -, g3⟩ := (hasRelationOfDegreeLe_image_iff hf).1 ((c (univ.image ![i, a])).resolve_left fun b =>
    not_algebraicIndependent_pair_of_mem_clF (t := ξ ∘ ![i, a]) (ξ i) (Fin.forall_fin_two.2 ⟨v, ModularTori.RanksUltrapowersArcs.mem_algClosureIn_iff.2 (isAlgebraic_of_modRel h (ModularTori.RanksUltrapowersArcs.mem_algClosureIn_iff.1 v))⟩)
      (b.comp (fun j => ⟨_, mem_image_of_mem _ (mem_univ j)⟩) fun _ _ e => hf (congrArg (·.1) e)))
  exact (lev rat log phi K (x := ξ ∘ ![i, a]) tr h g1 g3).trans g2

end R

end

end ModularEffective
