import Gln.GaussianModel.Ramanujan.Module.ProductOfLines.Beilinson.LaurentMonomials
import Gln.GaussianModel.Ramanujan.Module.ProductOfLines.Beilinson.Koszul
import Mathlib.Algebra.Homology.Embedding.CochainComplex

noncomputable section
namespace RamanujanBound.Lines.Box
open CategoryTheory Limits Axes Axes.Large MvPolynomial ZeroObject Pretriangulated Signs

variable {r : ℕ} {R : Type} [Ring R]

theorem exists_truncFunctor (C : Type*) [Category C] [Abelian C] {P : Set ℤ} (h : IsLowerSet P) :
    ∃ (T : CochainComplex C ℤ ⥤ CochainComplex C ℤ) (i : T ⟶ 𝟭 _), ∀ K, (∀ n ∈ P, QuasiIsoAt (i.app K) n) ∧ ∀ n ∉ P, (T.obj K).ExactAt n := by
  obtain rfl | p := P.eq_empty_or_nonempty
  · exact ⟨0, 0, fun K => ⟨by simp, fun n _ => .of_isZero ((HomologicalComplex.eval _ _ n).map_isZero (Functor.zero_obj K))⟩⟩
  by_cases! q : ∀ n, n ∈ P
  · exact ⟨𝟭 _, 𝟙 _, fun K => ⟨fun _ _ => inferInstance, by simp [q]⟩⟩
  obtain ⟨j, m, l⟩ := Int.exists_greatest_of_bdd (q.imp fun _ k _ m => le_of_not_ge fun l => k (h l m)) p
  exact ⟨_, ComplexShape.Embedding.ιTruncLENatTrans (ComplexShape.embeddingUpIntLE j) C, fun K =>
    ⟨fun n k => K.quasiIsoAt_ιTruncLE j n (l n k), fun n k => (K.truncLE j).exactAt_of_isLE j n (lt_of_not_ge fun l => k (h l m))⟩⟩

theorem prod_mem_radical (e : Fin r → Fin 2) : ∏ i, X (i, e i) ∈ (Ideal.span (.range (lines r).x)).radical := by
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro p ⟨l, _⟩
  have : (∏ i : Fin r, (.C (X (i, 0)) + .C (X (i, 1)) * .X) : Polynomial _).map (Ideal.Quotient.mk p) = 0 := by
    ext j : 1
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
    obtain k | k := lt_or_ge j (r + 1)
    · exact l (Ideal.subset_span ⟨⟨j, k⟩, rfl⟩)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt]; exact zero_mem _
      refine ((Polynomial.natDegree_prod_le ..).trans (Finset.sum_le_card_nsmul _ _ 1 fun _ _ => ?_)).trans_lt (by simpa)
      rw [add_comm]; exact Polynomial.natDegree_linear_le
  rw [Polynomial.map_prod] at this
  obtain ⟨i, m, z⟩ := (Finset.prod_eq_zero_iff (M₀ := Polynomial (MvPolynomial (Fin r × Fin 2) ℤ ⧸ p))).1 this
  refine Ideal.prod_mem _ m (Ideal.Quotient.eq_zero_iff_mem.1 ?_)
  generalize e i = k
  fin_cases k
  · simpa using congr(($z).coeff 0)
  · simpa using congr(($z).coeff 1)

variable (R) in
abbrev Signs.cx (U : Signs r) : CochainComplex (ModuleCat.{0} R) ℤ ⥤ GradedComplex (linesDeg r) R := (U.functor _).mapHomologicalComplex _

theorem Signs.isZero_HP {U : Signs r} {b} (h : ∀ d, ¬ U.Has b d) (W n) : IsZero ((PartCohomology _ R b n).obj ((U.cx R).obj W)) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_part h)

theorem Signs.saturated (U : Signs r) (W) {b : Fin r → ℤ} (l : ∀ i, U.deg i ≤ b i + 1) : (lines r).Saturated ((U.cx R).obj W) b := by
  obtain ⟨p, q, a⟩ := U
  change ∀ i, a i ≤ _ at l
  induction p using Finset.induction generalizing q with
  | insert s p _ ih =>
    let S := split (ModuleCat.{0} R) ⟨p, q, a⟩ s
    exact saturated₁ (S := .mk ((S.f.mapHomologicalComplex _).app W) ((S.g.mapHomologicalComplex _).app W)
      (HomologicalComplex.hom_ext _ _ fun n => congr_app S.zero (W.X n)))
      (HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => split_exact _ s (W.X n)) (ih _) (ih _)
  | empty =>
    by_cases! h : ∃ i, ∀ e, (i, e) ∈ q
    · obtain ⟨i, h⟩ := h
      have no {b : Fin r → ℤ} (l : a i ≤ b i + 1) (d) : ¬ Has ⟨∅, q, a⟩ b d := by
        rintro ⟨⟨-, k⟩, rfl⟩
        have := k _ (h 0); have := k _ (h 1); simp [wt] at l; omega
      refine fun j => (isZero_HP (no (l i)) W j).isIso ((lines r).isZero_H (fun n k c m => ⟨(a i - c i).toNat, fun b => ?_⟩) b j) _
      suffices (((cx R ⟨∅, q, a⟩).obj W).X n).act c b ((lines r).x k ^ (a i - c i).toNat) = 0 by rw [this]; rfl
      by_cases e : (a i - c i).toNat • (lines r).h + c = b
      · exact (isZero_part (no (by simp [← e]; omega))).eq_of_tgt ..
      · exact GrMod.act_of_ne _ (SetLike.pow_mem_graded _ ((lines r).mem k)) e
    · choose e h using h
      let m := ∑ i, Finsupp.single (i, e i) 1
      refine (lines r).saturated_of_inverts ⟨monomial m 1, by simp [Subring.center_eq_top]⟩ (isWeightedHomogeneous_monomial _ m 1 (weight_eq_weight_exponent m)) ?_
        (fun n _ _ => isIso_act fun s k => ?_) b
      · simp only [m, monomial_sum_one]; exact prod_mem_radical e
      · simp [m, Finsupp.single_apply] at k ⊢; grind

variable (R) in
abbrev counitComplex (a : Fin r → ℤ) : Axes.part (linesDeg r) R a ⋙ (poly a).cx R ⟶ 𝟭 _ := (Signs.counit (ModuleCat.{0} R) a).mapHomologicalComplex _

def unitComplex (a : Fin r → ℤ) (W) : W ≅ (Axes.part _ R a).obj (((poly a).cx R).obj W) :=
  HomologicalComplex.Hom.isoOfComponents (fun n => asIso ((poly a).ι (W.X n) a 0)) fun _ _ _ => ι_map _

theorem unitComplex_comp {a : Fin r → ℤ} {W M} (f : W ⟶ (Axes.part _ R a).obj M) :
    (unitComplex a W).hom ≫ (Axes.part _ R a).map (((poly a).cx R).map f ≫ (counitComplex R a).app M) = f :=
  HomologicalComplex.hom_ext _ _ fun n => (ι_map_assoc ..).trans ((_ ≫= unit_counit (M.X n)).trans (Category.comp_id _))

variable [BigLength R]

theorem cohomologyLength_poly (a : Fin r → ℤ) (W n) : (((lines r).Q R).obj (((poly a).cx R).obj W)).hl a n = elen (W.homology n) :=
  (cohomologyLength_of_saturated₂ (saturated _ W (by simp)) n).trans (objectLength_congr (HomologicalComplex.homologyMapIso (unitComplex a W) n)).symm

theorem cohomologyLength_poly_of_not_le {a b : Fin r → ℤ} (W) (l : ∀ i, a i ≤ b i + 1) (h : ¬ a ≤ b) (n) :
    (((lines r).Q R).obj (((poly a).cx R).obj W)).hl b n = 0 :=
  (cohomologyLength_of_saturated₂ (saturated _ W l) n).trans (elength_zero (isZero_HP (fun _ k => h k.le) W n))

theorem isZero_poly (a : Fin r → ℤ) {W : CochainComplex _ ℤ} (h : ∀ n, elen (W.homology n) = 0) :
    IsZero (((lines r).Q R).obj (((poly a).cx R).obj W)) := by
  refine .of_full_of_faithful_of_isZero ((lines r).twist R a) _ (isZero (c := -1) fun b m n => ?_)
  replace m := mem_box.1 m
  rw [cohomologyLength_twist₂]
  by_cases l : a ≤ b + a
  · rw [← l.antisymm fun i => by have := m i; simp; omega, cohomologyLength_poly, h]
  · exact cohomologyLength_poly_of_not_le W (fun i => by have := m i; simp; omega) l n

theorem exists_cone {M N : GradedComplex (linesDeg r) R} (u : M ⟶ N) : ∃ (C : (lines r).Large R) (v : _ ⟶ C), IsTri (((lines r).Q R).map u) v ∧
    ∀ a n, Epi (((lines r).ComplexHypercohomology R a n).map u) → Mono (((lines r).ComplexHypercohomology R a (n + 1)).map u) → C.hl a n = 0 := by
  obtain ⟨C, v, w, t⟩ := distinguished_cocone_triangle ((HomotopyCategory.quotient _ _).map u)
  refine ⟨_, _, (isTri_of_mem t).map ((lines r).LargeLocalisation R), fun a n e m => ?_⟩
  have p : hrank (((lines r).LargeLocalisation R).map v) a n = 0 := by
    rw [hrank_largeLocalisation_map, show ((lines r).H R a n).map v = 0 from (Functor.map_distinguished_exact _ _ t).epi_f_iff.1 e, imageLength_zero]
  have q : hrank (((lines r).LargeLocalisation R).map (-w⟦(-1 : ℤ)⟧' ≫ (shiftShiftNeg _ (1 : ℤ)).hom)) a (n + 1) = 0 := by
    rw [hrank_largeLocalisation_map]
    exact (congrArg erank ((Functor.map_distinguished_exact _ _ (inv_rot_of_distTriang _ t)).mono_g_iff.1 m)).trans (imageLength_zero ..)
  rw [Functor.map_neg, hrank_neg, Functor.map_comp, hrank_comp_iso,
    hrank_congr (Iso.app (Functor.commShiftIso _ _) _) (Iso.app (Functor.commShiftIso _ _) _) (((lines r).LargeLocalisation R).commShiftIso_hom_naturality w (-1 : ℤ)),
    hrank_shift, add_neg_cancel_right] at q
  exact (cohomologyLength_eq_hrank_add ((isTri_of_mem (rot_of_distTriang _ t)).map ((lines r).LargeLocalisation R)) a n).trans (add_eq_zero.2 ⟨p, q⟩)

theorem exists_const {X V : (lines r).Large R} (a : Fin r → ℤ) {P : Set ℤ} (hP : IsLowerSet P) (f : X ⟶ V) (h : ∀ n ∈ P, V.hl a n = 0) :
    ∃ (A C : (lines r).Large R) (u : A ⟶ X) (v : X ⟶ C), IsTri u v ∧ u ≫ f = 0 ∧
      (∀ b : Fin r → ℤ, (∀ i, a i ≤ b i + 1) → ¬ a ≤ b → ∀ n, A.hl b n = 0) ∧ (∀ n ∉ P, A.hl a n = 0) ∧ ∀ n ∈ P, C.hl a n = 0 := by
  obtain ⟨M, hM, ⟨e⟩⟩ : ∃ M, (lines r).Saturated M a ∧ Nonempty (((lines r).Q R).obj M ≅ X) := by
    obtain ⟨K, rfl⟩ := X.exists_Q
    exact ⟨_, (lines r).saturated_cech K a, ⟨(asIso (((lines r).Q R).map (((lines r).toCech R).app K))).symm⟩⟩
  obtain ⟨L, rfl⟩ := V.exists_Q
  obtain ⟨N, g, s, _, sq, hN⟩ := exists_left_fraction (e.hom ≫ f)
  obtain ⟨T, i, hT⟩ := exists_truncFunctor (ModuleCat.{0} R) hP
  let u : Axes.part _ R a ⋙ T ⋙ (poly a).cx R ⟶ 𝟭 _ := Functor.whiskerLeft _ (Functor.whiskerRight i _) ≫ counitComplex R a
  have out (K) (n) (k : n ∉ P) := ((hT K).2 n k).isZero_homology
  have z : IsZero (((lines r).Q R).obj (((poly a).cx R).obj (T.obj ((Axes.part _ R a).obj N)))) := isZero_poly a fun n => by
    by_cases k : n ∈ P
    · have := (hT ((Axes.part _ R a).obj N)).1 n k
      rw [objectLength_congr (isoOfQuasiIsoAt (i.app ((Axes.part _ R a).obj N)) n), ← h n k, cohomologyLength_congr₂ (asIso (((lines r).Q R).map s))]
      exact (cohomologyLength_of_saturated₂ (hN a) n).symm
    · exact elength_zero (out _ n k)
  have sat := saturated (poly a) (T.obj ((Axes.part _ R a).obj M)) (b := a) (by simp)
  have iso (n) (k : n ∈ P) : IsIso (((lines r).ComplexHypercohomology R a n).map (u.app M)) := by
    have q := (hT ((Axes.part _ R a).obj M)).1 n k
    rw [← unitComplex_comp (a := a) (M := M) (i.app ((Axes.part _ R a).obj M)), quasiIsoAt_iff_comp_left, quasiIsoAt_iff_isIso_homologyMap] at q
    exact @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ (sat n) (IsIso.comp_isIso' q (hM n)) (((lines r).toH R a n).naturality (u.app M)).symm
  obtain ⟨C, v, t, hC⟩ := exists_cone (u.app M)
  refine ⟨_, C, ((lines r).Q R).map (u.app M) ≫ e.hom, e.inv ≫ v, t.of_iso (.refl _) e (.refl _), ?_, fun _ => cohomologyLength_poly_of_not_le _,
    fun n k => (cohomologyLength_poly ..).trans (elength_zero (out _ n k)), fun n k => hC a n (by have := iso n k; infer_instance) ?_⟩
  · refine zero_of_comp_mono (((lines r).Q R).map s) ?_
    rw [Category.assoc _ _ f, Category.assoc, sq, ← Functor.map_comp, ← show _ = u.app M ≫ g from u.naturality g, Functor.map_comp,
      z.eq_zero_of_src (((lines r).Q R).map (u.app N)), comp_zero]
  · by_cases k : n + 1 ∈ P
    · have := iso _ k; infer_instance
    · exact ((out _ _ k).of_iso (HomologicalComplex.homologyMapIso (unitComplex a _) _ ≪≫ @asIso _ _ _ _ _ (sat (n + 1))).symm).mono _

end RamanujanBound.Lines.Box
