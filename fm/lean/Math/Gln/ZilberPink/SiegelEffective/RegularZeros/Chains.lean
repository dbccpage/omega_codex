import Mathlib
import Gln.ZilberPink.SiegelEffective.RegularZeroStatements
import Gln.ZilberPink.SiegelEffective.RegularZeros.RowElimination
import Gln.ZilberPink.ModularCurvesEffective.Khovanskii.ModularCount
import Gln.ZilberPink.Khovanskii.Main

set_option autoImplicit false

namespace SiegelEffective.AV

open ModularCurvesEffective.K ModularCurvesEffective.K.KhovanskiiArcs ModularCurvesEffective.K.ChainPolynomialPullback ModularCurvesEffective.K.ChainPolynomialAlgebra ModularCurvesEffective.K.ChainPolynomialLift ModularCurvesEffective.K.KhovanskiiModularChain Set Module Function
open KhovanskiiBound (Fn W pull coordinatePartialDeriv₃ IsSmoothOfAllOrders Noe Chain)

variable {I κ : Type} {n d : ℕ} {L : List (Fn I)}

theorem mem_cop {e : Fin n × I ↪ κ} {f : Fn κ} : f ∈ cop e L ↔ ∃ i, ∃ h ∈ L, pull (fun j => e (i, j)) h = f := by
  simp [cop]

theorem pol_cop (e : Fin n × I ↪ κ) (i : Fin n) {f : Fn I} (h : f ∈ W L ^ d) :
    Pol (DL (cop e L)) d fun x => f (x ∘ fun j => e (i, j)) :=
  pol_pull (C := DL L) (D := DL (cop e L)) _ (fun _ _ => trivial) (by
    rintro _ (⟨j, rfl⟩ | u)
    exacts [Or.inl ⟨e (i, j), rfl⟩, Or.inr (mem_cop.2 ⟨i, _, u, rfl⟩)]) (pol_of_W d f h)

theorem W_sub {L' : List (Fn I)} (h : ∀ u ∈ L, u ∈ L') {f : Fn I} (hf : f ∈ W L ^ d) : f ∈ W L' ^ d :=
  W_of_pol (pol_le (C := DL L) (C' := DL L') subset_rfl (union_subset_union_right _ h) (pol_of_W d f hf))

theorem hasComplexDegreeLe_iff_polV {f : RealDomainComplexFunction I} : HasComplexDegreeLe L d f ↔ IsChainPolynomialMap (DL L) d f :=
  ⟨fun h => (isChainPolynomialMap_iff_pol_re_im d f).2 ⟨pol_of_W d _ h.1, pol_of_W d _ h.2⟩,
    fun h => ((isChainPolynomialMap_iff_pol_re_im d f).1 h).imp W_of_pol W_of_pol⟩

theorem polV_cop_of_hasComplexDegreeLe (e : Fin n × I ↪ κ) (i : Fin n) {f : RealDomainComplexFunction I} (h : HasComplexDegreeLe L d f) :
    IsChainPolynomialMap (DL (cop e L)) d fun x => f (x ∘ fun j => e (i, j)) := (isChainPolynomialMap_iff_pol_re_im d _).2 ⟨pol_cop e i h.1, pol_cop e i h.2⟩

variable [Fintype I] [Fintype κ]

theorem pol_form (L : List (Fn κ)) (l : (κ → ℝ) →L[ℝ] ℝ) : Pol (DL L) 1 l :=
  polV_pi (C := DL L) (F := id) (fun i => .gen (Or.inl ⟨i, rfl⟩)) l

theorem smooth_DL_of_sm {L : List (Fn κ)} (h : ∀ f ∈ L, IsSmoothOfAllOrders f) : Smooth (DL L) := ⟨isOpen_univ, by
  rintro g (⟨i, rfl⟩ | hg)
  exacts [(contDiff_apply ℝ ℝ i).contDiffOn, (h g hg 1).contDiffOn]⟩

theorem sm_of_mem_cop (e : Fin n × I ↪ κ) (h : ∀ f ∈ L, IsSmoothOfAllOrders f) : ∀ f ∈ cop e L, IsSmoothOfAllOrders f := fun f hf k => by
  obtain ⟨i, g, hg, rfl⟩ := mem_cop.1 hf
  exact (h g hg k).comp (contDiff_pi.2 fun j => contDiff_apply ℝ ℝ _)

theorem fd_pull {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : (I → ℝ) → V} (h : ContDiff ℝ 1 f) (ε : I → κ)
    (x ζ : κ → ℝ) : fderiv ℝ (fun x => f (x ∘ ε)) x ζ = fderiv ℝ f (x ∘ ε) (ζ ∘ ε) := by
  rw [HasFDerivAt.fderiv (f := fun x => f (x ∘ ε)) ((h.differentiable one_ne_zero _).hasFDerivAt.comp x
    (ContinuousLinearMap.pi fun j => (.proj (ε j) : (κ → ℝ) →L[ℝ] ℝ)).hasFDerivAt)]
  rfl

variable [DecidableEq I] [DecidableEq κ]

theorem clm_sum {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (l : (I → ℝ) →L[ℝ] V) (η : I → ℝ) :
    l η = ∑ k, η k • l (Pi.single k 1) := by
  conv_lhs => rw [pi_eq_sum_univ' η]
  simp only [map_sum, map_smul]

theorem noetherian_cop (e : Fin n × I ↪ κ) (h : Noe d L) : Noe d (cop e L) := fun f hf =>
  ⟨sm_of_mem_cop e (fun g hg => (h g hg).1) f hf, fun j => by
    obtain ⟨i, g, hg, rfl⟩ := mem_cop.1 hf
    exact W_of_pol (.congr (fun x _ => (fd_pull ((h g hg).1 1) _ x _).trans (clm_sum _ _))
      (pol_sum Finset.univ fun k => chainPolynomial_const_mul (pol_cop e i ((h g hg).2 k)) _))⟩

theorem nice_DL_of_noe (h : Noe d L) (h2 : 2 ≤ d) : Nice (DL L) d fun _ => ContinuousLinearMap.id ℝ _ := by
  refine ⟨smooth_DL_of_sm fun g hg => (h g hg).1, fun _ _ => bijective_id, ?_, ?_, fun x _ ζ u => ?_⟩
  · rintro _ (⟨i, rfl⟩ | hg) e
    · exact .congr (fun x _ => by rw [(hasFDerivAt_apply i x).fderiv]; rfl) (.mono d.zero_le (.const (e i)))
    · exact .congr (fun x _ => clm_sum _ e) (pol_sum Finset.univ fun k => chainPolynomial_const_mul (pol_of_W d _ ((h _ hg).2 k)) _)
  · obtain ⟨ρ, a, b⟩ := (nice_lin (Y := I → ℝ) h2).existsProperExhaustion
    obtain ⟨f, u, v⟩ := pol_lift (C := DL L) id 1 (by rintro _ ⟨l, rfl⟩; exact ⟨l, pol_form L l, fun _ _ => rfl⟩) a
    exact ⟨ρ, .congr v (one_mul d ▸ u), b⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 u
    exact ⟨_, Or.inl ⟨i, rfl⟩, by rw [(hasFDerivAt_apply i x).fderiv]; exact hi⟩

omit [DecidableEq κ] in
theorem reg_iff {L : List (Fn κ)} (hL : Smooth (DL L)) {H : κ → Fn κ} (h : ∀ i, Pol (DL L) d (H i)) (p : κ → ℝ) :
    KhovanskiiBound.HasInvertibleJacobian H p ↔ Injective (fderiv ℝ (fun x i => H i x) p) := by
  rw [fderiv_pi fun i => pol_differentiableAt hL (h i) (mem_univ p), injective_iff_map_eq_zero]
  exact forall_congr' fun ζ => imp_congr_left funext_iff.symm

theorem kh_copies_of_kc {c b S : ℕ} (h : RegularZeroBoundWithCopies L c b) (hL : ∀ f ∈ L, IsSmoothOfAllOrders f) (e : Fin n × I ↪ κ) (h1 : b ≤ S) (h2 : n ≤ S) :
    HasKhovanskiiBound (DL (cop e L)) fun M => KhovanskiiBound.tw c (max M S) := by
  intro M V _ _ _ hM
  let g := (Module.finBasis ℝ V).equivFunL
  let φ := ((ContinuousLinearEquiv.refl ℝ (κ → ℝ)).prodCongr g).trans
    (ContinuousLinearEquiv.sumPiEquivProdPi ℝ κ (Fin (finrank ℝ V)) fun _ => ℝ).symm
  have sm := smooth_DL_of_sm (sm_of_mem_cop (e.trans (Embedding.inl (β := Fin (finrank ℝ V)))) hL)
  refine cnt_pull φ 1 M _ sm (isOpen_univ.prod isOpen_univ) (fun _ _ => trivial) φ.injective.injOn
    (fun y _ => ⟨φ.differentiableAt, by rw [φ.fderiv]; exact φ.bijective⟩) ?_ fun V' _ _ _ F hF Z hZ => ?_
  · rintro _ (⟨_, ⟨i, rfl⟩ | u, rfl⟩ | ⟨l, rfl⟩)
    · exact ⟨_, .gen (Or.inl ⟨.inl i, rfl⟩), fun _ _ => rfl⟩
    · obtain ⟨i, f, hf, rfl⟩ := mem_cop.1 u
      exact ⟨_, .gen (Or.inr (mem_cop.2 ⟨i, f, hf, rfl⟩)), fun _ _ => rfl⟩
    · exact ⟨_, pol_form _ ((l.comp (.snd ℝ _ _)).comp φ.symm.toContinuousLinearMap), fun y _ =>
        congrArg (fun p : _ × V => l p.2) (φ.symm_apply_apply y).symm⟩
  rcases Z.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact Nat.zero_le _
  obtain ⟨u⟩ := FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq
    (LinearEquiv.ofBijective (fderiv ℝ F z).toLinearMap (hZ z hz).2.2).finrank_eq.symm
  have pu := fun i => hF ((ContinuousLinearMap.proj (φ := fun _ => ℝ) i).comp u.toContinuousLinearMap)
  refine h _ n _ (max M S) (fun i x => u (F x) i) Z (le_max_of_le_right h1) (le_max_of_le_left (by simpa using hM))
    (le_max_of_le_right h2) (fun i => W_of_pol ((pu i).mono (by omega))) fun p hp =>
      ⟨fun i => by rw [(hZ p hp).2.1, map_zero]; rfl, (reg_iff sm pu p).2 ?_⟩
  show Injective (fderiv ℝ (u ∘ F) p)
  rw [u.comp_fderiv]
  exact u.injective.comp (hZ p hp).2.2.1

theorem tw_le {a b x y : ℕ} (h : a ≤ b) (h' : x ≤ y) : KhovanskiiBound.tw a x ≤ KhovanskiiBound.tw b y := (KhovanskiiBound.A.alg_holds.2.2 a b x y).2.1 h h'
theorem tw_add (a b x : ℕ) : KhovanskiiBound.tw a (KhovanskiiBound.tw b x) = KhovanskiiBound.tw (a + b) x := (KhovanskiiBound.A.alg_holds.2.2 a b x x).1
theorem p4 {x : ℕ} (h : 16 ≤ x) : x ^ 4 ≤ 2 ^ x := (KhovanskiiBound.A.alg_holds.2.2 0 0 x x).2.2 h

theorem chainRegularZeroBound_holds : ChainRegularZeroBound := by
  intro I _ _ L b hb hl hL κ _ _ n e S H P h1 h2 h3 hH hP
  have a := p4 (hb.trans h1)
  have c : ∀ T : List (Fin n), Chain b (T.flatMap fun i => L.map (pull fun j => e (i, j))) := fun T => by
    induction T with
    | nil => trivial
    | cons i T ih => exact ((KhovanskiiBound.A.alg_holds.1 κ _ b 0).2.2.2.2.2.2.1
        (((KhovanskiiBound.A.alg_holds.1 I L b 0).2.2.2.2.2.2.1 hL).2.2.2 κ _)).2.2.1 _ ih
  have l : (cop e L).length ≤ S * S := by simpa [cop] using Nat.mul_le_mul h3 (hl.trans h1)
  have s : S * S + S ≤ S ^ 4 := by nlinarith [show S ^ 4 = S * S * (S * S) by ring, show 16 * 16 ≤ S * S by nlinarith]
  exact (KhovanskiiBound.Final.khovanskii_bound_and_counts.1 κ (2 ^ S) (cop e L) H P ⟨by omega, by omega, ((KhovanskiiBound.A.alg_holds.1 κ _ b 0).2.2.2.2.2.2.1 (c _)).2.1 _
    (by omega)⟩ (fun i => W_mono _ (by omega) (hH i)) hP).trans_eq (tw_add 3 1 S)

theorem cls_holds : RegularZeroBoundForClass := by
  intro I _ _ L c b hb hc hL h
  refine ⟨⟨fun {κ} _ _ S L₁ => b ≤ S ∧ Fintype.card κ ≤ S ∧ ∃ n ≤ S, ∃ e : Fin n × I ↪ κ, ∀ f, f ∈ L₁ ↔ f ∈ cop e L,
    hc, ?_⟩, fun κ _ _ e S h1 h2 => ⟨h1, h2, 1, by omega, (Equiv.uniqueProd I (Fin 1)).toEmbedding.trans e,
      fun f => by simp [mem_cop]⟩⟩
  rintro κ _ _ S L₁ ⟨h1, h2, n, h3, e, he⟩
  refine ⟨by omega, h2, fun f hf => (noetherian_cop e hL f ((he f).1 hf)).imp_right fun u j =>
    W_mono _ h1 (W_sub (fun g hg => (he g).2 hg) (u j)), fun S' u => ⟨by omega, by omega, n, by omega, e, he⟩,
    ⟨by omega, by simp only [Fintype.card_option, Fintype.card_sum]; omega, n + n, by omega,
      (((finSumFinEquiv.symm.prodCongr (Equiv.refl I)).trans (Equiv.sumProdDistrib _ _ _)).toEmbedding.trans
        (e.sumMap e)).trans Embedding.some, fun f => ?_⟩,
    fun H P hH => h κ n e S H P h1 h2 h3 fun i => W_sub (fun g hg => (he g).1 hg) (hH i)⟩
  simp only [List.mem_append, List.mem_map, he, mem_cop]
  rw [finSumFinEquiv.surjective.exists, Sum.exists]
  simp only [Embedding.trans_apply, Equiv.coe_toEmbedding, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map,
    Equiv.symm_apply_apply]
  exact or_congr ⟨fun ⟨_, ⟨i, g, u, v⟩, w⟩ => ⟨i, g, u, w ▸ v ▸ rfl⟩, fun ⟨i, g, u, w⟩ => ⟨_, ⟨i, g, u, rfl⟩, w⟩⟩
    ⟨fun ⟨_, ⟨i, g, u, v⟩, w⟩ => ⟨i, g, u, w ▸ v ▸ rfl⟩, fun ⟨i, g, u, w⟩ => ⟨_, ⟨i, g, u, rfl⟩, w⟩⟩

theorem pd_comp_linear_eq (l : ℂ →L[ℝ] ℝ) {f : RealDomainComplexFunction I} (h : SmC f) (j : I) : coordinatePartialDeriv₃ j (fun x => l (f x)) = fun x => l (pdC j f x) :=
  funext fun x => by
    rw [coordinatePartialDeriv₃, HasFDerivAt.fderiv (f := fun x => l (f x))
      (l.hasFDerivAt.comp x ((h 1).differentiable (by simp) x).hasFDerivAt)]; rfl

theorem complexFunctionCalculus_holds : ComplexFunctionCalculus := by
  intro I _ _ L D D' f f'
  have cst : ∀ (d : ℕ) (z : ℂ), HasComplexDegreeLe L d fun _ => z := fun d z => hasComplexDegreeLe_iff_polV.2 fun l => .mono d.zero_le (.const _)
  have mono : ∀ {d d' g}, HasComplexDegreeLe L d g → d ≤ d' → HasComplexDegreeLe L d' g := fun h u => h.imp (W_mono L u) (W_mono L u)
  have add : ∀ {d g g'}, HasComplexDegreeLe L d g → HasComplexDegreeLe L d g' → HasComplexDegreeLe L d (g + g') := fun h u => ⟨add_mem h.1 u.1, add_mem h.2 u.2⟩
  have mul : ∀ {d d' g g'}, HasComplexDegreeLe L d g → HasComplexDegreeLe L d' g' → HasComplexDegreeLe L (d + d') (g * g') := fun h u =>
    hasComplexDegreeLe_iff_polV.2 ((K1_holds _ _).2.2.2.2.2.2 _ _ _ _ (hasComplexDegreeLe_iff_polV.1 h) (hasComplexDegreeLe_iff_polV.1 u))
  refine ⟨cst D, fun u hu => ⟨hu, zero_mem _⟩, fun h => ⟨mono h, add h, mul h, ?_, fun L' u => h.imp (W_sub u) (W_sub u),
    fun α hα => ?_⟩, fun ν F P hF hP => ?_, fun ν _ F => ?_⟩
  · rw [two_mul, pow_add, funext fun x => Complex.sq_norm (f x)]
    exact add_mem (Submodule.mul_mem_mul h.1 h.1) (Submodule.mul_mem_mul h.2 h.2)
  · have a := ((KhovanskiiBound.A.alg_holds.1 I L α D).2.2.2.2.2.2.2 hα).1
    have s : SmC f := fun k => Complex.equivRealProdCLM.comp_contDiff_iff.1 (((a _ h.1).1 k).prodMk ((a _ h.2).1 k))
    exact ⟨s, fun j => ⟨pd_comp_linear_eq Complex.reCLM s j ▸ (a _ h.1).2 j, pd_comp_linear_eq Complex.imCLM s j ▸ (a _ h.2).2 j⟩⟩
  · classical
    have pw : ∀ a k, HasComplexDegreeLe L (k * D) (F a ^ k) := fun a k => by
      induction k with
      | zero => exact cst _ 1
      | succ k ih => rw [pow_succ, add_one_mul]; exact mul ih (hF a)
    have pr : ∀ (s : Finset ν) (m : ν →₀ ℕ), HasComplexDegreeLe L ((∑ a ∈ s, m a) * D) (∏ a ∈ s, F a ^ m a) := fun s m => by
      induction s using Finset.induction_on with
      | empty => exact cst _ 1
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, add_mul]; exact mul (pw a _) ih
    rw [show (fun x => MvPolynomial.eval (fun a => F a x) P) = ∑ m ∈ P.support, (fun _ => P.coeff m) *
      ∏ a ∈ m.support, F a ^ m a from funext fun x => by simp [MvPolynomial.eval_eq]]
    exact Finset.sum_induction _ _ (fun _ _ => add) (cst _ 0) fun m hm => mono (mul (cst 0 _) (pr _ m))
      ((zero_add _).le.trans (Nat.mul_le_mul_right D ((MvPolynomial.le_totalDegree hm).trans hP)))
  obtain ⟨L', hL⟩ : ∃ L' : List (Fn I), ∀ g, g ∈ L' ↔ g ∈ L ∨ ∃ a, g = (fun x => (F a x).re) ∨ g = fun x => (F a x).im :=
    ⟨L ++ Finset.univ.toList.flatMap fun a => [fun x => (F a x).re, fun x => (F a x).im], fun g => by simp⟩
  have sub := fun u (h : u ∈ L) => (hL u).2 (Or.inl h)
  refine ⟨L', fun g => (hL g).1, sub, fun a => ⟨W_of_pol (.gen (Or.inr ((hL _).2 (Or.inr ⟨a, Or.inl rfl⟩)))),
    W_of_pol (.gen (Or.inr ((hL _).2 (Or.inr ⟨a, Or.inr rfl⟩))))⟩, fun h hF g hg => ?_⟩
  rcases (hL g).1 hg with u | ⟨a, rfl | rfl⟩
  · exact (h g u).imp_right fun v j => W_sub sub (v j)
  · exact ⟨fun k => Complex.reCLM.contDiff.comp ((hF a).1 k), fun j => (pd_comp_linear_eq Complex.reCLM (hF a).1 j).symm ▸ ((hF a).2 j).1⟩
  · exact ⟨fun k => Complex.imCLM.contDiff.comp ((hF a).1 k), fun j => (pd_comp_linear_eq Complex.imCLM (hF a).1 j).symm ▸ ((hF a).2 j).2⟩

end SiegelEffective.AV
