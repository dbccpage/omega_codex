import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThetaForms.Slice.TaylorCoefficients
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.ThetaForms.Slice.CoordinateSubspaces

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta
open Filter Topology GaussianFoundations Maass RankTwoForms Half Lam Matrix
open scoped NNReal Kronecker

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {κ : Type} {R : ℕ} {τ r : ℝ}

structure Store (L : Jets K Hs) (M : Jets K AffineLeaf) (E : ∀ i, Finset (L.Idx i)) (r : ℝ) where
  disjoint : Disjoint M.chart.sites L.chart.sites
  C (i) : Finset (M.Idx i)
  pair (i) : M.Idx i → L.Idx i × (Fin 3 →₀ ℕ)
  image : ∀ᶠ i in σ.𝒰, (C i).image (pair i) = E i ×ˢ exponents (expo r i)

namespace Store

variable {L : Jets K Hs} {M : Jets K AffineLeaf} {E : ∀ i, Finset (L.Idx i)} (X : Store L M E r) {t : M.Fun}

theorem pair_mem : ∀ᶠ i in σ.𝒰, ∀ u ∈ X.C i, (X.pair i u).2 ∈ exponents (expo r i) :=
  X.image.mono fun _ e _ m => (Finset.mem_product.1 (e ▸ Finset.mem_image_of_mem _ m)).2

def ord (z : Hs) (i : σ) (f : AffineLeaf → Cl) (w : L.Idx i) (x : M.Idx i × L.Idx i) : Cl :=
  L.jet i z (if x.1 ∈ X.C i ∧ (X.pair i x.1).1 = w then fibreCoeff (X.pair i x.1).2 f else 0) x.2

theorem exists_reads (z) : ∃ Φ : M.Fun → Bop K, M.Reads X.disjoint (fun t => M.keep X.C * Φ t) (X.ord z) := by
  obtain ⟨m, A, a, h⟩ := M.exists_picks (n := fun i => 2 * σ.N i + expo r i) (by ordinary) (z, 0)
  let e (i u) := if u ∈ X.C i then (X.pair i u).2 else 0
  obtain ⟨b, k⟩ := Jets.Reads.combine (fun k => M.reads_app X.disjoint L.chart_one (a k) (z, 0))
    (fun i f w x => if (X.pair i x.1).1 = w then L.jet i z (fibreCoeff (e i x.1) f) x.2 else 0) (by
      filter_upwards [h, X.pair_mem] with i h l x
      obtain ⟨k, v, h⟩ := h ((L.deg i x.2).sumElim (upIdx (e i x.1))) (by
        rw [Finsupp.degree_eq_sum]
        refine (Fintype.sum_sum_type _).trans_le (add_le_add ?_ ?_)
        · exact Finset.sum_le_card_nsmul _ _ _ fun v _ => (L.deg_lt i x.2 v).le
        refine (Finsupp.degree_eq_sum (upIdx (e i x.1))).ge.trans ?_
        rw [degree_upIdx]; unfold e; split_ifs with m; exacts [(mem_exponents.1 (l _ m)).le, by simp])
      exact ⟨k, (v, (X.pair i x.1).1), fun 𝕜 f p w => if_congr .rfl ((h f).trans (coeff_eq_boxCoeff p ..)) rfl⟩) .one
  have k := k.mul ((ordinary_indicator X.C).kronecker .one)
  rw [ordOp_kronecker_one (ordOp_eq_one.1 L.chart_one) _ (ordinary_indicator X.C)] at k
  refine ⟨_, k.congr (.of_forall fun i _ f _ w x => ?_)⟩
  rw [one_mulVec, ← diagonal_one, diagonal_kronecker_diagonal, mulVec_diagonal, ord, ite_and]
  split_ifs <;> simp [e, Jets.jet, *]

def jet (t : M.Fun) (z : Hs) : Bop K := M.keep X.C * (X.exists_reads z).choose t

theorem reads (z) : M.Reads X.disjoint (X.jet · z) (X.ord z) := (X.exists_reads z).choose_spec

theorem bdd (b : M.Bdd (R + 1) τ t) : L.Bdd R τ (X.jet t) :=
  Jets.Reads.spanned X.reads b (.of_forall fun _ _ m _ _ => by
    simp only [ord]; split_ifs; exacts [⟨_, fibreCoeff_mem_sec m _, rfl⟩, ⟨0, zero_mem _, rfl⟩])

def map : M.Fun →ₗ[(Bop K)ᵐᵒᵖ] L.Fun where
  toFun t := .mk (X.jet t) fun _ => (t.exists_bdd _).imp fun _ => X.bdd
  map_add' s t := Jets.Fun.ext fun z => (X.reads z).map_add s t
  map_smul' a t := Jets.Fun.ext fun z => (X.reads z).map_smul a t

theorem keep_map (t z) : M.keep X.C * X.map t z = X.map t z := (mul_assoc ..).symm.trans (congrArg (· * _) (M.keep_mul_keep _))

theorem map_left {x : Bop K} {S} (o : x.On S) (p : Disjoint S M.chart.sites) (q : Disjoint S L.chart.sites) (t) :
    X.map (M.left x t) = L.left x (X.map t) :=
  Jets.Fun.ext fun z => ((X.reads z).map_left o p q t).trans ((Jets.Off.of_on o q).left_apply (X.map t) z).symm

theorem app_map {A} (a : IsOper A) (t) : L.app A (X.map t) = X.map (M.app (fun i => onBase (expo r i) (A i)) t) := by
  refine DFunLike.coe_injective (Jets.Takes.app_eq ⟨⊥, fun R => (t.exists_bdd (R + 1)).imp fun τ b => ?_⟩ a)
  let B : Fin 2 → σ → (AffineLeaf → Cl) → AffineLeaf → Cl := ![fun _ f => f, fun i => onBase (expo r i) (A i)]
  have o : ∀ k, IsOper (B k) := Fin.forall_fin_two.2 ⟨.id, isOper_onBase r a⟩
  rw [show ![⇑(X.map t), _] = fun k => ⇑(X.map (M.app (B k) t)) by ext1 k; fin_cases k <;> simp [B]]
  refine Jets.Reads.spanned (fun p : Fin 2 × Hs => (X.reads p.2).app (o p.1)) b ?_
  obtain ⟨𝕜, l⟩ := a.linear
  filter_upwards [l, X.pair_mem] with i l e f m w u
  refine ⟨_, ⟨if u ∈ X.C i ∧ (X.pair i u).1 = w then fibreCoeff (X.pair i u).2 f else 0, ?_, rfl⟩, funext₂ fun ⟨k, z⟩ v => congrArg (L.jet i z · v) ?_⟩
  · split_ifs; exacts [fibreCoeff_mem_sec m _, zero_mem _]
  fin_cases k; rfl
  dsimp [B]; split_ifs with h; exacts [(fibreCoeff_onBase (e u h.1) ..).symm, (l _ le_rfl).zero]

theorem taylor_map (z η t) : L.app (fun i => taylorPoly (expo η i) z) (X.map t) = X.map (M.app (fun i => boxPoly (expo η i) (expo r i) z) t) := by
  have o : IsOper fun i : σ => taylorPoly (expo η i) z := by ordinary
  rw [X.app_map o, Jets.app_congr (isOper_boxPoly η r z) (isOper_onBase r o) (.of_forall fun _ _ h => boxPoly_eq h ..)]

theorem box_eq_zero (h : X.map t = 0) (z η y) : L.keep E * M.app (fun i => boxPoly (expo η i) (expo r i) z) t y = 0 := by
  obtain ⟨m, A, a, p⟩ := L.exists_picks (.expo η) z
  have o := M.ordinary_jet_monomialAt ((IsCount.expo η).add (.expo r)) y (z, 0)
    (fun i (d : Jet Hs (expo η i) × Jet (Fin 3 → Cl) (expo r i)) => d.1.1.sumElim d.2.1) fun i d => by
      have := add_le_add d.1.2.le d.2.2.le
      simp only [Finsupp.degree_eq_sum] at this ⊢; exact (Fintype.sum_sum_type _).trans_le this
  obtain ⟨b, k⟩ := Jets.Reads.combine (fun k => (X.reads z).app (isOper_onBase r (a k)))
    (fun i f w (e : (Jet Hs (expo η i) × Jet (Fin 3 → Cl) (expo r i)) × E i) =>
      if e.2.1 = w then MvPowerSeries.coeff (e.1.1.1.sumElim e.1.2.1) (taylor ((z, 0) : AffineLeaf) f) else 0) (by
      filter_upwards [p, X.image] with i p q ⟨⟨d, e, l⟩, w⟩
      obtain ⟨e, rfl⟩ := upIdx.surjective e
      have l : e ∈ exponents (expo r i) := by simpa using l
      obtain ⟨k, v, p⟩ := p d.1 d.2.le
      obtain ⟨u, m, q⟩ := Finset.mem_image.1 (q ▸ Finset.mk_mem_product w.2 l)
      refine ⟨k, (u, v), fun 𝕜 f h w' => ?_⟩
      simp only [ord, m, q, true_and, fibreCoeff_onBase l]
      split_ifs; exacts [(p _).trans (coeff_eq_boxCoeff h ..).symm, by simp [Jets.jet]])
    (o.kronecker (Ordinary.one.submatrix (fun i (w : L.Idx i) => w) fun i (w : E i) => w.1))
  have j := (M.reads_app X.disjoint L.chart_one (isOper_boxPoly η r z) y).mul (Ordinary.one.kronecker (ordinary_indicator E))
  rw [ordOp_one_kronecker (ordOp_eq_one.1 M.chart_one) _ (ordinary_indicator E)] at j
  refine (j.unique (k.congr (.of_forall fun i 𝕜 f h w x => ?_)) t).trans (Finset.sum_eq_zero fun k _ => ?_)
  swap
  · change _ * X.map _ z = 0
    simp [← X.app_map (a k), h]
  obtain ⟨_, q⟩ := Jet.exists_has ((z, 0) : AffineLeaf)
  have e := (HasTaylor.sum (s := .univ) fun (d : Jet Hs (expo η i)) _ => HasTaylor.sum (s := .univ) fun (e : Jet (Fin 3 → Cl) (expo r i)) _ =>
    ((isFn_monomialAt q (d.1.sumElim e.1)).hasTaylor y).smul (MvPowerSeries.coeff (d.1.sumElim e.1) (taylor ((z, 0) : AffineLeaf) f))).eq
  conv_lhs => rw [← diagonal_one, diagonal_kronecker_diagonal, mulVec_diagonal, Jets.jet, show taylor y (boxPoly _ _ z f) = _ from e]
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_prod_type_right]
  by_cases m : x.2 ∈ E i
  · rw [Fintype.sum_eq_single (⟨_, m⟩ : E i) fun v n => by simp [one_apply_ne (Subtype.val_injective.ne n).symm]]
    simp [m, Fintype.sum_prod_type, Jets.jet, mul_comm]
  · simp [m, fun v : E i => one_apply_ne (α := Cl) (ne_of_mem_of_not_mem v.2 m).symm]

end Store
end SteinbergRankThree.Coordinates.Theta
