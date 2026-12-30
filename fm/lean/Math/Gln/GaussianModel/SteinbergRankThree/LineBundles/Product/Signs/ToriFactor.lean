import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Multiplicativity
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Product.Signs.TwistedSectionDimensions

noncomputable section
namespace SteinbergRankThree.Bundles
open GaussianFoundations Maass RankTwoForms Half Lam Filter MeasureTheory Function
open scoped NNReal

variable [Datum] [TatePeriod] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {I J : Type} [Fintype I] [Fintype J]

theorem Pieces.Lattices.size_vertical {V : Type} [AddCommGroup V] [Module (Bop K)ᵐᵒᵖ V] {φ : (weights I).S →+* Module.End (UnitBallSubring₆ K) V} {A : Pieces φ}
    (h : A.Lattices) {e} (ρ : Curves.State (weights I) (UnitBallSubring₆ K) e) {a b : (weights I).nef} {δ} (w : b - a = (weights I).wt δ) :
    ρ.size (A.mod.quot (uniformizerPowWeight I 1 + b) b) = ρ.size (A.mod.quot (uniformizerPowWeight I 1 + a) a) := by
  have z (n) (a : (weights I).nef) : a.1 - (uniformizerPowWeight I n + a : (weights I).nef) = (weights I).wt (constant I n) := (sub_add_cancel_right ..).trans (neg_neg _)
  have t {a b c : (weights I).nef} {δ ε} (u : b - a = (weights I).wt δ) (v : c - b = (weights I).wt ε) : c - a = (weights I).wt (ε + δ) := by
    rw [map_add, ← u, ← v, sub_add_sub_cancel]
  wlog p : 0 ≤ δ generalizing a b δ
  · obtain ⟨n, l⟩ := δ.2.exists_le
    exact (this (t (z n a) w) fun g z => neg_le_iff_add_nonneg.1 (neg_le_of_abs_le (l g z))).trans (this (z n a) (constant_nonneg n)).symm
  have l {a b : (weights I).nef} {δ} (p : 0 ≤ δ) (w : b - a = (weights I).wt δ) : (A.shift a).obj ≤ (A.shift b).obj :=
    fun _ => A.mono p ((add_sub_add_right_eq_sub ..).trans w)
  have add {a b c : (weights I).nef} {δ ε} (p : 0 ≤ δ) (q : 0 ≤ ε) (u : b - a = (weights I).wt δ) (v : c - b = (weights I).wt ε) :=
    (A.presents_quot p u).size_add (A.presents_quot (add_nonneg q p) (t u v)) (A.presents_quot q v) (l p u) (l q v) ρ (h.mod.good p u)
      (h.mod.good (add_nonneg q p) (t u v)) (h.mod.good q v)
  have v : (uniformizerPowWeight I 1 + b).1 - (uniformizerPowWeight I 1 + a).1 = _ := (add_sub_add_left_eq_sub ..).trans w
  have := ((A.presents_quot p v).of_map (f := mulPower K V (1 : ℕ)) (fun _ _ _ _ => (integral_linear_map_smul_operator ..).symm) (fun _ _ _ => (map_eq_zero_iff _ (mulPower_injective _)).1)
    (l p w) (fun _ => (h.deep 1 _).trans (congrArg _ (add_assoc ..).symm)) fun _ => (h.deep 1 _).trans (congrArg _ (add_assoc ..).symm)).size_eq
    (A.presents_quot p w) (h.mod.good p w) ρ
  linarith [add p (constant_nonneg 1) v (z 1 b), add (constant_nonneg 1) p (z 1 a) w]

variable [AdicField σ K] {τ : Twist K} (f : RealForm) (ε : I → ℤˣ) (u : J ⊕ Unit ≃ I)

section

variable {P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂ : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
  [Leaf P₁] [TopologicalSpace H₁] [MeasureSpace H₁] [Group Γ₁] [MulAction Γ₁ P₁] [MulAction Γ₁ H₁]
  [Leaf P₂] [TopologicalSpace H₂] [MeasureSpace H₂] [Group Γ₂] [MulAction Γ₂ P₂] [MulAction Γ₂ H₂]
  [IsLamination P Γ H] [IsLamination P₁ Γ₁ H₁] [IsLamination P₂ Γ₂ H₂]
  {e : Factors P Γ H P₁ Γ₁ H₁ P₂ Γ₂ H₂} {L : Label K P Γ H} {L₁ : Label K P₁ Γ₁ H₁} {L₂ : Label K P₂ Γ₂ H₂} {X : τ.Over L I} {X₁ : τ.Over L₁ J}

private theorem isTensor (h : IsProduct e L L₁ L₂) (r : τ.Regular) {X : τ.Setup L I} {X₁ : τ.Setup L₁ J} {Y : τ.Setup L₂ Unit}
    (m₁ : ∀ a k, X.y (u (.inl a)) k = e.proj.character (X₁.y a k)) (m₂ : ∀ a k, X.y (u (.inr a)) k = e.symm.proj.character (Y.y a k))
    (c₁ : ∀ a, X.copy (u (.inl a)) = X₁.copy a) (c₂ : ∀ a, X.copy (u (.inr a)) = Y.copy a) {S : Set Site} (c : S.Countable) (s : L₁.allSites ⊆ S)
    (l : ∀ a, X₁.copy a '' τ.sites ⊆ S) (d : Disjoint L₂.allSites S) (k : ∀ a, Disjoint (Y.copy a '' τ.sites) S) {j j₁ j₂ ρ ρ₁ ρ₂} (f₁ : IsNefApproximable j₁ ρ₁)
    (f₂ : IsNefApproximable j₂ ρ₂) (ej : Cocycle.Same j (e.cocycle j₁ j₂)) (eρ : Akin ρ (e.weight ρ₁ ρ₂)) {n : I →₀ ℕ} {n₁ : J →₀ ℕ} {n₂ : Unit →₀ ℕ}
    (e₁ : ∀ a, n (u (.inl a)) = n₁ a) (e₂ : ∀ a, n (u (.inr a)) = n₂ a) : h.IsTensor S (X.lat j ρ n) (X₁.lat j₁ ρ₁ n₁) (Y.lat j₂ ρ₂ n₂) := by
  replace f₁ := f₁.mul (X₁.isFair_cocycle_weight τ.margin)
  replace f₂ := f₂.mul (Y.isFair_cocycle_weight τ.margin)
  have t := IsProduct.IsTensor.twist (h := h) (X := X) (X₁ := X₁) (X₂ := Y) ⟨L₁.actsOff c s, s, L₁.stableOff_lat s, L₂.offLat_lat f₂ c d, h.map_slices f₁ f₂ c s d⟩
    r u ⟨c₁, fun a k z => congr($(m₁ a k) z)⟩ ⟨c₂, fun a k z => congr($(m₂ a k) z)⟩ l d k n
  simp only [e₁, e₂, Finsupp.equivFunOnFinite_symm_coe] at t
  rw [Twist.Setup.lat, L.lat_congr (ej.mul (.refl _)) (eρ.mul (.refl _))]
  refine (congrArg₂ (fun j ρ => h.IsTensor S (X.twist (L.lat j ρ) n) _ _) ?_ ?_).mpr t
  · change e.proj.cocycle j₁ * e.symm.proj.cocycle j₂ * _ = e.proj.cocycle _ * e.symm.proj.cocycle _
    simp only [Twist.Setup.cocycle, ← u.prod_comp, Fintype.prod_sum_type, m₁, m₂, map_mul, map_prod]; rw [mul_mul_mul_comm]; rfl
  · change e.proj.weight ρ₁ * e.symm.proj.weight ρ₂ * _ = e.proj.weight (ρ₁ * _) * e.symm.proj.weight (ρ₂ * _)
    simp only [Twist.Setup.weight, ← u.prod_comp, Fintype.prod_sum_type, m₁, m₂, map_mul, map_prod]; rw [mul_mul_mul_comm]; rfl

open Twist Over in
theorem Twist.Over.size_remove (h : IsProduct e L L₁ L₂) (Y : τ.Setup L₂ Unit) (m₁ : X.Above X₁ e.proj fun a => u (.inl a))
    (m₂ : ∀ a k, X.setup.y (u (.inr a)) k = e.symm.proj.character (Y.y a k)) (c₁ : ∀ a, X.copy (u (.inl a)) = X₁.copy a)
    (c₂ : ∀ a, X.copy (u (.inr a)) = Y.copy a) {p p₁ j j₁ j₂ ρ ρ₁ ρ₂} (g : IsGood p j ρ) (g₁ : IsGood p₁ j₁ ρ₁) (g₂ : IsNefApproximable j₂ ρ₂) (s : X.Slow j) (s₁ : X₁.Slow j₁)
    (o : (weights I).nef) (ej : (j * (X.map.line o.1.1).cocycle 1).Same (e.cocycle j₁ j₂)) (eρ : Akin (ρ * (X.map.line o.1.1).weight 1) (e.weight ρ₁ ρ₂))
    {n : ℕ} (n₁ : ∀ a, o.1.2 (u (.inl a)) = 0) (n₂ : ∀ a, o.1.2 (u (.inr a)) = n) :
    (f.state K ε (Finset.univ.toList.map fun a => u (.inl a))).size ((X.pieces g).mod.quot (uniformizerPowWeight I 1 + o) o) =
      rlen (Y.lat j₂ ρ₂ (.single () n)) (deep 1 (Y.lat j₂ ρ₂ (.single () n))) * f.number (fun a => ε (u (.inl a))) (X₁.pieces g₁).mod := by
  classical
  let S := L₁.allSites ∪ ⋃ a, X₁.copy a '' τ.sites
  have c : S.Countable := (L₁.countable.union L₁.chart.sites.countable_toSet).union (Set.countable_iUnion fun _ => τ.countable.image _)
  have l (a : J) : X₁.copy a '' τ.sites ⊆ S := fun _ m => .inr (Set.mem_iUnion.2 ⟨a, m⟩)
  have v (a : I) := Set.disjoint_union_right.1 (h.allSites ▸ X.avoid a)
  have d : Disjoint L₂.allSites S := h.disjoint.symm.union_right (Set.disjoint_iUnion_right.2 fun a => c₁ a ▸ (v _).2.symm)
  have k (b : Unit) : Disjoint (Y.copy b '' τ.sites) S := c₂ b ▸ (v _).1.union_right (Set.disjoint_iUnion_right.2 fun a => c₁ a ▸ X.apart (by simp))
  have U := X₁.uses g₁ s₁ c Set.subset_union_left l
  let F := weightsHom fun a => u (.inl a)
  have t (a : (weights J).nef) : h.IsTensor S (X.obj j ρ (o + F.φ a)) (X₁.obj j₁ ρ₁ a) (Y.lat j₂ ρ₂ (.single () n)) := by
    have r : X.map.line (o.1 + F.φ a).1 = X.map.line o.1.1 + e.proj.line (X₁.map.line a.1.1) := (X.map.line.map_add ..).trans (congrArg _ (m₁.line _))
    have q i : (F.φ a).2 i = ∑ b, if i = u (.inl b) then a.1.2 b else 0 :=
      (congrFun (Map.wt_snd _ (Map.tame_pull _ _) _ a.1) i).trans (by simp [Pi.single_apply])
    refine isTensor u h X.regular m₁.y m₂ c₁ c₂ c Set.subset_union_left l d k (g₁.isNefApproximable_of_isGood.mul ((X₁.map.nef a.2.1).isFair_of_nef 1)) g₂ ?_ ?_
      (fun i => congrArg Int.toNat ((congrArg₂ (· + ·) (n₁ i) (q _)).trans (by simp))) fun i => (congrArg Int.toNat (congrArg₂ (· + ·) (n₂ i) (q _))).trans (by simp)
    · rw [r, Line.add_cocycle, ← mul_assoc]; exact (ej.mul (.refl _)).trans fun _ => .of_forall fun _ => funext fun _ => mul_right_comm ..
    · rw [r, Line.add_weight, ← mul_assoc]; exact (eρ.mul (.refl _)).trans (.of_eq (.of_forall fun _ _ _ => mul_right_comm ..))
  have z : o.1 - (uniformizerPowWeight I 1 + o).1 = (weights I).wt (constant I (1 : ℕ)) := (sub_add_cancel_right ..).trans (neg_neg _)
  have one := constant_nonneg (I := I) 1
  rw [f.size_comap ε (X.flat g s) _ _ one z, rlen, ← relLength_map_eq (f := L₂.family) DFunLike.coe_injective, map_deep]
  refine .trans (.symm ?_) (U.size_tensor _ ⟨(t 0).off, (t 0).off.deep 1, (deep_mono zero_le_one le_rfl).trans_eq (deep_zero _), 1, le_rfl⟩)
  refine ((Pieces.presents_modulo (U.tensor _) (U.tensor _)).of_map (A := ((X.pieces g).shift o).comap F) (B := ((X.pieces g).shift (uniformizerPowWeight I 1 + o)).comap F)
    (f := h.slices) (fun _ _ m => slice_act h m₁ c₁ (X.only_obj m)) (fun _ _ _ => (map_eq_zero_iff _ h.slices_injective).1)
    (fun _ => (X.pieces g).mono one ((add_sub_add_right_eq_sub ..).trans z)) (fun a => (t a).eq) fun a => ?_).size_eq
    (((X.pieces g).presents_quot one z).comap F) (((X.flat g s).good one z).comap F) _
  change (X.obj j ρ (uniformizerPowWeight I 1 + o + F.φ a)).map _ = tensorOff ..
  rw [add_assoc, ← X.deep_obj, map_deep, (t a).eq, U.acts.tensor_deep, Nat.cast_one]

end

def standard (a : I) (n c : ℕ) : (weights I).nef := ⟨(power I).pull a (n • ⟨_, tame_of_mem_powers (line_mem_powers _)⟩) + c • .pencil a,
  add_mem ⟨Map.nef _ ((nef_line _).nsmul n), le_rfl⟩ (nsmul_mem ((weights I).net_nef (.pencil a)) c)⟩

theorem standard_fst (a : I) (n c) : (standard a n c).1.1.1 = n • ((power I).map a).line ((polar _ _).line _) := by simp [standard]; rfl
theorem standard_snd [DecidableEq I] (a : I) (n c b) : (standard a n c).1.2 b = if b = a then (c : ℤ) else 0 :=
  (zero_add _).trans (by simp [Pi.single_apply])

variable {A : Type} [Fintype A] [DecidableEq A] [DecidableEq I] [DecidableEq J] {Z : τ.Stage I} {Z₁ : τ.Stage J}

structure Twist.Stage.Row.Drops (R : Z.Row A) (R₁ : Z₁.Row A) (u : J ⊕ Unit ≃ I) : Prop where
  copy (a : J) : Z.copy (u (.inl a)) = Z₁.copy a
  active (a : J) : R.active (u (.inl a)) = R₁.active a
  label : R₁.label = R.label

variable {u} in
theorem Twist.Stage.Row.Drops.size_standard [τ.Sound] {R : Z.Row A} {R₁ : Z₁.Row A} (h : R.Drops R₁ u) {w : A → ℝ} {r : Sheaf σ A} (n c : ℕ) (p : 0 ≤ w (R.active (u (.inr ())))) :
    let w' := w + Pi.single (R.active (u (.inr ()))) (2 * n : ℝ)
    ∀ (g : IsGood (polar _ _) (Sheaf.cocycle _ w) (Sheaf.weight _ w r)) (g₁ : IsGood (polar _ _) (Sheaf.cocycle _ w') (Sheaf.weight _ w' r)),
      R.toOver.Slow (Sheaf.cocycle _ w) → R₁.toOver.Slow (Sheaf.cocycle _ w') → (f.state K ε (Finset.univ.toList.map fun a => u (.inl a))).size
        ((R.toOver.pieces g).mod.quot (uniformizerPowWeight I 1 + standard (u (.inr ())) n c) (standard (u (.inr ())) n c)) =
          τ.hilbert n c * f.number (fun a => ε (u (.inl a))) (R₁.toOver.pieces g₁).mod := by
  intro w' g g₁ s s₁
  let v : J × Fin 2 ⊕ Fin 2 ≃ I × Fin 2 := ((Equiv.sumCongr (.refl _) (Equiv.punitProd _).symm).trans (Equiv.sumProdDistrib ..).symm).trans (u.prodCongr (.refl _))
  have P := isProduct_factors (Equiv.sumEmpty A Empty) v R.apart_all R₁.apart_all (τ.apart_square (Z.copy (u (.inr ())))) (congrFun h.label)
    (fun b => congrArg (τ.torus b.2).copy (h.copy b.1).symm) (·.elim) fun _ => rfl
  have split {M : Type} [CommMonoid M] (x : A → M) (y : I × Fin 2 → M) {i : σ} (e : ∀ a, expo (w' a) i = expo (w a) i + if a = R.active (u (.inr ())) then 2 * (n * expo 1 i) else 0) :
      (∏ a, x a ^ expo (w a) i) * (∏ b, y b ^ expo 1 i) * ((x (R.active (u (.inr ()))) ^ 2 * ∏ k, y (v (.inr k))) ^ n) ^ expo 1 i =
        (∏ a, x a ^ expo (w' a) i) * (∏ b, y (v (.inl b)) ^ expo 1 i) * ((∏ k, y (v (.inr k))) ^ expo 1 i) ^ (n + 1) := by
    simp only [e, pow_add, Finset.prod_mul_distrib, pow_ite, pow_zero, Fintype.prod_ite_eq', ← v.prod_comp, Fintype.prod_sum_type, Finset.prod_pow, mul_pow, ← pow_mul,
      pow_one, mul_comm (expo 1 i), mul_assoc]; ac_rfl
  have e : ∀ᶠ i : σ in σ.𝒰, ∀ a, expo (w' a) i = expo (w a) i + if a = R.active (u (.inr ())) then 2 * (n * expo 1 i) else 0 := by
    filter_upwards [scaledExponent_add (t := 2 * n) p (by positivity), eventually_exponent_nat_mul (2 * n) 1] with i x y a
    split <;> simp_all [w', mul_assoc]
  rw [← τ.realRelLength_squareLat_eq_hilbert (Z.copy (u (.inr ())))]
  refine Twist.Over.size_remove (X := R.toOver) (X₁ := R₁.toOver) f ε u P (τ.square _) ⟨fun z => ProductGroup.ext (fun a => congrArg (ProductGroup.x z) (h.active a)) fun _ => rfl,
    fun z => Pt.ext (fun a => congrArg (Pt.x z) (h.active a)) fun _ => rfl, fun z => Tr.ext (fun a => congrArg (Tr.x z) (h.active a)) fun _ => rfl⟩ (fun _ _ => rfl)
    h.copy (fun _ => rfl) g g₁ (((polar _ _).isGood one_pos).isNefApproximable_of_isGood.pow _) s s₁ _ (fun γ => e.mono fun i e => funext fun z => ?_) (.of_eq (e.mono fun i e x z => ?_))
    (by simp [standard_snd]) (by simp [standard_snd])
  · have := split (fun a => ((Pt.x z a).factor (unitMat (ProductGroup.x γ a))⁻¹)⁻¹ ^ 3) (fun b => Torus.polarisation.factor (ProductGroup.y γ b) (Pt.y z b)) e
    simp only [← pow_mul _ 3] at this
    simp only [Cocycle.mul_apply, standard_fst, map_nsmul, Line.cocycle_toFun, Line.factor_nsmul, Factors.cocycle_apply, Cocycle.pow_apply, Map.line_apply_factor,
      Polarisation.line_factor, Polarisation.cocycle_toFun, Polarisation.pi_factor, Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_empty, one_mul]
    exact this
  · have o (μ : ProductLine A (I × Fin 2)) : (n • μ).ω x z = μ.ω x z ^ n := by rw [Line.ω, Line.log_nsmul, mul_comm, NNReal.rpow_mul_natCast]; rfl
    simp only [Pi.mul_apply, standard_fst, map_nsmul, Line.weight, o, Factors.weight, Pi.pow_apply, Map.ω_line, ω_line, Polarisation.weight, polar_ω,
      Fintype.prod_unique, Fintype.prod_empty, one_mul]
    have m (a b c : ℝ≥0) : a * r i (Tr.x x) (Pt.x z) * b * c = a * b * c * r i (Tr.x x) (Pt.x z) := by ring
    exact (m ..).trans ((congrArg (· * _) (split (fun a => canon (Pt.x z a)) (fun b => Torus.theta (Pt.y z b)) e)).trans (m ..).symm)

end SteinbergRankThree.Bundles
