import Gln.Reciprocity.FontaineMazur.Automorphy.HasseWeil.SerreGammaFactor.HodgeTate.Trace
import Gln.Reciprocity.FontaineMazur.Local.HodgeTate.FontaineExteriorWeights

open Filter Topology TensorProduct Matrix FontaineMazurTheory.Local.Hodge

namespace FontaineMazurTheory.Automorphy.Serre.Tate

variable {k L A B C G : Type} [Field k] [Field L] [Algebra k L] [CommRing A] [Field B] [Algebra k B] [Field C] [Group G] [TopologicalSpace G]
  [MulSemiringAction G C] (α : G →* B ≃ₐ[k] B) (ν : G →* k) (ι : A →+* B) (θ : A →+* C) (σ : G → A →+* A) (t : A) (q : k →+* A) (s : L →+* A)
  (j : L →+* C) (χ : G →* C) {r : ℕ} (ρ : G → Matrix (Fin r) (Fin r) L)

structure HasSection : Prop extends IsFontaine α ν ι θ σ t q where
  linear : ∀ c, s (algebraMap k L c) = q c
  residue : ∀ y, θ (s y) = j y
  character : ∀ g, j (algebraMap k L (ν g)) = χ g
  smooth : ∀ y, ∀ᶠ g in 𝓝 1, σ g (s y) = s y
  algebraic : ∀ c : C, (∀ᶠ g : G in 𝓝 1, g • c = c) → ∃ y, j y = c

def IsPeriod (y : Fin r → B) : Prop := ∀ᶠ g in 𝓝 1, ∀ i, ∑ l, ι (s (ρ g i l)) * α g (y l) = y i

namespace HasSection

variable {α ν ι θ σ t q s j χ ρ} (F : HasSection α ν ι θ σ t q s j χ)
include F

theorem residue_zpow (g : G) (n : ℤ) : θ (q (ν g ^ n)) = χ g ^ n := by rw [← F.linear, F.residue, map_zpow₀, map_zpow₀, F.character]

theorem isEigenvector {n : ℤ} {x : Fin r → A} (period : IsPeriod α ι s ρ fun l => ι t ^ n * ι (x l)) :
    IsEigenvector χ (fun g => (ρ g).map j) n fun l => θ (x l) := period.mono fun g eq i => by
  have act : α g (ι t) = (algebraMap k B (ν g))⁻¹ * ι t := by simpa using F.period g⁻¹
  have nz : algebraMap k B (ν g) ^ n ≠ 0 := zpow_ne_zero _ ((map_ne_zero _).2 (IsFontaine.character_ne_zero ν g))
  have : ∑ l, s (ρ g i l) * σ g (x l) = q (ν g ^ n) * x i := F.injective <| mul_left_cancel₀ (zpow_ne_zero n F.ne_zero) <| by
    beta_reduce at eq
    rw [map_mul, mul_left_comm, ← eq i]
    simp only [map_sum, Finset.mul_sum, map_mul, map_zpow₀, act, F.commutes, F.ι_act, mul_zpow, _root_.inv_zpow]
    exact Finset.sum_congr rfl fun _ _ => by field_simp
  simpa [F.residue, F.θ_act, F.residue_zpow] using congrArg θ this

theorem isPeriod_sum {Y : Fin r → Fin r → B} (period : ∀ p, IsPeriod α ι s ρ (Y p)) (y : Fin r → L) :
    IsPeriod α ι s ρ fun l => ∑ p, ι (s (y p)) * Y p l := by
  filter_upwards [eventually_all.2 period, eventually_all.2 fun p => F.smooth (y p)] with g eq fixed i
  simp only [map_sum, map_mul, F.ι_act, fixed, Finset.mul_sum]
  refine Finset.sum_comm.trans (Finset.sum_congr rfl fun p _ => ?_)
  rw [← eq p i, Finset.mul_sum]
  simp only [mul_left_comm]

theorem exists_periods {D : Set (B ⊗[k] (Fin r → L))} (span : Submodule.span B D = ⊤)
    (fixed : ∀ d ∈ D, ∀ᶠ g in 𝓝 1, TensorProduct.map (α g).toAlgHom.toLinearMap ((ρ g).mulVecLin.restrictScalars k) d = d) :
    ∃ Y : Matrix (Fin r) (Fin r) B, Y.det ≠ 0 ∧ ∀ p, IsPeriod α ι s ρ (Y p) := by
  let f : L →ₐ[k] B := ⟨ι.comp s, fun c => (congrArg ι (F.linear c)).trans (F.commutes c)⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : B ⊗[k] (Fin r → L) →ₗ[B] Fin r → B, ∀ b v i, μ (b ⊗ₜ v) i = b * ι (s (v i)) :=
    ⟨(f.toLinearMap.compLeft _).liftBaseChange B, fun _ _ _ => rfl⟩
  have key d : ∀ᶠ g in 𝓝 1, ∀ i, ∑ l, ι (s (ρ g i l)) * α g (μ d l) =
      μ (TensorProduct.map (α g).toAlgHom.toLinearMap ((ρ g).mulVecLin.restrictScalars k) d) i := by
    induction d with
    | zero => simp
    | tmul b v =>
      exact (eventually_all.2 fun l => F.smooth (v l)).mono fun g eq i => by
        simp [hμ, F.ι_act, eq, mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
    | add x y a b => filter_upwards [a, b] with g a b i; simp only [map_add, Pi.add_apply, mul_add, Finset.sum_add_distrib, a, b]
  have top : ⊤ ≤ Submodule.span B (μ '' D) := by
    rw [Submodule.span_image, span]
    exact fun y _ => ⟨∑ i, y i ⊗ₜ Pi.single i 1, trivial, funext fun i => by simp [hμ, Pi.single_apply]⟩
  let Y := (Module.Basis.ofSpan top).reindex ((Module.Basis.ofSpan top).indexEquiv (Pi.basisFun B (Fin r)))
  refine ⟨of Y, ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 Y.linearIndependent)).ne_zero, fun p => ?_⟩
  obtain ⟨d, mem, eq⟩ : of Y p ∈ μ '' D := Module.Basis.ofSpan_subset top ⟨_, (Module.Basis.reindex_apply ..).symm⟩
  filter_upwards [key d, fixed d mem] with g a b
  rwa [b, eq] at a

theorem exists_jumps (eff : IsEffective α ι ρ) (span : Submodule.span B (fixedPeriods α ρ) = ⊤) :
    ∃ h : Multiset ℕ, HasTraceWeights χ (fun g => j (ρ g).trace) (h.map Nat.cast) ∧
      ∀ i, Module.rank L (periodStep ι (fixedPeriods α ρ) (.span {t ^ i})) = h.countP (i ≤ ·) := by
  let := q.toAlgebra
  have E : IsFontaine α ν ι θ σ t (algebraMap k A) := F.toIsFontaine
  obtain ⟨h, w, rank⟩ := E.exists_hasWeights eff span
  obtain ⟨M, unit, eq⟩ := E.hasWeights_iff.1 w
  obtain ⟨π, hπ⟩ : ∃ π : L ⊗[k] A →+* C, ∀ y a, π (y ⊗ₜ a) = θ (s y * a) :=
    ⟨θ.comp (Algebra.TensorProduct.productMap ⟨s, F.linear⟩ (.id k A)).toRingHom, fun _ _ => rfl⟩
  have key x : ∀ᶠ g in 𝓝 1, π (Adapted.extend L (E.gal g) x) = g • π x := by
    induction x with
    | zero => simp
    | tmul y a => exact (F.smooth y).mono fun g eq => (hπ y (σ g a)).trans (by rw [hπ, ← F.θ_act, map_mul (σ g), eq])
    | add x y a b => filter_upwards [a, b] with g a b; simp only [map_add, smul_add, a, b]
  have splits : Splits χ (fun g => (ρ g).map j) (h ·) := by
    refine ⟨(M.map π)ᵀ, det_transpose (M.map π) ▸ ((isUnit_iff_isUnit_det _).1 (unit.map π.mapMatrix)).ne_zero,
      fun p => (eventually_all.2 fun l => key (M l p)).mono fun g act i => ?_⟩
    have := congrArg π (congrFun₂ (eq g) i p)
    rw [mul_diagonal, mul_comm (M i p)] at this
    simpa [mul_apply, act, hπ, F.residue, F.character] using this
  refine ⟨Finset.univ.val.map h, ?_, fun i => by rw [E.rank_periodStep, rank, Multiset.countP_map, Fintype.card_subtype]; rfl⟩
  rw [Multiset.map_map]
  exact splits.hasTraceWeights.congr (.of_forall fun g => (AddMonoidHom.map_trace j _).symm)

variable [NonarchimedeanGroup G] [CompactSpace G]

theorem hasNoPeriod : HasNoPeriod χ := .of_forall
  (fun g g' => by
    rw [← F.character, ← F.residue, F.linear, ← F.θ_act]
    exact congrArg θ (F.injective (by rw [← F.ι_act, F.commutes, AlgEquiv.commutes])))
  fun c n ne eq => F.tate c n ne fun g => by rw [F.residue_zpow, eq]

theorem splits_of_not_dvd {m : ℕ} {X : Matrix (Fin r) (Fin r) A} (a : Fin r → ℤ) (period : ∀ p, IsPeriod α ι s ρ fun l => ι t ^ a p * ι (X p l))
    (no : ¬t ^ m ∣ X.det) : ∃ a, Splits χ (fun g => (ρ g).map j) a := by
  induction m generalizing X a with
  | zero => simp at no
  | succ m ih =>
    have eigen p := F.isEigenvector (period p)
    rcases ne_or_eq (X.map θ).det 0 with ne | zero
    · exact ⟨a, X.map θ, ne, eigen⟩
    obtain ⟨c, relation, i, one, same, fixed⟩ := F.hasNoPeriod.exists_relation_of_det zero eigen
    choose y hy using fun p => F.algebraic (c p) (fixed p)
    choose z hz using fun l => (F.ker (∑ p, s (y p) * X p l)).1 (by simpa [F.residue, hy, vecMul, dotProduct] using congrFun relation l)
    refine ih (X := X.updateRow i z) (Function.update a i (a i + 1)) (fun p => ?_) fun dvd => no ?_
    · rcases ne_or_eq p i with ne | rfl
      · simpa [ne] using period p
      convert F.isPeriod_sum period y using 2 with l
      rw [Function.update_self, updateRow_self, zpow_add_one₀ F.ne_zero, mul_assoc, ← map_mul, ← hz, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases ne : y x = 0
      · simp [ne]
      · rw [same x (by simpa [← hy]), map_mul, mul_left_comm]
    · have := X.det_updateRow_sum i fun p => s (y p)
      rw [show ∑ p, s (y p) • X p = t • z from funext fun l => by simpa using hz l, det_updateRow_smul,
        show y i = 1 from j.injective (by rw [hy, one, map_one]), map_one, one_smul] at this
      rw [← this, pow_succ']
      exact mul_dvd_mul_left t dvd

theorem exists_splits {D : Set (B ⊗[k] (Fin r → L))} (span : Submodule.span B D = ⊤)
    (fixed : ∀ d ∈ D, ∀ᶠ g in 𝓝 1, TensorProduct.map (α g).toAlgHom.toLinearMap ((ρ g).mulVecLin.restrictScalars k) d = d) :
    ∃ a, Splits χ (fun g => (ρ g).map j) a := by
  obtain ⟨Y, ne, period⟩ := F.exists_periods span fixed
  have clear b : ∀ᶠ n : ℕ in atTop, ∃ x, ι x = ι t ^ n * b :=
    have ⟨m, x, eq⟩ := F.clear b
    (eventually_ge_atTop m).mono fun n le => ⟨t ^ (n - m) * x, by rw [map_mul, map_pow, eq, ← mul_assoc, pow_sub_mul_pow _ le]⟩
  choose n X eq using (eventually_all.2 fun p => eventually_all.2 fun l => clear (Y p l)).exists
  have det : ι (of X).det = (ι t ^ n • Y).det := (ι.map_det _).trans (congrArg det (Matrix.ext eq))
  obtain ⟨m, no⟩ := not_forall.1 (mt (F.separated (of X).det) fun zero => by simp [zero, ne, F.ne_zero] at det)
  exact F.splits_of_not_dvd (fun _ => -n) (fun p => by simpa [eq, F.ne_zero] using period p) no

end HasSection

end FontaineMazurTheory.Automorphy.Serre.Tate
