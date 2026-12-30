import Gln.Motives.AbelianVarieties.Shtukas.Theta.Matrix.SmallMatrices
import Gln.Motives.AbelianVarieties.Shtukas.Theta.Matrix.BoundedLeftInverse
import Gln.Motives.AbelianVarieties.Shtukas.Theta.Matrix.SeriesMatrixBound
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Theta.Mx
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology

namespace Transport
variable {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {sh : Formula L → ℝ} {𝒰 : Ultrafilter ℕ} {v : AlgebraicPrime} {Δ : ℝ} (S : MatrixConditionReduction L sh 𝒰 v Δ)

theorem keep_columns {a b c : Type} [Fintype b] [DecidableEq c] (A : Matrix a c Qbar) {ι : b → c} (h : ι.Injective) (r i) :
    (A.submatrix id ι * (1 : Matrix c c Qbar).submatrix ι id) r i = if ∃ j, ι j = i then A r i else 0 := by
  classical
  split_ifs with e
  · obtain ⟨j, rfl⟩ := e
    simp [Matrix.mul_apply, Matrix.one_apply, h.eq_iff]
  · simp [Matrix.mul_apply, not_exists.1 e]

theorem sol_le_columns
    (idem : ∀ X, sh (.inf (.var X) (.var X)) = sh (.var X)) (hsh : ∀ p q, sh p - sh q ≤ 1) {X X₀ Y : Space} {κ : Type} [Fintype κ] (A : κ → Mat X Y)
    (hA : ∀ c, Small v 0 (A c)) (P : κ → L) (ι : ∀ D, X₀.ix D → X.ix D) (inj : ∀ D, (ι D).Injective) :
    S.sol (fun c => ⟨Y, A c, 0⟩) (fun c => .var (P c)) ≤
      S.sol (X := X₀) (fun c => ⟨Y, fun D => (A c D).submatrix id (ι D), 0⟩) (fun c => .var (P c)) +
        2 * (X.dim 𝒰 - X₀.dim 𝒰) := by
  have := Classical.decEq κ
  let H : Space := ⟨fun D => {i // ¬∃ j, ι D j = i}, X.fits.imp fun _ h D =>
    le_trans (Nat.cast_le.2 (Fintype.card_subtype_le _)) (h D)⟩
  have dim : H.dim 𝒰 = X.dim 𝒰 - X₀.dim 𝒰 := tendsto_nhds_unique (H.tendsto_dim 𝒰) <|
    ((X.tendsto_dim 𝒰).sub (X₀.tendsto_dim 𝒰)).congr fun D => by
      have : Fintype.card (X₀.ix D) + Fintype.card (H.ix D) = Fintype.card (X.ix D) := Fintype.card_sum.symm.trans <|
        Fintype.card_congr (((Equiv.ofInjective _ (inj D)).sumCongr (.refl _)).trans (Equiv.sumCompl fun i => ∃ j, ι D j = i))
      rw [← this]; push_cast; ring
  have bits {Z Z' : Space} (f : ∀ D, Z.ix D → X.ix D) (f' : ∀ D, Z'.ix D → X.ix D) :
      Small (X := Z') (Y := Z) v 0 fun D => (1 : Matrix (X.ix D) (X.ix D) Qbar).submatrix (f D) (f' D) :=
    .of_bits fun D i j => by by_cases h : f D i = f' D j <;> simp [Matrix.one_apply, h]
  let C : Option κ → Cond X := fun c =>
    c.elim ⟨H, fun D => (1 : Matrix (X.ix D) (X.ix D) Qbar).submatrix Subtype.val id, 0⟩ fun c => ⟨Y, A c, 0⟩
  have h1 : S.sol C (fun c => .var (c.elim ⊤ P)) = S.sol (fun c => ⟨Y, A c, 0⟩) fun c => .var (P c) := S.option C _ rfl
  have h2 := S.lip C (fun c => .var (c.elim ⊤ P)) fun c => .var (c.elim ⊥ P)
  let M (c : κ) (c' : Option κ) : Mat (C c').Y Y := match c' with
    | none => fun D => -(A c D).submatrix id (Subtype.val : H.ix D → _)
    | some c' => fun D => (if c' = c then 1 else 0 : Matrix (Y.ix D) (Y.ix D) Qbar)
  have h3 := S.transfer (X := X₀) (X₀ := X₀) (C := fun c => ⟨Y, fun D => (A c D).submatrix id (ι D), 0⟩) (C' := C) (P := P)
    (P' := fun c => c.elim ⊥ P) _ M _ _
    (fun c => (hA c).of_entries (.of_forall fun _ _ _ => .inr ⟨_, _, rfl⟩))
    (by rintro (_ | c); exacts [⟨rfl, bits (Z := H) (fun _ => Subtype.val) fun _ => id⟩, ⟨rfl, hA c⟩])
    (bits ι fun _ => id) ?_ ?_ ?_ le_rfl .one (bits (fun _ => id) ι) (.of_forall fun D => ?_)
  · rw [h1, Fintype.sum_option, Finset.sum_eq_zero fun c _ => by simp [idem]] at h2
    have := mul_le_of_le_one_right (H.dim_nonneg 𝒰) (hsh (.var ⊤) (.inf (.var ⊤) (.var ⊥)))
    change _ ≤ _ + (H.dim 𝒰 * (sh (.var ⊤) - sh (.inf (.var ⊤) (.var ⊥))) + 0) at h2
    rw [zero_div] at h3
    linarith
  · rintro c (_ | c')
    · exact Small.neg (X := H) ((hA c).of_entries (.of_forall fun _ _ _ => .inr ⟨_, _, rfl⟩))
    · by_cases e : c' = c
      exacts [Small.one.congr (.of_forall fun _ => (ite_eq_left e).symm), .of_eq_zero (.of_forall fun _ => ite_eq_right e)]
  · rintro c (_ | c')
    · exact .inl bot_le
    · by_cases e : c' = c
      exacts [.inl (e ▸ le_rfl), .inr (funext fun _ => ite_eq_right e)]
  · refine fun c => .of_eq_zero (.of_forall fun D => ?_)
    rw [Fintype.sum_option]
    change (A c D).submatrix id (ι D) * (1 : Matrix (X.ix D) (X.ix D) Qbar).submatrix (ι D) id -
      (-(A c D).submatrix id (Subtype.val : H.ix D → _) * (1 : Matrix (X.ix D) (X.ix D) Qbar).submatrix Subtype.val id +
        ∑ c', (if c' = c then 1 else 0 : Matrix (Y.ix D) (Y.ix D) Qbar) * A c' D) = 0
    rw [Fintype.sum_eq_single c fun _ h => by rw [ite_eq_right h, Matrix.zero_mul], ite_eq_left rfl, Matrix.one_mul, Matrix.neg_mul]
    ext r i
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply]
    rw [keep_columns _ (inj D), keep_columns _ Subtype.val_injective]
    by_cases e : ∃ j, ι D j = i
    · rw [ite_eq_left e, ite_eq_right fun ⟨j, h⟩ => j.2 (h ▸ e)]; simp
    · rw [ite_eq_right e, ite_eq_left ⟨⟨i, e⟩, rfl⟩]; simp
  · rw [Matrix.one_mul, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.one_mul, Matrix.submatrix_one _ (inj D)]

theorem loc_le {A : Type} [Fintype A] [Nonempty A] {g : Grid} {κ C δ : ℝ} {G' G : Germs A} (π : A ≃ A) (P : A → ℕ → L)
    (ok : g.HasPositiveParameters) (hκ : 0 < κ) (hC : 0 < C) (hδ : 0 < δ) (le : κ + C * (Δ / δ) ≤ g.κ) (R' : G'.Regular v) (R : G.Regular v)
    (T : G'.Transport G v π C δ) (mono : ∀ a, Monotone (P a)) :
    S.loc G' {g with κ} (fun a j => .var (P (π a) j)) ≤ S.loc G g fun a j => .var (P a j) := by
  classical
  obtain ⟨K, M, _, T⟩ := T
  have hε := div_pos S.pos hδ
  have J : Tendsto (num (Δ / δ)) atTop atTop := tendsto_nat_floor_atTop.comp (tendsto_sq.const_mul_atTop hε)
  obtain ⟨u, T⟩ := (J.eventually T).choice
  obtain ⟨hu, T⟩ := eventually_and.1 T
  obtain ⟨Q, T⟩ := (T.mono fun _ => Classical.skolem.1).choice
  have deg : ∀ᶠ D in atTop, ∀ i' i, num κ D + (Q D i' i).natDegree ≤ num g.κ D := T.mono fun D h i' i => Nat.le_floor <| by
    push_cast
    linarith [((h i').1 i).1, num_le hκ.le D, mul_le_mul_of_nonneg_left (num_le hε.le D) hC.le,
      mul_le_mul_of_nonneg_right le (sq_nonneg (D : ℝ))]
  let Θ : Mat (polys G'.D κ) (polys G.D g.κ) := fun D => mat (Q D) _ _
  have hΘ : ∀ᶠ D in atTop, ∀ i j, Θ D i j ∈ K ∧ v.abs (Θ D i j) ≤ |M| := T.mono fun D h i j => by
    simp only [Θ, mat, Matrix.of_apply, Polynomial.coeff_X_pow_mul']
    split_ifs
    exacts [(((h _).1 _).2 _).imp_right (·.trans (le_abs_self M)), by simp]
  obtain ⟨e, he, N, hN⟩ := below R' R π
  have tiny : ∀ᶠ D in atTop, M * Real.exp (-(δ * num (Δ / δ) D)) ≤ e :=
    ((Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_natCast_atTop_atTop.comp J).const_mul_atTop hδ)).const_mul M).eventually_le_const
      (by simpa)
  have inv : ∀ᶠ D in atTop, ∃ l : Matrix ((polys G'.D κ).ix D) ((polys G.D g.κ).ix D) Qbar,
      l * Θ D = 1 ∧ ∀ j i, l j i ∈ K ∧ v.abs (l j i) ≤ N := by
    filter_upwards [hΘ, deg, hu, T, tiny] with D hΘ deg hu T tiny
    exact exists_left_inverse K v.abs _ (fun i j => (hΘ i j).1)
      (hN _ _ (Q D) (u D) deg (fun a => ⟨(hu a).1, fun m => ((hu a).2 m).2⟩) fun i' a m => ((T i').2 a m).trans tiny)
  obtain ⟨l, hl⟩ := Filter.skolem.1 inv
  let U (c c' : A × Fin g.m) : Mat (jets g.η) (jets g.η) := fun D => .of fun r r' =>
    if π c'.1 = c.1 then PowerSeries.coeff (c.2 * num g.η D + r) (.X ^ (c'.2 * num g.η D + r' : ℕ) * u D c'.1) else 0
  have h := S.transfer (X₀ := polys G'.D κ) (C := conds G g v) (C' := conds G' {g with κ} v) (P := fun c => P c.1 c.2)
    (P' := fun c => P (π c.1) c.2) Θ U l _ (conds_small G ok v)
    (fun c => ⟨by simp [R'.b_eq], conds_small G' (g := {g with κ}) ⟨hκ, ok.2⟩ v c⟩)
    (.of_le K |M| (by simpa only [mul_zero, Real.exp_zero, mul_one] using hΘ)) (fun c c' => ?_) (fun c c' => ?_) (fun c => ?_) le_rfl
    (.of_le K N (hl.mono fun _ h => by simpa only [mul_zero, Real.exp_zero, mul_one] using h.2)) .one
    (hl.mono fun _ h => (Matrix.mul_one _).trans h.1)
  · simpa [MatrixConditionReduction.loc] using h
  · refine .of_le K 1 (hu.mono fun D h r r' => ?_)
    simp only [U, Matrix.of_apply, PowerSeries.coeff_X_pow_mul', R.b_eq, mul_zero, Real.exp_zero, mul_one]
    split_ifs
    exacts [(h _).2 _, by simp, by simp]
  · by_cases e : π c'.1 = c.1 ∧ (c'.2 : ℕ) ≤ c.2
    · exact .inl (e.1 ▸ mono _ e.2)
    · refine .inr (funext fun D => Matrix.ext fun r r' => ?_)
      simp only [U, Matrix.of_apply, PowerSeries.coeff_X_pow_mul']
      split_ifs with a b
      exacts [(e ⟨a, not_lt.1 fun lt => by nlinarith [r.2]⟩).elim, rfl, rfl]
  · obtain ⟨F, _, hF⟩ := ((conds_small G ok v c).mul (Small.of_le (v := v) (c := 0) (A := Θ) K |M|
      (by simpa only [mul_zero, Real.exp_zero, mul_one] using hΘ))).field
    obtain ⟨F', _, hF'⟩ := G'.field
    obtain ⟨a, j⟩ := c
    obtain ⟨a, rfl⟩ := π.surjective a
    have : FiniteDimensional ℚ ↥(K ⊔ F') := K.finiteDimensional_sup F'
    have : FiniteDimensional ℚ ↥(F ⊔ (K ⊔ F')) := F.finiteDimensional_sup _
    refine .of_le (F ⊔ (K ⊔ F')) (|M| * Real.exp δ) ?_
    filter_upwards [hF, deg, hu, T] with D hF deg hu T r i
    have e1 : (tay G g.κ g.η (π a) j D * Θ D) r i =
        PowerSeries.coeff (j * num g.η D + r) (.X ^ (i.2 : ℕ) * G.taylor (.id _) (Q D i.1) (π a)) := by
      rw [← ser_mat G deg, ser, map_sum]
      exact Finset.sum_congr rfl fun _ _ => by rw [PowerSeries.coeff_smul, smul_eq_mul]; exact mul_comm _ _
    have e2 : (∑ c' : A × Fin g.m, U (π a, j) c' D * tay G' κ g.η c'.1 c'.2 D) r i =
        PowerSeries.coeff (j * num g.η D + r) (.X ^ (i.2 : ℕ) * (u D a * G'.f i.1 a)) := by
      rw [Matrix.sum_apply, Fintype.sum_prod_type, Fintype.sum_eq_single a fun b h => by simp [U, Matrix.mul_apply, h],
        mul_left_comm, ← coeff_blocks]
      simp [U, Matrix.mul_apply, tay]
    refine ⟨sub_mem (le_sup_left (a := F) (hF r i)) (le_sup_right (a := F) ?_), ?_⟩
    · change (∑ c' : A × Fin g.m, U (π a, j) c' D * tay G' κ g.η c'.1 c'.2 D) r i ∈ _
      rw [e2, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mul]
      split_ifs
      exacts [sum_mem fun _ _ => mul_mem (le_sup_left (a := K) ((hu a).2 _).1) (le_sup_right (a := K) (hF' ..)), zero_mem _]
    · refine (congrArg v.abs (congrArg₂ (· - ·) e1 e2)).trans_le ?_
      rw [← map_sub, ← mul_sub]
      refine (Bd.shift ((T i.1).2 a) _ _).trans ?_
      rw [mul_assoc, ← Real.exp_add]
      refine mul_le_mul (le_abs_self M) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg M)
      have : Δ / δ * (D : ℝ) ^ 2 < num (Δ / δ) D + 1 := Nat.lt_floor_add_one _
      rw [div_mul_eq_mul_div, div_lt_iff₀ hδ] at this
      simp only [R.b_eq]
      linarith

end Transport

theorem MatrixConditionReduction.transport {W : HeightedPlaceSystem} {Ω A : Type} [Fintype A] [Nonempty A] {ω : W.Place} {Δ : ℝ} {𝒰 : Ultrafilter ℕ}
    (S : MatrixConditionReduction (W.L Ω) (share W ω Δ) 𝒰 (W.pri ω) Δ)
    {g : Grid} {C δ : ℝ} {G' G : Germs A} (π : A ≃ A) (P : A → ℕ → W.L Ω) (ok : g.HasPositiveParameters) (hC : 0 < C) (hδ : 0 < δ)
    (R' : G'.Regular (W.pri ω)) (R : G.Regular (W.pri ω)) (T : G'.Transport G (W.pri ω) π C δ) (mono : ∀ a, Monotone (P a)) :
    S.loc G' g (fun a j => .var (P (π a) j)) ≤ S.loc G g (fun a j => .var (P a j)) + 2 * (G.D + G'.D) * C * Δ / δ := by
  have hε : 0 < C * (Δ / δ) := mul_pos hC (div_pos S.pos hδ)
  rw [show 2 * (G.D + G'.D) * C * Δ / δ = 2 * (G.D * (C * (Δ / δ))) + 2 * (G'.D * (C * (Δ / δ))) by ring]
  have p := mul_nonneg G.D.cast_nonneg hε.le
  rcases le_or_gt g.κ (C * (Δ / δ)) with le | lt
  · have h1 : S.loc G' g (fun a j => .var (P (π a) j)) ≤ _ := (S.le_dim _ _).trans_eq (dim_polys S.le_atTop _ ok.1.le)
    have h2 : 0 ≤ S.loc G g fun a j => .var (P a j) := S.nonneg _ _
    linarith [mul_le_mul_of_nonneg_left le G'.D.cast_nonneg, mul_nonneg G'.D.cast_nonneg hε.le]
  have h1 := Transport.loc_le S π P ok (sub_pos.2 lt) hC hδ (sub_add_cancel _ _).le R' R T mono
  have h2 := Transport.sol_le_columns S (fun X => by simp [share, Formula.eval])
    (fun p q => (sub_le_self _ ((GaussianFoundations.rk_bot (α := (W.R ω Δ).L Ω)).ge.trans
      (FiniteCoverTheory.Flags.rk_monotone (bot_le (a := q.eval (W.red ω Δ).sub))))).trans ((FiniteCoverTheory.Flags.rk_monotone le_top).trans_eq ((W.R ω Δ).total_eq Ω)))
    (X₀ := polys G'.D (g.κ - C * (Δ / δ))) (fun c : A × Fin g.m => tay G' g.κ g.η c.1 c.2)
    (fun c => by simpa only [Cond.Small, R'.b_eq, mul_zero] using conds_small G' ok (W.pri ω) c) (fun c => P (π c.1) c.2)
    (fun D => Prod.map id (Fin.castLE (Nat.floor_le_floor (by gcongr; exact sub_le_self _ hε.le))))
    fun D => Function.injective_id.prodMap (Fin.castLE_injective _)
  rw [dim_polys S.le_atTop _ ok.1.le, dim_polys S.le_atTop _ (sub_pos.2 lt).le] at h2
  have e (g : Grid) : conds G' g (W.pri ω) = fun c => ⟨jets g.η, tay G' g.κ g.η c.1 c.2, 0⟩ := by
    unfold conds; simp only [R'.b_eq, mul_zero]
  rw [MatrixConditionReduction.loc, e] at h1 ⊢
  refine (h2.trans (add_le_add h1 le_rfl)).trans ?_
  linarith

end ShtukaTheory.Theta.Mx
