import Gln.Reciprocity.FontaineMazur.GrowingRank.MatrixIndices.TowerLimitModule

noncomputable section

open Filter Topology Discrete ValuedModule RankModule MetricLattice NumberField FontaineMazurTheory.Model FontaineMazurTheory.Model.Tower FontaineMazurTheory.System.Constants
open Fintype (card)
open scoped Nat

namespace FontaineMazurTheory.Format.Wide

local notation "𝒰" => (Filter.hyperfilter ℕ : Filter ℕ)

variable {T : Tower} (V : Wide T) {α β : ℕ → Type} [∀ k, Fintype (α k)] [∀ k, AddCommGroup (α k)] [∀ k, Fintype (β k)]
  [∀ k, AddCommGroup (β k)] {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev means (a : ι → T.Weights) (A : Family T α ι) : T.Weights := fun k 𝔭 =>
  meanVolume ((T.model k).lattices 𝔭).toIntegralStructure (a · k 𝔭) (A k)

theorem exists_sums {a : ι → T.Weights} {δ : ι → T.Λ} (h : ∀ i, T.Rep (a i) (δ i)) (A : Family T α ι) :
    ∃ r, T.Sums (means a A) r :=
  (Sums.sum fun i => sums_norm (h i)).exists_of_abs_le fun k 𝔭 => by
    simpa using abs_meanVolume_sub_le ((T.model k).lattices 𝔭).toIntegralStructure (a · k 𝔭) (fun _ => 0) (A k) (A k)

theorem exists_vol (δ : ι → T.Λ) (S : V.W.Sub ι) : ∃ r, ∀ {α : ℕ → Type} [∀ k, Fintype (α k)] [∀ k, AddCommGroup (α k)]
    (a p) (A : Family T α ι), (∀ i, T.Rep (a i) (δ i)) → V.lim p A = S → T.Sums (means a A) r := by
  choose b hb using fun i => T.exists_rep (δ i)
  obtain ⟨K, B, rfl⟩ := V.exists_lim S
  obtain ⟨y, hy⟩ := exists_sums hb B
  refine ⟨y, fun a p A ha eq => ?_⟩
  obtain ⟨x, hx⟩ := exists_sums ha A
  obtain ⟨L, r, s, hr, hs⟩ := exists_common p fun k => .std (K k)
  rw [← hr, ← hs, lim_part, lim_part] at eq
  have := (hx.sub hy).abs_le ((Sums.sum fun i => sums_norm (isRep_sub (ha i) (hb i))).add
    ((Sums.sum fun i => sums_norm (hb i)).mul
      (V.tendsto_dist (fun k => .std (L k)) (fun k => pad (r k) (A k)) fun k => pad (s k) (B k)))) fun k 𝔭 _ => by
    dsimp only [means]
    rw [← meanVolume_pad _ (r k), ← meanVolume_pad _ (s k)]
    exact abs_meanVolume_sub_le ..
  rwa [← show x = y by simpa [eq, sub_eq_zero] using this]

@[irreducible] def vol (δ : ι → T.Λ) (S : V.W.Sub ι) : ℝ := (V.exists_vol δ S).choose

theorem sums_vol {a : ι → T.Weights} {δ : ι → T.Λ} (h : ∀ i, T.Rep (a i) (δ i)) (p) (A : Family T α ι) :
    T.Sums (means a A) (V.vol δ (V.lim p A)) := by
  unfold vol; exact (V.exists_vol δ _).choose_spec a p A h rfl

section

variable (δ : ι → T.Λ) (S : V.W.Sub ι)

@[simp] theorem vol_bot : V.vol δ ⊥ = 0 := by
  choose a ha using fun i => T.exists_rep (δ i)
  rw [← V.lim_bot fun _ => (default : Slot Unit)]
  exact (V.sums_vol ha _ _).eq .zero fun _ _ => by simp [means, meanVolume]

@[simp] theorem vol_zero : V.vol 0 S = 0 := by
  obtain ⟨K, A, rfl⟩ := V.exists_lim S
  exact (V.sums_vol (fun _ => isRep_zero) _ A).eq .zero fun _ _ => meanVolume_zero ..

theorem vol_add_const (η : T.Λ) : V.vol (δ · + η) S = V.vol δ S + size η * val S := by
  choose a ha using T.exists_rep
  obtain ⟨K, A, rfl⟩ := V.exists_lim S
  refine (V.sums_vol (fun i => T.rep_add (ha (δ i)) (ha η)) _ A).eq
    ((V.sums_vol (fun i => ha (δ i)) _ A).add ((sums_size (ha η)).mul (V.tendsto_val _ A))) fun k 𝔭 => ?_
  simp only [means, meanVolume, Pi.add_apply, volume_add_const, add_div, mul_div_assoc, val_eq_dim]

@[simp] theorem vol_act (m) : V.vol δ ((V.act m).app S) = V.vol δ S := by
  choose a ha using fun i => T.exists_rep (δ i)
  obtain ⟨K, A, rfl⟩ := V.exists_lim S
  rw [act_lim]
  exact (V.sums_vol ha _ _).eq (V.sums_vol ha _ A) fun k 𝔭 => by simp only [means, meanVolume, volume_move]

variable {S} in
theorem vol_mul (η : κ → T.Λ) {S'} (le : S' ≤ S) (U : V.W.Sub κ) :
    V.vol (prodTwist δ η) (V.mul S' ⊤ ⊔ V.mul S U) = (card κ - val U) * V.vol δ S' + val U * V.vol δ S +
      val S' * ∑ j, size (η j) + (val S - val S') * V.vol η U := by
  choose a ha using fun i => T.exists_rep (δ i)
  choose b hb using fun j => T.exists_rep (η j)
  suffices ∀ {α β : ℕ → Type} [∀ k, Fintype (α k)] [∀ k, AddCommGroup (α k)] [∀ k, Fintype (β k)] [∀ k, AddCommGroup (β k)]
      (p q) (A' A : Family T α ι) (B : Family T β κ), A' ≤ A → V.lim p A' = S' → V.lim p A = S → V.lim q B = U →
      |V.vol (prodTwist δ η) (V.mul S' ⊤ ⊔ V.mul S U) - ((card κ - val U) * V.vol δ S' + val U * V.vol δ S +
        val S' * ∑ j, size (η j) + (val S - val S') * V.vol η U)| ≤ 10 * (card ι * card κ) * 0 by
    obtain ⟨K, A', A, nested, h', h⟩ := V.exists_nested le
    obtain ⟨L, B, hB⟩ := V.exists_lim U
    simpa only [mul_zero, abs_nonpos_iff, sub_eq_zero] using this _ _ A' A B nested h' h hB
  rintro α β _ _ _ _ p q A' A B nested rfl rfl rfl
  obtain ⟨s, eq⟩ := V.exists_mul_lim ι κ p q
  rw [← V.lim_top q, eq, eq, sup_lim]
  refine ((V.sums_vol (δ := prodTwist δ η) (fun p : ι × κ => T.rep_add (ha p.1) (hb p.2)) _ _).sub
    (((((V.sums_vol ha p A').mul_left ((V.tendsto_val q B).const_sub _)).add ((V.sums_vol ha p A).mul_left (V.tendsto_val q B))).add
      ((Sums.sum fun j => sums_size (hb j)).mul_left (V.tendsto_val p A'))).add
      ((V.sums_vol hb q B).mul_left ((V.tendsto_val p A).sub (V.tendsto_val p A'))))).abs_le
    (T.sums_ord.mul_left tendsto_const_nhds) fun k 𝔭 mem => ?_
  have pos : (0 : ℝ) < card (α k) := by positivity
  have pos' : (0 : ℝ) < card (β k) := by positivity
  have := div_le_div_of_nonneg_right (abs_volume_product_le (T.isGood k) mem (fun x : α k × ι => a x.2 k 𝔭)
    (fun x : β k × κ => b x.2 k 𝔭) (nested k) (B k)) (abs_nonneg ((card (α k) : ℝ) * card (β k)))
  rw [← abs_div, abs_of_pos (mul_pos pos pos')] at this
  simp only [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  simp only [means, meanVolume, reindex_sup, volume_reindex, Equiv.prodProdProdComm_apply, Pi.add_apply, Fintype.card_prod,
    Nat.cast_mul, val_eq_dim]
  exact (congrArg abs (by field_simp)).trans_le (this.trans_eq (by field_simp))

end

def Low (A : Family T α ι) (a : ℝ) : Prop := ∀ b < a, ∀ᶠ k in 𝒰, DegAtLeast (T.model k) (A k) (b * 2 ^ k * card (α k))

def rates (A : Family T α ι) (k : ℕ) : ℝ := (T.model k).degree.boxDeg 1 (A k) / card (α k) / 2 ^ k

variable {A : Family T α ι} {B : Family T α κ} {a b : ℝ}

theorem degAtLeast_iff {k} : DegAtLeast (T.model k) (A k) (b * 2 ^ k * card (α k)) ↔
    A k ∈ (T.model k).definableSubspaces _ ∧ b ≤ rates A k := by
  rw [rates, le_div_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem eventually_rates_le (A : Family T α ι) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ k in 𝒰, A k ∈ (T.model k).definableSubspaces _ → rates A k ≤ ε := by
  filter_upwards [(tendsto_div_scale (4 * card ι)).eventually_le_const pos] with k le mem
  refine le_trans (div_le_div_of_nonneg_right ((div_le_iff₀ (by positivity)).2 ((boxDeg_le mem).trans_eq ?_)) (by positivity)) le
  simp only [Fintype.card_prod, Nat.cast_mul]; ring

theorem exists_tendsto_rates (h : ∀ᶠ k in 𝒰, A k ∈ (T.model k).definableSubspaces _ ∧ a ≤ rates A k) :
    ∃ b, Tendsto (rates A) 𝒰 (𝓝 b) ∧ Low A b := by
  have := Ultrafilter.tendsto_limUnder_of_norm_le (hyperfilter ℕ) (M := |a| ⊔ |1|) <|
    (h.and (eventually_rates_le A one_pos)).mono fun k h => show ‖rates A k‖ ≤ _ from abs_le_max_abs_abs h.1.2 (h.2 h.1.1)
  exact ⟨_, this, fun b lt => (h.and (this.eventually_const_le lt)).mono fun k h => degAtLeast_iff.2 ⟨h.1.1, h.2⟩⟩

theorem Low.exists_tendsto (h : Low A a) :
    ∃ b, a ≤ b ∧ Tendsto (rates A) 𝒰 (𝓝 b) ∧ ∀ᶠ k in 𝒰, A k ∈ (T.model k).definableSubspaces _ := by
  simp only [Low, degAtLeast_iff] at h
  obtain ⟨b, lim, -⟩ := exists_tendsto_rates (h _ (sub_one_lt a))
  exact ⟨b, le_of_forall_lt_imp_le_of_dense fun c lt => ge_of_tendsto lim ((h c lt).mono fun _ => And.right), lim,
    (h _ (sub_one_lt a)).mono fun _ => And.left⟩

theorem Low.nonpos (h : Low A a) : a ≤ 0 := by
  obtain ⟨b, le, lim, mem⟩ := h.exists_tendsto
  exact le.trans (le_of_forall_gt_imp_ge_of_dense fun ε pos => le_of_tendsto lim (mem.mp (eventually_rates_le A pos)))

theorem Low.pad (h : Low A a) (r : ∀ k, Summand (α k) (β k)) : Low (fun k => pad (r k) (A k)) a :=
  fun b lt => (h b lt).mono fun _ => degAtLeast_pad _

theorem Low.slope (hA : Low A a) (hB : Low B b) (p) {t : Matrix κ ι ℚ} {δ : ι → T.Λ} {η : κ → T.Λ} (le : RespectsTwists t δ η) :
    ∃ x y, Low (fun k => (A k).infComap (block _ _ t) (B k)) x ∧ Low (fun k => (A k).mapSup (block _ _ t) (B k)) y ∧
      a + V.vol δ (V.lim p A) + (b + V.vol η (V.lim p B)) ≤
        x + V.vol δ ((V.lim p A).infComap t (V.lim p B)) + (y + V.vol η ((V.lim p A).mapSup t (V.lim p B))) := by
  obtain ⟨a', _, hA, memA⟩ := hA.exists_tendsto
  obtain ⟨b', _, hB, memB⟩ := hB.exists_tendsto
  choose c hc using fun i => T.exists_rep (δ i)
  choose d hd ge using fun j => exists_rep_ge hc (η j)
  obtain ⟨C, hC⟩ := exists_slope_block t
  rw [infComap_lim, mapSup_lim]
  set X : Family T α ι := fun k => (A k).infComap (block _ _ t) (B k)
  set Y : Family T α κ := fun k => (A k).mapSup (block _ _ t) (B k)
  obtain ⟨u, lim, key⟩ : ∃ u : ℕ → ℝ, Tendsto u 𝒰 (𝓝 _) ∧ ∀ᶠ k in 𝒰,
      X k ∈ (T.model k).definableSubspaces _ ∧ Y k ∈ (T.model k).definableSubspaces _ ∧ u k ≤ rates X k + rates Y k := by
    refine ⟨_, ((((hA.add (V.sums_vol hc p A)).add (hB.add (V.sums_vol hd p B))).sub (V.sums_vol hc p X)).sub
      (V.sums_vol hd p Y)).sub (tendsto_div_scale C), ?_⟩
    filter_upwards [memA, memB] with k hA hB
    have closed := (T.model k).degree.isClosedUnderMatrices
    refine ⟨closed.infComap hA _ hB, closed.mapSup hA _ hB, ?_⟩
    have := hC (T.model k) (primeSupport (k ! : 𝓞 (T.F k))) (fun 𝔭 i => c i k 𝔭) (fun 𝔭 j => d j k 𝔭)
      (fun 𝔭 j i ne => ge j i (le j i ne) k 𝔭) _ hA _ hB
    simp only [rates, FieldTower.total, means, X, Y]
    linear_combination this / 2 ^ k
  obtain ⟨m, hm⟩ : ∃ m, ∀ᶠ k in 𝒰, m ≤ u k := lim.isBoundedUnder_ge
  obtain ⟨x, hx, hX⟩ := exists_tendsto_rates (A := X) (a := m - 1) <| by
    filter_upwards [key, hm, eventually_rates_le Y one_pos] with k ⟨hX, hY, _⟩ _ h
    exact ⟨hX, by linarith [h hY]⟩
  obtain ⟨y, hy, hY⟩ := exists_tendsto_rates (A := Y) (a := m - 1) <| by
    filter_upwards [key, hm, eventually_rates_le X one_pos] with k ⟨hX, hY, _⟩ _ h
    exact ⟨hY, by linarith [h hX]⟩
  exact ⟨x, y, hX, hY, by linarith [le_of_tendsto_of_tendsto lim (hx.add hy) (key.mono fun _ h => h.2.2)]⟩

end FontaineMazurTheory.Format.Wide
