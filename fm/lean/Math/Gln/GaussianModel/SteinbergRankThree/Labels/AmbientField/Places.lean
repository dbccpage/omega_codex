import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.LiouvilleInequality
import Gln.GaussianModel.Foundations.Limit.OptimalRepresentatives

noncomputable section

namespace SteinbergRankThree.RankPreservingPlaces
open GaussianFoundations RankTwoForms Filter Topology MeasureTheory Set
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable {𝒯 : Ultrafilter ℕ} {Ω J : Type} [MeasurableSpace Ω] {μ : Measure Ω} {s t : Set (ℕ × Ω)} {δ ε θ : ℝ} {e : ℕ → ℕ}

variable (𝒯 μ) in
def Likely (δ : ℝ) (s : Set (ℕ × Ω)) : Prop := ∀ η > 0, ∀ᶠ n in 𝒯, μ.real {v | (n, v) ∉ s} < δ + η

theorem Likely.of_mem {T} (h : T ∈ 𝒯) : Likely 𝒯 μ 0 {i | i.1 ∈ T} := fun _ p => mem_of_superset h fun _ m => by simpa [m] using p

theorem Likely.univ : Likely 𝒯 μ 0 univ := .of_mem univ_mem

theorem Likely.inter (h : Likely 𝒯 μ δ s) (k : Likely 𝒯 μ ε t) : Likely 𝒯 μ (δ + ε) (s ∩ t) := fun η p => by
  filter_upwards [h _ (half_pos p), k _ (half_pos p)] with n a b
  simp only [mem_inter_iff, not_and_or, ofPred_or]; exact (measureReal_union_le ..).trans_lt (by linarith)

theorem exists_ultrafilter [IsProbabilityMeasure μ] (big : Tendsto e 𝒯 atTop) {G : J → Set (ℕ × Ω)} {δ : J → ℝ} (h : ∀ j, Likely 𝒯 μ (δ j) (G j))
    (sum : ∀ t : Finset J, ∑ j ∈ t, δ j ≤ 1 / 2) : ∃ 𝒰 : Ultrafilter (ℕ × Ω), (∀ j, G j ∈ 𝒰) ∧ (∀ s, Likely 𝒯 μ 0 s → s ∈ 𝒰) ∧
      ∀ P : ℕ → Ω → Prop, (∀ᵐ v ∂μ, ∀ᶠ n in atTop, P n v) → ∀ᶠ i in 𝒰.1, P (e i.1) i.2 := by
  classical
  let F : Filter (ℕ × Ω) :=
    { sets := {s | ∃ (t : Finset J) (u : _), Likely 𝒯 μ 0 u ∧ ∀ᵐ v ∂μ, ∀ᶠ k in atTop, ∀ n, e n = k → (n, v) ∈ u ∩ ⋂ j ∈ t, G j → (n, v) ∈ s}
      univ_sets := ⟨∅, _, .univ, by simp⟩
      sets_of_superset := fun ⟨t, u, a, h⟩ l => ⟨t, u, a, h.mono fun _ h => h.mono fun _ h n x y => l (h n x y)⟩
      inter_sets := fun ⟨t, u, a, h⟩ ⟨t', u', a', h'⟩ => ⟨t ∪ t', u ∩ u', by simpa using a.inter a', (h.and h').mono fun _ h => (h.1.and h.2).mono
        fun _ h n x y => ⟨h.1 n x ⟨y.1.1, biInter_subset_biInter_left (by simp) y.2⟩, h.2 n x ⟨y.1.2, biInter_subset_biInter_left (by simp) y.2⟩⟩⟩ }
  have all (t : Finset J) : Likely 𝒯 μ (∑ j ∈ t, δ j) (⋂ j ∈ t, G j) := by
    induction t using Finset.induction with
    | empty => simpa using Likely.univ
    | insert j t n i => simpa [n] using (h j).inter i
  have : F.NeBot := forall_mem_nonempty_iff_neBot.1 fun s ⟨t, u, a, h⟩ => by
    let A k := {v | ∀ m ≥ k, ∀ n, e n = m → (n, v) ∈ u ∩ ⋂ j ∈ t, G j → (n, v) ∈ s}
    have lim := tendsto_measure_iUnion_atTop (μ := μ) (s := A) fun _ _ l _ h n k => h n (l.trans k)
    rw [measure_congr (eventuallyEqSet_univ.2 (h.mono fun v h => mem_iUnion.2 (eventually_atTop.1 h)) : (⋃ k, A k) =ᵐ[μ] univ)] at lim
    obtain ⟨n, b, c⟩ := ((a.inter (all t) (1 / 4) (by simp)).and
      (big.eventually (((ENNReal.tendsto_toReal (by finiteness)).comp lim).eventually_const_lt (u := 3 / 4) (by norm_num)))).exists
    change _ < μ.real (A (e n)) at c
    by_contra empty
    linarith [sum t, measureReal_mono (μ := μ) (s₁ := A (e n)) (s₂ := {v | (n, v) ∉ u ∩ ⋂ j ∈ t, G j}) fun v x y => empty ⟨_, x _ le_rfl n rfl y⟩]
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le F
  exact ⟨𝒰, fun j => le ⟨{j}, _, .univ, by simp⟩, fun s l => le ⟨∅, s, l, by simp⟩,
    fun P h => le ⟨∅, _, .univ, h.mono fun _ h => h.mono fun _ h _ k _ => by simpa [k]⟩⟩

variable {c : ℕ → ℝ} {L L' : Lin} [World L] [World L'] [Sheaves L] [Places L] {Λ : ModelUltralimit 𝒯 (fun _ => L) c L'} {V : L.Div} {μ : Measure L.Place}

theorem likely_loss (h : PlaceLaw V μ) {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {Y X B} (t : Λ.To Y X) (b : Bdl B) (p : 0 < θ) (q : 0 < ε)
    (l : ht B / ddeg V / θ + dist X B ≤ ε * δ) : Likely 𝒯 μ δ {i | rk ((Y i.1).map f) - testAt V i.2 (θ * c i.1) f (Y i.1) < ε} := fun η z => by
  have := h.isProbability
  obtain ⟨Z, best⟩ := Λ.exists_best b
  filter_upwards [(((best.tendsto_ht.div_const _).div_const _).add (t.tendsto_dist best.lim)).eventually_lt_const
    (l.trans_lt (mul_lt_mul_of_pos_left (lt_add_of_pos_right δ z) q))] with n lt
  have a := h.integral_loss_le_add f (Y n) (best.bdl n) (mul_pos p (Λ.pos n))
  simp only [mem_ofPred_eq, not_lt]
  refine lt_of_mul_lt_mul_left (((mul_meas_ge_le_integral_of_nonneg (.of_forall (by simp)) (by fun_prop) ε).trans a).trans_lt ?_) q.le
  convert lt using 2; ring

theorem exists_tendsto_testAt {I : Type} {𝒰 : Ultrafilter I} {t : I → ℕ} (h : Tendsto t 𝒰 𝒯) (v : I → L.Place) : ∃ T : Tests L',
    ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {Y X} (θ), Λ.To Y X → Tendsto (fun i => testAt V (v i) (θ * c (t i)) f (Y (t i))) 𝒰 (𝓝 (T θ f X)) := by
  refine ⟨fun θ _ _ _ _ f X => limUnder 𝒰.1 fun i => testAt V (v i) (θ * c (t i)) f ((Λ.exists_to X).choose (t i)), fun {_ κ} _ _ f Y X θ k => ?_⟩
  refine (tendsto_nhds_limUnder ?_).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_testAt_sub_le ..) (((Λ.exists_to X).choose_spec.dist_zero k).comp h))
  exact ((isCompact_Icc (a := 0) (b := (Nat.card κ : ℝ))).ultrafilter_le_nhds (𝒰.map _) (by simp [preimage])).imp fun _ => And.right

variable (Λ) in
theorem exists_places (h : PlaceLaw V μ) (big : Tendsto e 𝒯 atTop) [Countable J] {ι κ : J → Type} [∀ j, Finite (ι j)] [∀ j, Finite (κ j)]
    (f : ∀ j, Mat (ι j) (κ j)) (X : ∀ j, L'.Sub (ι j)) : ∃ (𝒰 : Ultrafilter (ℕ × {v // 0 < ord V v})) (T : Tests L'), Tendsto (·.1) 𝒰.1 𝒯 ∧
      (∀ P : ℕ → _ → Prop, (∀ v, ∀ᶠ n in atTop, P n v) → ∀ᶠ i in 𝒰.1, P (e i.1) i.2) ∧
      (∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {Y X} (θ), Λ.To Y X → Tendsto (fun i => testAt V i.2.1 (θ * c i.1) f (Y i.1)) 𝒰.1 (𝓝 (T θ f X))) ∧
      (∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X θ}, Neutral X → 0 < θ → T θ f X = rk (X.map f)) ∧
      ∀ j, ∀ ε > 0, ∃ θ > 0, rk ((X j).map (f j)) - T θ (f j) (X j) ≤ ε := by
  have := h.isProbability
  obtain ⟨δ, pos, _, sum, half⟩ := @posSumOfEncodable _ one_half_pos (J × ℕ) (.ofCountable _)
  choose Y y using fun j => Λ.exists_to (X j)
  have (a : J × ℕ) : ∃ θ > 0, Likely 𝒯 μ (δ a) {i | rk ((Y a.1 i.1).map (f a.1)) - testAt V i.2 (θ * c i.1) (f a.1) (Y a.1 i.1) < 1 / (a.2 + 1)} := by
    obtain ⟨B, b : Bdl B, d⟩ := Degrees.dense.exists_dist_lt (X a.1) (mul_pos (Nat.one_div_pos_of_nat (n := a.2)) (pos a))
    obtain ⟨θ, p, l⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_div_atTop (ht B / ddeg V)).eventually_le_const (sub_pos.2 d))).exists
    exact ⟨θ, p, likely_loss h _ (y _) b p Nat.one_div_pos_of_nat (le_sub_iff_add_le.1 l)⟩
  choose θ p likely using this
  obtain ⟨𝒲, good, sure, late⟩ := exists_ultrafilter big likely fun t => (sum_le_hasSum t (fun a _ => (pos a).le) sum).trans half
  let j : ℕ × {v // 0 < ord V v} → ℕ × L.Place := Prod.map id Subtype.val
  have mem : range j ∈ 𝒲 := (late (fun _ v => 0 < ord V v) (h.ae_ord_pos.mono fun _ o => .of_forall fun _ => o)).mono fun i o => ⟨(i.1, ⟨_, o⟩), rfl⟩
  obtain ⟨𝒰, up⟩ : ∃ 𝒰 : Ultrafilter _, Tendsto j 𝒰.1 𝒲.1 := ⟨𝒲.comap (Function.injective_id.prodMap Subtype.val_injective) mem, tendsto_comap⟩
  have first : Tendsto (·.1) 𝒰.1 𝒯.1 := fun _ m => up (sure _ (.of_mem m))
  obtain ⟨T, lim⟩ := exists_tendsto_testAt (Λ := Λ) (V := V) first (·.2.1)
  have loss {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {Y X} (θ) (t : Λ.To Y X) := ((t.map f).tendsto_rk.comp first).sub (lim f θ t)
  refine ⟨𝒰, T, first, fun P k => ?_, lim, fun f X θ n p => ?_, fun a ε q => ?_⟩
  · exact (up.eventually (late (fun n v => ∀ o, P n ⟨v, o⟩) (.of_forall fun v => by
      by_cases o : 0 < ord V v <;> simp [o, -eventually_atTop, k]))).mono fun i h => h i.2.2
  · obtain ⟨Y, t⟩ := Λ.exists_to X
    refine (sub_eq_zero.1 (le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε q => ?_) (ge_of_tendsto' (loss f θ t) (by simp)))).symm
    exact le_of_tendsto (loss f θ t) ((up.eventually_mem (sure _ (likely_loss h f t n.1 p q (by simp [n.2])))).mono fun _ m => le_of_lt m)
  · obtain ⟨k, l⟩ := exists_nat_one_div_lt q
    exact ⟨_, p (a, k), le_of_tendsto (loss _ _ (y a)) ((up.eventually_mem (good (a, k))).mono fun _ m => (lt_trans m l).le)⟩

end SteinbergRankThree.RankPreservingPlaces
