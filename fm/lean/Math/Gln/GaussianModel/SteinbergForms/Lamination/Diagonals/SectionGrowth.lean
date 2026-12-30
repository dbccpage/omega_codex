import Gln.GaussianModel.SteinbergForms.Lamination.Diagonals.ThickEdgeKernels
import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Lemmas

noncomputable section

namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal

namespace Diag

variable [Datum] {σ : Scale} {V : Type} [Fintype V] {W : ℕ} {t : Width} {y z : V → Hs₂} {j : Fin 2} {C : ℝ≥0} {i : σ}

def factorHeight₂ (j : Fin 2) (z : V → Hs₂) : ℝ≥0 := 1 ⊔ Finset.univ.sup fun v => height (z v j)

theorem one_le_factorHeight (j) (z : V → Hs₂) : 1 ≤ factorHeight₂ j z := le_sup_left

theorem heightBound_le_of_forall_le (o : 1 ≤ C) (h : ∀ v, height (z v j) ≤ C) : factorHeight₂ j z ≤ C := sup_le o (Finset.sup_le fun v _ => h v)

theorem height_le_heightBound (j) (z : V → Hs₂) (v) : height (z v j) ≤ factorHeight₂ j z := le_sup_of_le_right (Finset.le_sup_of_le (Finset.mem_univ v) le_rfl)

def growth (W : ℕ) (t : Width) (i : σ) (z : V → Hs₂) : ℝ≥0 := ∏ j, (factorHeight₂ j z ^ W) ^ expo (t j) i

theorem le_growth (j) : (factorHeight₂ j z ^ W) ^ expo (t j) i ≤ growth W t i z :=
  Finset.single_le_prod (f := fun j => (factorHeight₂ j z ^ W) ^ expo (t j) i) (fun _ _ => one_le_pow₀ (one_le_pow₀ (one_le_factorHeight ..))) (Finset.mem_univ j)

theorem one_le_growth (W t) (i : σ) (z : V → Hs₂) : 1 ≤ growth W t i z := (one_le_pow₀ (one_le_pow₀ (one_le_factorHeight ..))).trans (le_growth 0)

theorem growth_mul (k : ℕ) : growth (k * W) t i z = growth W t i z ^ k := by simp only [growth, Fin.prod_univ_two]; ring

theorem isWeight_growth (c W t) : IsWeight fun (i : σ) (_ : V → LeafGroup) (z : V → Hs₂) => size c i * growth W t i z :=
  (IsMetric.size c).1.mul <| .prod fun j _ => .power (((IsWeight.const 1).sup (.finsetSup fun v _ =>
    (IsMetric.height (H := V → LeafGroup)).1.comp continuous_id measurable_id ((isFn_apply (𝕜 := ⊥) j).comp (isFn_apply v)))).pow W) (.expo _)

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {L : Cuts K (V → Hs₂) (V → LeafGroup)} {s : L.Fun}

variable (L W t s) in
def Grows : Prop := ∃ c, L.Le s fun i _ z => size c i * growth W t i z

theorem Grows.only {Z} (h : Grows W t L s) (z : MeasurableSet Z) : Grows W t L (L.only Z s) :=
  h.imp fun _ h => h.only z fun _ => .of_forall fun _ _ _ _ _ => le_rfl

variable [DecidableEq V]

theorem growth_update_le {a} {p q : Hs₂} {C : Fin 2 → ℝ≥0} (o : ∀ j, 1 ≤ C j) (h : ∀ j, height (q j) ≤ C j * factorHeight₂ j (update z a p)) :
    growth W t i (update z a q) ≤ growth W t i (update z a p) * ∏ j, (C j ^ W) ^ expo (t j) i := by
  simp only [growth, ← Finset.prod_mul_distrib, ← mul_pow, mul_comm _ (C _)]
  gcongr with j
  refine heightBound_le_of_forall_le (one_le_mul (o j) (one_le_factorHeight ..)) fun v => ?_
  obtain rfl | n := eq_or_ne v a
  · simpa using h j
  · exact le_mul_of_one_le_of_le (o j) (by simpa [n] using height_le_heightBound j (update z a p) v)

theorem grows (T : DisjointFramings K V) {s} (h : s ∈ T.label.sections T.cocycle) (l : ∀ j, ∑ a, (T a).w j ≤ W * t j) :
    Grows ((m + 1) * W) t T.label.toCuts s := by
  have w : IsMetric T.metric := .pi fun _ => isMetric_metric _
  refine (Label.exists_le_of_mem h w (.pi fun _ => keeps_metric _)).imp fun c h => h.mono fun _ => ?_
  filter_upwards [eventually_all.2 fun j => (scaledExponent_mono (σ := σ) (l j)).and ((eventually_exponent_nat_mul W (t j)).and
    (scaledExponent_sum (S := .univ) fun a _ => ((T a).pos j).le))] with i e g _ z _
  refine mul_le_mul' le_rfl (Finset.prod_comm.trans_le (Finset.prod_le_prod fun j _ => ?_))
  obtain ⟨l, e₁, e₂⟩ := e j
  rw [e₁, e₂] at l
  calc _ ≤ ∏ a, (factorHeight₂ j z ^ (m + 1)) ^ expo ((T a).w j) i := by gcongr with a; grw [canon_le, height_le_heightBound]
    _ ≤ _ := by rw [Finset.prod_pow_eq_pow_sum, pow_mul, ← pow_mul _ W]; exact pow_le_pow_right₀ (one_le_pow₀ (one_le_factorHeight ..)) l

theorem exists_height_smul (γ : GL (Fin (m + 1)) ℚ_[ℓ]) : ∃ c : ℕ, ∀ z : Hs m, height (γ • z) ≤ ℓ ^ c * height z ^ 2 := by
  obtain ⟨y⟩ : Nonempty (Hs m) := inferInstance
  refine (pow_unbounded_of_one_lt (height y ^ 2 * height (γ • y)) (one_lt_ell : (1 : ℝ≥0) < ℓ)).imp fun c l z => ?_
  grw [height_le_spread (γ • y), spread_smul, spread_le_height, ← l.le]; exact le_of_eq (by ring)

theorem Grows.along {a b : V} (n : a ≠ b) (h : Grows W t L s) (δ j) {r} (l : r ≤ W * t j) :
    Grows (6 * W) t L ((Edge.slot ⟨.inl a, b⟩ j).along L (Edge.base ⟨.inl a, b⟩ δ · j) r s) := by
  have one : (1 : ℝ≥0) < ℓ := one_lt_ell
  obtain ⟨⟨c, h⟩, d, move⟩ := And.intro h (exists_height_smul (unitMat δ j))
  choose u hu using fun j => (IsCount.expo (σ := σ) (t j)).pow_le_size (((ℓ : ℝ≥0) ^ (d + 1)) ^ W)
  obtain ⟨v, hv⟩ := (IsCount.expo (σ := σ) r).pow_le_size ((ℓ : ℝ≥0) ^ (2 * d + 3))
  refine ⟨c + ∑ j, u j + v, h.app (isWeight_growth ..) (((isBox_graph n δ).axis j).isOper r) (.of_forall fun 𝕜 R ε p => ⟨d + R * 2 + 1, ?_⟩)⟩
  filter_upwards [eventually_all.2 hu, hv, scaledExponent_mono l, eventually_exponent_nat_mul W (t j)] with i hu hv l e g _ f o z q
  refine le_mul_of_one_le_of_le (one_le_size.2 p.le) ?_
  have le : factorHeight₂ j z ≤ ℓ ^ d * factorHeight₂ j z ^ 2 := le_mul_of_one_le_of_le (one_le_pow₀ one.le) (le_self_pow₀ (one_le_factorHeight ..) two_ne_zero)
  obtain ⟨k, lo, hi⟩ := exists_nat_pow_near ((one_le_factorHeight j z).trans le) one
  have top : k ≤ d + R * 2 := (pow_le_pow_iff_right₀ one).1 <| by
    grw [lo, pow_add, pow_mul, heightBound_le_of_forall_le (one_le_pow₀ one.le) fun v => mem_region_iff_height.1 (mem_region_pi.1 (mem_region_pi.1 q v) j)]
  obtain ⟨_, x⟩ := ((Edge.slot ⟨.inl a, b⟩ j).eventually_slice o.1 z).exists
  refine (taylorPoly_le (R := k + 1) (B := size c i * (growth W t i z * (size (∑ j, u j) i * growth W t i z))) ⟨x, fun y w =>
    (o.2 _ (Slot.set_mem _ (region_mono (by omega) q) (region_mono (by omega) w))).trans (mul_le_mul' le_rfl ?_)⟩
    (mem_region_iff_height.2 ((move (z a j)).trans (by grw [height_le_heightBound, hi.le]))) (mem_region_iff_height.2 ((height_le_heightBound j z b).trans (le.trans hi.le))) _).trans ?_
  · refine (growth_update_le (p := z b) (C := fun j => ℓ ^ (d + 1) * factorHeight₂ j z) (fun _ => one_le_mul (one_le_pow₀ one.le) (one_le_factorHeight ..))
      fun j' => ?_).trans ?_
    · obtain rfl | n := eq_or_ne j' j
      · simp only [Slot.pi_set, update_self, update_eq_self]; grw [mem_region_iff_height.1 w, pow_succ, lo]; exact le_of_eq (by ring)
      · exact le_mul_of_one_le_of_le (one_le_mul (one_le_pow₀ one.le) (one_le_factorHeight ..)) (by simpa [n] using height_le_heightBound j' z b)
    simp only [mul_pow, Finset.prod_mul_distrib, size_sum, update_eq_self]
    exact mul_le_mul' le_rfl (mul_le_mul' (Finset.prod_le_prod fun j _ => hu j) le_rfl)
  have : ((ℓ : ℝ≥0) ^ (2 * (k + 1) + 1)) ^ expo r i ≤ size v i * growth W t i z ^ 4 := calc
    _ = (((ℓ : ℝ≥0) ^ k) ^ 2 * ℓ ^ 3) ^ expo r i := by ring
    _ ≤ ((ℓ : ℝ≥0) ^ (2 * d + 3)) ^ expo r i * (factorHeight₂ j z ^ expo r i) ^ 4 := by grw [lo]; exact le_of_eq (by ring)
    _ ≤ _ := mul_le_mul' hv (pow_le_pow_left' ((pow_le_pow_right₀ (one_le_factorHeight ..) l).trans (by rw [e, pow_mul]; exact le_growth j)) _)
  grw [this, growth_mul, size_add, size_add]; exact le_of_eq (by ring)

theorem Grows.graphJets {a b : V} (n : a ≠ b) (h : Grows W t L s) (δ) {r : Width} (p : t.Pos) (l : ∀ j, r j ≤ W * t j) :
    Grows (6 * (6 * W)) t L (graphJets L a b δ r s) := by
  rw [Diag.graphJets, (isBox_graph n δ).app_eq]
  exact (h.along n δ _ (l _)).along n δ _ ((l _).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by omega)) (p _).le))

end Diag
end SteinbergForms.Lam
