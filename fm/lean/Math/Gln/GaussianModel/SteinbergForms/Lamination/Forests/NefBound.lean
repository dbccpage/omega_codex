import Gln.GaussianModel.SteinbergForms.Lamination.Forests.InvariantFamilies
noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal Pointwise
open Finset

variable [SteinbergRankThree.Datum] {σ : Scale} {P Γ H V J : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] [Fintype J]
  [Fintype V]

open Classical in
variable (V) in
def mixes (M N : ℕ) : Finset (V → ℕ) := (Iic fun _ => M).filter fun k => N ≤ ∑ v, k v

omit [SteinbergRankThree.Datum] in
theorem mem_mixes {M N k} : k ∈ mixes V M N ↔ (∀ v, k v ≤ M) ∧ N ≤ ∑ v, k v := by simp [mixes, Pi.le_def]

namespace Cross
variable (X : Cross P Γ H V J) (M N : ℕ) (A : V → Set (J → P → ℝ≥0))

def mixed (g : H) (z : P) : ℝ≥0 := univ.sup fun k : mixes V M N => ∏ v, X.weight v (A v) g z ^ k.1 v

theorem controlled_prod_weight_pow (k : mixes V M N) : IsSemiAfterTwist σ (fun z => (∏ v, X.twist v z) ^ M) fun g z => ∏ v, X.weight v (A v) g z ^ k.1 v := by
  simpa only [prod_pow] using IsSemiAfterTwist.prod (S := univ) fun v _ => (X.isSemiAfterTwist_twist_weight (σ := σ) v (A v)).pow_of_le (X.nef_twist v).choose_spec.isNef ((mem_mixes.1 k.2).1 v)

theorem controlled_mixed_weight : IsSemiAfterTwist σ (fun z => (∏ v, X.twist v z) ^ M) (X.mixed M N A) := .finsetSup fun k _ => X.controlled_prod_weight_pow M N A k

theorem mixed_smul (γ : Γ) (g z) : X.mixed M N (fun _ => .univ) (γ • g) (γ • z) = X.mixed M N (fun _ => .univ) g z := by simp only [mixed, weight_smul]

variable {X M N} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {μ ρ : σ → H → P → ℝ≥0} {t u : ℝ} (ac : X.Across ρ) (q : 0 < u)
  (low : N = 0 ∨ (N + Fintype.card V * Fintype.card J) * u ≤ t)
include ac q low

theorem mem_vanish_mixed [OpensMeasurableSpace H] {L : Cuts K P H} {s} (w : IsWeight ρ) (m : s ∈ L.vanish ρ) (h : s ∈ X.ker L fun x _ => x.order (M * u) < t)
    (θ : V → J → P → ℝ≥0) : s ∈ L.vanish fun i g z => X.mixed M N ({θ ·}) g z ^ expo u i * ρ i g z := by
  classical
  rw [← only_univ_of_vanish m]
  refine only_mem_of_fine .univ ?_
  filter_upwards [eventually_all.2 fun v => fine_mem (X.measurable v (θ v))] with Y same _
  let S : Finset V := {v | Y.pt ∈ X.leaves v (θ v)}
  replace same (v g) (y : g ∈ Y.set) : g ∈ X.leaves v (θ v) ↔ v ∈ S := by simp [S, same v g y]
  let x (k : Finset V × (V → J → ℕ)) : Test P V J := ⟨k.1, θ, (k.2 · · * u)⟩
  have := (ac S θ Y.pt fun v => (same v _ Y.mem).2).mem_iSup w {k ∈ S.powerset ×ˢ Iic fun _ _ => M | (x k).order (M * u) < t} (fun k => {n | n.1 ∈ k.1})
    (fun k n => X.p n.1 n.2 * (x k).β n.1 n.2) (only_mem_vanish Y.measurable m) fun k o =>
      have l : k.1 ⊆ S := mem_powerset.1 (mem_product.1 (mem_filter.1 o).1).1
      map_mem_biSup 1 (mem_ker.1 h (x k) _ Y.measurable fun g y => ⟨⟨fun _ _ => by dsimp [x]; positivity, fun v m => (same v g y).2 (l m)⟩, (mem_filter.1 o).2⟩)
        fun n m _ h => by exact mem_biSup n (And.intro (product_subset_product_left l m) (mem_product.1 m).1) h
  rw [← Y.set.inter_self, ← only_only Y.measurable Y.measurable]
  refine map_mem_biSup _ this fun a ⟨pos, out⟩ s m => only_mem_vanish_of_le Y.measurable m ?_
  have p (v j) : 0 < X.p v j * u := mul_pos (Nat.cast_pos.2 (X.pos v j)) q
  obtain ⟨k, le, lt⟩ : ∃ k : V → J → ℕ, (∀ v j, k v j * (X.p v j * u) ≤ a (v, j)) ∧ ∀ v j, a (v, j) < (k v j + 1) * (X.p v j * u) :=
    ⟨fun v j => ⌊a (v, j) / (X.p v j * u)⌋₊, fun v j => (le_div_iff₀ (p v j)).1 (Nat.floor_le (div_nonneg (pos _) (p v j).le)),
      fun v j => (div_lt_iff₀ (p v j)).1 (Nat.lt_floor_add_one _)⟩
  let T := {v ∈ S | ∑ j, k v j < M}
  let n (v) := if v ∈ T then ∑ j, k v j else M
  have mix : n ∈ mixes V M N := mem_mixes.2 ⟨fun v => by grind, not_lt.1 fun l => by
    obtain ⟨⟨v, j⟩, -, m : v ∈ T, b⟩ := out (T, fun v j => min (k v j + 1) M) <| mem_filter.2 ⟨by simp [T, Pi.le_def], by
      refine lt_of_le_of_lt (b := ∑ v, (n v + Fintype.card J) * u) (sum_le_sum fun v _ => ?_) (lt_of_lt_of_le ?_ (low.resolve_left (by omega)))
      · by_cases m : v ∈ T <;> simp only [x, n, m, ite_true, ite_false, ← sum_mul] <;> gcongr <;> norm_cast
        · exact (sum_le_sum fun _ _ => min_le_left ..).trans (by simp [sum_add_distrib])
        · simp
      · rw [← sum_mul]; gcongr; norm_cast; simpa [sum_add_distrib]⟩
    simp only [x, min_eq_left (Nat.succ_le_of_lt ((single_le_sum_of_canonicallyOrdered (mem_univ j)).trans_lt (mem_filter.1 m).2)), Nat.cast_succ] at b
    linarith [lt v j]⟩
  filter_upwards [eventually_all.2 fun v => eventually_all.2 fun j => (scaledExponent_mono (le v j)).and ((eventually_exponent_nat_mul (k v j) (X.p v j * u)).and (eventually_exponent_nat_mul (X.p v j) u))]
    with i e g y z
  refine mul_le_mul_left (le_trans ?_ (pow_le_pow_left' (le_sup (mem_univ (⟨n, mix⟩ : mixes V M N))) _)) _
  rw [monomial, prod_product, ← prod_pow, ← Fintype.prod_extend_by_one]
  refine prod_le_prod fun v _ => ?_
  split_ifs with m; swap; · simp [weight_singleton, same v g y, m]
  refine le_trans ?_ (pow_le_pow_left' (pow_le_pow_right_of_le_one' (X.weight_le_one ..) (show n v ≤ ∑ j, k v j by grind)) _)
  rw [← prod_pow_eq_pow_sum, ← prod_pow, weight_singleton, ite_eq_left_iff.2 (absurd ((same v g y).2 m))]
  refine prod_le_prod fun j _ => (pow_le_pow_right_of_le_one' (X.le_one ((same v g y).2 m) j z) (e v j).1).trans ?_
  grw [← le_sup (mem_univ j), (e v j).2.1, (e v j).2.2]; exact le_of_eq (by ring)

theorem exists_le_mixed [IsLamination P Γ H] {L : Label K P Γ H} {j : Cocycle σ P Γ} {s} (w : IsMetric μ) (r : IsSchwarz ρ)
    (k : j.Keeps fun i g z => μ i g z * ρ i g z) (m : s ∈ L.T j fun i g z => μ i g z * ρ i g z) (h : s ∈ X.ker L.toCuts fun x _ => x.order (M * u) < t) :
    ∃ C : ℤ, ∀ η > 0, L.Le s fun i g z => size C i * (μ i g z * ρ i g z) * (X.mixed M N (fun _ => .univ) g z ⊔ η) ^ expo u i := by
  classical
  lamination_instances P Γ H
  obtain ⟨m, t₀, b⟩ := (Label.mem_T (w.1.mul r.1)).1 m
  simp only [← mul_assoc] at b
  choose τ wτ l using fun θ => show ∃ _, _ from mem_vanish_mixed ac q low r.1 ⟨_, ((IsMetric.size t₀).mul w).1, b⟩ h θ
  obtain ⟨R, fund⟩ := IsLamination.cocompact (P := P) (Γ := Γ) L.isOpen_window L.nonempty
  choose E B near using fun v => X.exists_nearest v R L.bounded
  let D := univ.sup fun k : mixes V M N => ∏ v, B v ^ k.1 v
  obtain ⟨C, big⟩ := (tendsto_intCast_atTop_atTop.eventually ((Fintype.piFinset E).eventually_all.2 fun θ _ =>
    (((wτ θ).mul ((IsWeight.const D).power (.expo u))).div w).eventually_le R L.bounded)).exists
  refine ⟨C, fun η p => ?_⟩
  let ν i g z := size C i * μ i g z * (X.mixed M N (fun _ => .univ) g z ⊔ η) ^ expo u i
  have W : IsMetric ν := ((IsMetric.size C).mul w).mul (((IsMetric.const p).sup_left (X.controlled_mixed_weight M N _).1).power (.expo u))
  have inf (F : Finset (V → J → P → ℝ≥0)) : ∃ π, IsMetric π ∧ L.Le s (π * ρ) ∧
      ∀ θ ∈ F, ∀ i g z, π i g z ≤ τ θ i g z * X.mixed M N ({θ ·}) g z ^ expo u i ⊔ ν i g z := by
    induction F using Finset.induction with
    | empty => exact ⟨_, (IsMetric.size t₀).mul w, b, by simp⟩
    | insert θ F _ ih =>
      obtain ⟨π, a, b, c⟩ := ih
      have x := W.sup_left ((wτ θ).mul ((X.controlled_mixed_weight M N ({θ ·})).1.power (.expo u)))
      exact ⟨_, x.inf a, r.le_inf x a ((l θ).trans fun i g z => (mul_assoc ..).ge.trans (mul_le_mul_left le_sup_left _)) b,
        (forall_mem_insert ..).2 ⟨fun _ _ _ => inf_le_left, fun θ m i g z => inf_le_of_right_le (c θ m i g z)⟩⟩
  obtain ⟨π, a, b, c⟩ := inf (Fintype.piFinset E)
  have e : (fun i g z => size C i * (μ i g z * ρ i g z) * (X.mixed M N (fun _ => .univ) g z ⊔ η) ^ expo u i) = ν * ρ := by
    ext i g z : 3; simp only [Pi.mul_apply, ν]; ring
  refine Label.le_of_schwarz m (e ▸ r.mul_left W) ((k.mul_left (.const _)).mul_right (.of_invariant (by simp [mixed_smul]))) (a.div W)
    (e ▸ b.mono fun R => (W.eventually_pos R L.bounded).mono fun i p g m z r => ?_) (R := R) .rfl fund ?_
  · simp only [Pi.mul_apply]; rw [← mul_assoc, div_mul_cancel₀ _ (p g (subset_closure m) z r).ne']
  filter_upwards [(Fintype.piFinset E).eventually_all.2 big, w.eventually_pos R L.bounded] with i big pos ⟨g, z⟩ ⟨m, r⟩
  replace m := subset_closure m
  choose θ o le using (near · g m z r)
  replace o := Fintype.mem_piFinset.2 o
  refine div_le_one_of_le₀ ((c θ o i g z).trans (sup_le ?_ le_rfl)) zero_le
  have : X.mixed M N ({θ ·}) g z ≤ D * X.mixed M N (fun _ => .univ) g z := Finset.sup_le fun k o =>
    le_trans (by rw [← prod_mul_distrib]; exact prod_le_prod fun v _ => by grw [le v, mul_pow]) (mul_le_mul' (le_sup o) (le_sup o))
  grw [this, mul_pow, ← mul_assoc, (div_le_iff₀ (pos g m z r)).1 (big θ o g m z r)]
  exact mul_le_mul_right (pow_le_pow_left' le_sup_left _) _

end Cross
end SteinbergForms.Lam
