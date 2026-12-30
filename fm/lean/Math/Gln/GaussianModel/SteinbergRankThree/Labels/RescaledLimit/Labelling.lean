import Gln.GaussianModel.SteinbergRankThree.Labels.RescaledLimit.TameLimit
import Gln.GaussianModel.SteinbergRankThree.Labels.RescaledLimit.Cuts
import Gln.GaussianModel.SteinbergRankThree.Adic.OrdinaryOperatorLaws

noncomputable section

namespace SteinbergRankThree.Limit
open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory IteratedLimitData
open scoped Pointwise

variable [Datum] {P Γ H : Type} [Leaf P] [Group Γ] [MulAction Γ P] [LeafAction P Γ]

section
variable {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K] (R : Chart fun i => Jet P (σ.N i))

private def pull (γ : Γ) (z : P) : Bop K := ordOp K R fun i => jetPull (σ.N i) (γ • ·) z

private theorem pull_mul (γ δ : Γ) {y z : P} (e : δ • z = y) : pull K R δ z * pull K R γ y = pull K R (γ * δ) z := by
  have f := LeafAction.isFn (P := P) (Γ := Γ)
  simp only [pull, ← e, ← ordOp_mul R (ordinary_jetPull (f _) _) (ordinary_jetPull (f _) _), ← jetPull_comp (f δ) (f γ), mul_smul]

end

variable {π : IteratedLimitData} {K : ℕ × π.I → Lin} [∀ p, Tensor (K p)] [∀ p, ValuedField (K p)] [∀ p, AdicField π.old (K p)] (V : π.Field K)
  [MulAction Γ H] [TopologicalSpace H] [MeasureSpace H] [Transversal Γ H] {Z₀ : Set H}

theorem IteratedLimitData.Field.nonempty_labelling (h : ∀ (s : Finset Γ) (𝒵 n) (S : Set Site), 0 < n → S.Countable → S.Infinite → ∀ᶠ p in π.pairs,
    ∀ R : Chart fun x : π.old => Jet P (π.order p * π.old.N x), ordMap (K p) R (fun _ => 1) = 1 → Disjoint S R.sites →
      Nonempty (NearLabel (K p) Z₀ s 𝒵 n R S)) : Nonempty (Labelling P V.prod.K Γ Z₀) := by
  classical
  cases ‹Transversal Γ H›
  have : IsOrder π.new.N := ⟨1, by simp⟩
  obtain ⟨S, -, count, inf⟩ := (Set.infinite_univ (α := Site)).exists_subset_countable_infinite
  obtain ⟨R, d, one⟩ := exists_chart K (poly_card_jet (P := P) (o := π.new.N)) (fun x => nonempty_jet (π.new.N_pos x)) count
  obtain ⟨a, good⟩ := exists_diagonal (l := (π.pairs : Filter _)) (A := fun p => (Set H → Bop (K p)) × (Γ → P → (K p).Map Unit Unit))
    (p := fun (m : Γ × Γ × basicSets H × ℕ) p a => ∃ (s : Finset Γ) (𝒵 n : _) (N : NearLabel (t := π.order p) (K p) Z₀ s 𝒵 n (chart R p) S),
      a = (N.cut, N.c) ∧ m.1 ∈ s ∧ m.2.1 ∈ s ∧ m.2.2.1.1 ∈ 𝒵 ∧ m.2.2.2 ≤ n) fun F => by
    filter_upwards [one, h (F.image (·.1) ∪ F.image (·.2.1)) (F.image (·.2.2.1.1)) _ S (F.sup (·.2.2.2)).succ_pos count inf] with p one h
    obtain ⟨N⟩ := h (chart R p) one d
    exact ⟨_, fun m i => ⟨_, _, _, N, rfl, by grind, by grind, F.mem_image_of_mem _ i, Nat.le_succ_of_le (F.le_sup (f := (·.2.2.2)) i)⟩⟩
  obtain ⟨cut, isCut, t⟩ := V.scaled.exists_cut (μ := ProbabilityTheory.cond volume Z₀) (e := fun p => (a p).1) count <|
    (good (1, 1, default)).mono fun p ⟨_, _, _, N, e, _⟩ => e ▸ ⟨N.isCut, fun Z => ⟨N.on_cut Z, N.norm_cut Z⟩⟩
  choose c l tame using fun γ => IsEventuallyNearTame.exists_tame V (S := S) (R := R) (c := fun p => (a p).2 γ)
    (fun k => (good (γ, 1, default, k)).mono fun p ⟨_, _, n, N, e, m, _, _, l⟩ => by simp only [e]; exact ⟨N.on γ, n, l, N.tame γ m⟩) one count
  have late (z : P) {ε : ℝ} (p : 0 < ε) : ∃ k, ∀ n ≥ k, z ∈ region P n ∧ 1 / (n : ℝ) ≤ ε := let ⟨ρ, m⟩ := exists_region z
    eventually_atTop.1 (((eventually_ge_atTop ρ).mono fun _ l => region_mono l m).and (tendsto_one_div_atTop_nhds_zero_nat.eventually_le_const p))
  have pulls (γ : Γ) (z : P) := V.to_ordMap R (ordinary_jetPull (o := π.new.N) (LeafAction.isFn γ) z)
  have c_one (z) : c 1 z = 1 := Bop.ext <| (l 1 z).eq_of_near .one fun ε p => let ⟨k, h⟩ := late z p
    (good (1, 1, default, k)).mono fun p ⟨_, _, n, N, e, _, _, _, l⟩ => by rw [e]; exact (N.one z (h n l).1).trans (h n l).2
  have c_cut (γ z) (Z : basicSets H) (m : MeasurableSet Z.1) : c γ z * cut Z = cut (γ • Z.1) * c γ z :=
    Bop.ext <| ((l γ z).mul (t _).1).eq_of_near ((t _).1.mul (l γ z)) fun ε p => let ⟨k, h⟩ := late z p
      (good (γ, 1, Z, k)).mono fun p ⟨_, _, n, N, e, i, _, j, l⟩ => by rw [e]; exact (N.comm γ i Z j m z (h n l).1).trans (h n l).2
  have c_mul (γ δ z) : pull _ R δ z * c γ (δ • z) * pull _ R δ⁻¹ (δ • z) * c δ z = c (γ * δ) z * cut (δ⁻¹ • Z₀) :=
    Bop.ext <| ((((pulls ..).mul (l ..)).mul (pulls ..)).mul (l ..)).eq_of_near ((l ..).mul (t _).1) fun ε p => let ⟨k, h⟩ := late z p
      (good (γ, δ, default, k)).mono fun p ⟨_, _, n, N, e, i, j, _, l⟩ => by rw [e]; exact (N.mul γ i δ j z (h n l).1).trans (h n l).2
  have full : ordOp V.prod.K R (fun _ => 1) = 1 := Bop.ext ((V.to_ordMap R .one).unique .one one)
  have pull_one (z) : pull V.prod.K R (1 : Γ) z = 1 := by simpa [pull]
  refine ⟨S, count, R, full, d, cut, isCut, (t · |>.2.1), (t · |>.2.2), fun γ z => pull _ R γ⁻¹ (γ • z) * c γ z, by simp [c_one, pull_one],
    fun γ z Z m => ?_, fun γ δ z => ?_, fun γ => ?_⟩
  · have e := mul_cut_of_basic isCut (measurable_const_smul γ⁻¹) (by simpa only [Set.preimage_smul_inv] using c_cut γ z) m
    rw [mul_assoc, e, Set.preimage_smul_inv]; exact ((t _).2.1.commute_ordOp R d _).symm.left_comm _
  · rw [mul_assoc _ _ (cut _), ← c_mul]; simp [← mul_assoc, pull_mul, mul_smul]
  · change IsTame R S fun z => pull _ R γ z * _; simpa [← mul_assoc, pull_mul, pull_one] using tame γ

end SteinbergRankThree.Limit
