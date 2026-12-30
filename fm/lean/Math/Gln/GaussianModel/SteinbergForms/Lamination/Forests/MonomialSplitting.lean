import Gln.GaussianModel.SteinbergForms.Lamination.Forests.NefBound
import Gln.GaussianModel.SteinbergForms.Lamination.Forests.PoincareSeries
import Gln.GaussianModel.SteinbergForms.Lamination.LocalIdeals.PowerOfIdealSum
noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal Pointwise
open Finset

variable [SteinbergRankThree.Datum] {σ : Scale} {P Γ H V J α : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]
  {μ ρ Θ : σ → H → P → ℝ≥0} {t top : ℝ}

theorem mem_of_le_size {L : Cuts K P H} {A : L.Sub} {s} (l : L.Le s fun i g z => size t i * ρ i g z) (h : ∀ s, L.Le s ρ → s ∈ A) : s ∈ A :=
  Submodule.span_le.2 h (mem_span_le.2 ⟨t, l⟩)

def Divides (L : Cuts K P H) (ρ : σ → H → P → ℝ≥0) (τ : α → σ → H → P → ℝ≥0) (p : α → Prop) : Prop := ∀ ⦃Θ⦄, IsNef Θ → ∀ ⦃s⦄,
  (L.Le s fun i g z => Θ i g z * ρ i g z) → ∀ ⦃A : L.Sub⦄, (∀ a, p a → ∀ s, (L.Le s fun i g z => Θ i g z * τ a i g z) → s ∈ A) → s ∈ A

theorem Divides.prod [Nonempty α] {L : Cuts K P H} {ρ : V → σ → H → P → ℝ≥0} {τ : V → α → σ → H → P → ℝ≥0} {p : V → α → Prop}
    (h : ∀ v, Divides L (ρ v) (τ v) (p v)) (a : ∀ v, IsNef (ρ v)) (b : ∀ v a, p v a → IsNef (τ v a)) (S : Finset V) :
    Divides L (fun i g z => ∏ v ∈ S, ρ v i g z) (fun (a : V → α) i g z => ∏ v ∈ S, τ v (a v) i g z) fun a => ∀ v ∈ S, p v (a v) := by
  classical
  induction S using Finset.induction with
  | empty => exact fun _ _ s l _ k => k (Classical.arbitrary _) (by simp) s l
  | insert v S new ih =>
    refine fun Θ n s l A k => h v (n.mul (.prod (s := S) fun v _ => a v)) (l.trans fun i g z => le_of_eq (by simp only [prod_insert new]; ring)) fun x o s l =>
      ih (n.mul (b v x o)) (l.trans fun i g z => (mul_right_comm ..).le) fun y q s l => k (update y v x) (by grind) s (l.trans fun i g z => le_of_eq ?_)
    simp only [prod_insert new, update_self, mul_assoc]; congr 2
    exact prod_congr rfl fun u m => by rw [update_of_ne (ne_of_mem_of_not_mem m new)]

variable [Group Γ] [MulAction Γ P] [MulAction Γ H] [Fintype J]

def Test.Passes (x : Test P V J) (top : ℝ) (θ : V → J → P → ℝ≥0) (a : V → J → ℝ) : Prop :=
  ∃ v ∈ x.S, x.θ v = θ v ∧ (∃ j, x.β v j ≤ a v j) ∨ x.θ v ≠ θ v ∧ ∑ j, x.β v j < top

namespace Cross
variable (X : Cross P Γ H V J)

def piece (top : ℝ) (v : V) (θ : J → P → ℝ≥0) (a : J → ℝ) (i : σ) (g : H) (z : P) : ℝ≥0 :=
  X.weight v {θ}ᶜ g z ^ expo top i * ∏ j, X.axis v θ j g z ^ expo (a j) i

theorem controls_twist_pow_exponent (v t) : IsNefTimesTwistPower (fun (i : σ) (_ : H) z => X.twist v z ^ expo t i) (X.twist v) t := by
  simpa using IsNefTimesTwistPower.of_nef (σ := σ) (H := H) .one (X.nef_twist v).choose_spec.isNef t

theorem isNef_piece (o : 0 ≤ top) (v θ) {a : J → ℝ} (p : 0 ≤ a) (l : ∑ j, a j ≤ top) :
    IsNef fun (i : σ) g z => X.twist v z ^ expo (5 * top) i * X.piece top v θ a i g z := by
  classical
  suffices ∀ S : Finset J, IsNefTimesTwistPower (fun (i : σ) g z => X.twist v z ^ expo (5 * top) i * X.weight v {θ}ᶜ g z ^ expo top i *
      ∏ j ∈ S, X.axis v θ j g z ^ expo (a j) i) (X.twist v) (top - ∑ j ∈ S, a j) by simpa only [piece, mul_assoc] using (this univ).isNef
  intro S
  induction S using Finset.induction with
  | empty => simpa using (X.controls_twist_pow_exponent (σ := σ) v (5 * top)).mul (X.isSemiAfterTwist_twist_weight v {θ}ᶜ) o o (by linarith)
  | insert j S new ih =>
    convert ih.mul (X.controlled_axis_by_twist v θ j) (p j) (sub_nonneg.2 ((sum_le_univ_sum_of_nonneg (s := insert j S) p).trans l)) (by rw [sum_insert new]; linarith) using 4
    rw [prod_insert new]; ring

section
variable [OpensMeasurableSpace H] {L : Cuts K P H} {s : L.Fun} {v : V}

theorem chinese (h : IsNefTimesTwistPower μ (X.twist v) (4 * top)) (o : 0 < top) (E : Finset (J → P → ℝ≥0)) (l : L.Le s fun i g z => μ i g z * X.weight v (↑E)ᶜ g z ^ expo top i)
    {A : L.Sub} (k : ∀ θ s, (L.Le s fun i g z => μ i g z * X.weight v {θ}ᶜ g z ^ expo top i) → s ∈ A) : s ∈ A := by
  classical
  induction E using Finset.induction generalizing s with
  | empty => exact k 0 s (l.trans fun i g z => mul_le_mul_right (pow_le_pow_left' (X.weight_anti (by simp) v g z) _) _)
  | insert θ E _ ih =>
    obtain ⟨η, p, ap⟩ := X.apart v θ L.bounded
    obtain ⟨t, big⟩ := (IsCount.expo (σ := σ) (3 * top)).size_le_pow p
    refine mem_of_le_size (t := -t) (ρ := fun i g z => μ i g z * X.weight v (↑(insert θ E))ᶜ g z ^ expo top i *
      (X.weight v {θ} g z ⊔ X.weight v {θ}ᶜ g z) ^ expo (3 * top) i) (l.mono fun _ => big.mono fun i big g m z _ => ?_) fun s l => ?_
    · grw [← show η ≤ X.weight v {θ} g z ⊔ X.weight v {θ}ᶜ g z from ap g (subset_closure m) z, ← big, mul_left_comm, ← size_add]; simp
    obtain ⟨x, a, b⟩ := (h.mul (u := 3 * top) (X.isSemiAfterTwist_twist_weight v _) o.le (by linarith) (by linarith)).skoda_two (t := top) (u := top) (X.isSemiAfterTwist_twist_weight v _) (X.isSemiAfterTwist_twist_weight v _)
      (by linarith) (by linarith) l
    refine sub_add_cancel s x ▸ add_mem (k θ _ (b.trans fun i g z => ?_)) (ih (a.trans fun i g z => ?_))
    · exact mul_le_mul_left (mul_le_of_le_one_right' (pow_le_one' (X.weight_le_one ..) _)) _
    · dsimp only; rw [mul_assoc, ← mul_pow]; gcongr; exact X.weight_mul_le (by grind) v g z

theorem divides [Nonempty J] (L : Cuts K P H) (v) (o : 0 < top) (E : Finset (J → P → ℝ≥0)) {w} (p : 0 ≤ w) (le : w ≤ top) (lt : t < w) :
    Divides L (fun i g z => X.twist v z ^ expo (5 * top) i * X.weight v .univ g z ^ expo w i * X.weight v (↑E)ᶜ g z ^ expo top i)
      (fun (x : _ × _) i g z => X.twist v z ^ expo (5 * top) i * X.piece top v x.1 x.2 i g z) fun x => 0 ≤ x.2 ∧ t < ∑ j, x.2 j ∧ ∑ j, x.2 j ≤ top := by
  intro Θ n s l A k
  have pay := (X.controls_twist_pow_exponent v (5 * top)).mul_left n
  simp only [piece, ← mul_assoc] at l k
  refine X.chinese (pay.mul (X.isSemiAfterTwist_twist_weight v .univ) p (by linarith) (by linarith)) o E l fun θ s l =>
    (pay.mul (X.isSemiAfterTwist_twist_weight v {θ}ᶜ) o.le p (by linarith)).skoda (X.controlled_axis_by_twist v θ) p lt (A := A.toAddSubmonoid) (l.trans fun i g z => ?_)
      fun a x y z => k (θ, a) ⟨x, y, z.trans le⟩
  refine (mul_right_comm ..).trans_le (mul_le_mul_right (pow_le_pow_left' ((X.weight_anti (Set.subset_univ {θ}) v g z).trans ?_) _) _)
  by_cases m : g ∈ X.leaves v θ <;> simp only [weight_singleton, axis, m, ite_true, ite_false, sup_const univ_nonempty, le_rfl]

theorem mem_ker_passes [Fintype V] (w : IsWeight μ) (o : 0 ≤ top) {θ a} (l : L.Le s fun i g z => μ i g z * ∏ v, X.piece top v (θ v) (a v) i g z) :
    s ∈ X.ker L fun x _ => x.Passes top θ a := mem_ker_of fun x Z m h g₀ y => by
  obtain ⟨v, mem, k⟩ := (h g₀ y).2
  have one (v j g z) := (X.controlled_axis_by_twist (σ := σ) v (θ v) j).2 g z
  have b (v i g z) : ∏ j, X.axis v (θ v) j g z ^ expo (a v j) (i : σ) ≤ 1 := prod_le_one fun j _ => pow_le_one' (one ..) _
  have : s ∈ L.vanish (X.piece top v (θ v) (a v)) := vanish_mono (.of_forall fun i g z => (prod_le_prod_of_subset_of_le_one (f := fun v => X.piece top v (θ v) (a v) i g z) (subset_univ {v}) fun v _ _ =>
    mul_le_one' (pow_le_one' (X.weight_le_one ..) _) (b ..)).trans_eq (prod_singleton ..)) ⟨_, w, l⟩
  have act (g y) := (h g y).1.2 v mem
  obtain ⟨e, j, l⟩ | ⟨n, l⟩ := k
  · refine mem_box mem j (vanishTo_pow (L := L) (x.θ v j) .. ▸ vanishTo_anti (fun z => pow_le_one' (X.le_one (act _ y) j z) _) l
      (only_mem_vanish_of_le m this (.of_forall fun i g y z => mul_le_of_le_one_of_le (pow_le_one' (X.weight_le_one ..) _) ?_)))
    exact (prod_le_prod_of_subset_of_le_one (subset_univ {j}) fun j _ _ => pow_le_one' (one ..) _).trans (by simp [axis, ← e, act g y])
  refine (vanishTo_sup (θ := fun j z => x.θ v j z ^ X.p v j) (fun j => ⟨fun z => pow_le_one' (X.le_one (act _ y) j z) _, _, _, X.twist_pos v,
    (X.nef_twist v).choose_spec.mono le_sup_left, (X.nef (act _ y) j).choose_spec.mono le_sup_right⟩) o l).trans (iSup_le fun j s h => mem_box mem j (vanishTo_pow (L := L) (x.θ v j) .. ▸ h))
      (only_mem_vanish_of_le m this (.of_forall fun i g y z => mul_le_of_le_of_le_one (pow_le_pow_left' ?_ _) (b ..)))
  exact (X.weight_anti (A := {x.θ v}) (Set.singleton_subset_iff.2 n) v g z).trans (by simp only [weight_singleton, act g y, ite_true, le_rfl])

end

variable [Fintype V] (p : Polarisation P Γ) (j : Cocycle σ P Γ)

structure Room (μ ρ : σ → H → P → ℝ≥0) (top : ℝ) : Prop where
  pos : 0 < top
  fade : ∃ δ, DecaysPolynomially p.ω δ
  across : X.Across ρ
  isMetric : IsMetric μ
  isSchwarz : IsSchwarz ρ
  keeps : j.Keeps fun i g z => μ i g z * ρ i g z
  wide : ∃ Θ, IsWide p.ω Θ ∧ ∀ᶠ i in σ.𝒰, ∀ g z, μ i g z * ρ i g z = Θ i g z * (∏ v, X.twist v z) ^ expo (5 * top) i

def IsPiece (L : Cuts K P H) (μ : σ → H → P → ℝ≥0) (top : ℝ) (θ : V → J → P → ℝ≥0) (a : V → J → ℝ) (φ : L.Fun) : Prop :=
  ∃ ν, IsNefTimesTwistPower ν (fun z => ∏ v, X.twist v z) (5 * top) ∧ j.Decays ν ∧ ν ≤ μ ∧ L.Le φ fun i g z => ν i g z * ∏ v, X.piece top v (θ v) (a v) i g z

variable {X p j} [IsLamination P Γ H] {L : Label K P Γ H} {s : L.Fun}

omit [IsLamination P Γ H] in
theorem prod_piece_le (θ : V → J → P → ℝ≥0) (a : V → J → ℝ) (i : σ) (g z) : ∏ v, X.piece top v (θ v) (a v) i g z ≤ 1 :=
  prod_le_one fun _ _ => mul_le_one' (pow_le_one' (X.weight_le_one ..) _) (prod_le_one fun _ _ => pow_le_one' ((X.controlled_axis_by_twist (σ := σ) ..).2 g z) _)

theorem IsPiece.feeds {θ a Z} (h : X.IsPiece j L.toCuts μ top θ a s) (w : IsWeight μ) (k : j.Keeps μ) (m : MeasurableSet Z) : L.only Z s ∈ feeds j L (L.T j μ) := by
  obtain ⟨ν, -, d, le, l⟩ := h
  replace l : L.Le (L.only Z s) ν := l.only m fun _ => .of_forall fun i g _ z _ => mul_le_of_le_one_right' (prod_piece_le ..)
  exact ⟨Label.decays_of_le l d, L.series_mem _, Submodule.subset_span (Label.le_series (l.trans le) w k)⟩

theorem IsPiece.series_mem {θ a Z} {O : Test P V J → H → Prop} (h : X.IsPiece j L.toCuts μ top θ a s) (o : 0 ≤ top) (ac : X.Across ρ) (m : MeasurableSet Z)
    (inv : ∀ x (γ : Γ) g, O x (γ • g) → O (x.comp γ) g) (k : ∀ x, ∀ g ∈ Z, O x g → x.Passes top θ a) : L.series j (L.only Z s) ∈ X.ker L.toCuts O := by
  lamination_instances P Γ H
  obtain ⟨ν, w, -, -, l⟩ := h
  exact series_mem_ker ac inv j (only_mem_ker m (X.mem_ker_passes w.1 o l) fun x g m _ => k x g m)

variable [Nonempty J]

theorem Room.mem_of_pieces (h : X.Room p j μ ρ top) (m : s ∈ L.T j fun i g z => μ i g z * ρ i g z) {t'} (lt : t < t')
    (low : s ∈ X.ker L.toCuts fun x _ => x.order top < t') {A : L.Sub}
    (k : ∀ θ (a : V → J → ℝ), 0 ≤ a → (∀ v, ∑ j, a v j ≤ top) → t < ∑ v, ∑ j, a v j →
      ∀ φ, X.IsPiece j L.toCuts (fun i g z => μ i g z * ρ i g z) top θ a φ → L.only .univ φ ∈ feeds j L A) : s ∈ A := by
  lamination_instances P Γ H
  have o := h.pos
  obtain ⟨M, N, u, q, eq, a, b⟩ : ∃ (M N : ℕ) (u : ℝ), 0 < u ∧ M * u = top ∧ t < N * u ∧ (N = 0 ∨ (N + Fintype.card V * Fintype.card J) * u ≤ t') := by
    obtain ⟨M, l, p⟩ := ((((tendsto_const_div_atTop_nhds_zero_nat top).const_mul (1 + Fintype.card V * Fintype.card J : ℝ)).eventually_le_const
      (u := t' - t) (by simpa)).and (eventually_gt_atTop 0)).exists
    have q : 0 < top / M := by positivity
    obtain n | n := lt_or_ge t 0
    · exact ⟨M, 0, _, q, by field, by simpa, .inl rfl⟩
    refine ⟨M, ⌊t / (top / M)⌋₊ + 1, _, q, by field, (div_lt_iff₀ q).1 (Nat.lt_succ_floor _), .inr ?_⟩
    have := (le_div_iff₀ q).1 (Nat.floor_le (div_nonneg n q.le)); push_cast; linarith
  obtain ⟨u₂, ⟨q₂, l₂⟩, a⟩ := (Eventually.and (Ioo_mem_nhdsLT q) (nhdsWithin_le_nhds (((continuous_const_mul (N : ℝ)).tendsto u).eventually_const_lt a))).exists
  obtain ⟨u₁, l₂, l₁⟩ := exists_between l₂
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt (sub_pos.2 a) (Fintype.card V)
  obtain ⟨C, bound⟩ := exists_le_mixed (M := M) h.across q b h.isMetric h.isSchwarz h.keeps m (by rwa [eq])
  obtain ⟨Θ, wide, same⟩ := h.wide
  obtain ⟨δ, fade⟩ := h.fade
  have W := h.isMetric.1.mul h.isSchwarz.1
  have tw : IsNef fun (_ : σ) (_ : H) z => ∏ v, X.twist v z := .prod fun v _ => (X.nef_twist v).choose_spec.isNef
  have mix := X.controlled_mixed_weight (σ := σ) M N fun _ => .univ
  have five : M * u ≤ 5 * top := by linarith
  replace bound := (((IsNefTimesTwistPower.mk W tw ⟨Θ, wide.isNef p.ample, same⟩).mul_left (.size C)).mono (by positivity) five).pow.le_of_approx mix (q₂.trans l₂).le l₁ bound
  obtain ⟨R, series⟩ := fade.exists_series L
  choose E far using fun v => X.exists_prod v R L.bounded
  have rest := IsSemiAfterTwist.prod (S := univ) fun v _ => X.isSemiAfterTwist_twist_weight (σ := σ) v (↑(E v))ᶜ
  have pay : IsNefTimesTwistPower (fun (i : σ) (_ : H) z => (∏ v, X.twist v z) ^ expo (5 * top) i) (fun z => ∏ v, X.twist v z) (5 * top) := by simpa using IsNefTimesTwistPower.of_nef .one tw _
  have obj586 := ((pay.mul (u := M * u) rest o.le (by positivity) (by linarith)).pow).mono (q₂.trans l₂).le l₁.le
  have w₁ := wide.mul_right ((pay.mono (by positivity) five).pow.mul mix (q₂.trans l₂).le le_rfl (by linarith)).isNef
  obtain ⟨c, series, nef, pos : 0 < c⟩ := ((series j _ _ w₁
    ((h.keeps.mul_right (τ := fun i g z => X.mixed M N (fun _ => .univ) g z ^ expo u₁ i) (.of_invariant (by simp [mixed_smul]))).congr
      (same.mono fun i e => by simp only [e, mul_assoc]))
    (wide.mul_right (obj586.mul mix (q₂.trans l₂).le le_rfl (by simp)).isNef)
    (fun i g z => mul_le_mul_right (mul_le_mul_left (mul_le_of_le_one_right' (pow_le_one' (rest.2 g z) _)) _) _) fun i g m z r => by
      rw [prod_eq_one (f := fun v => X.weight v _ g z) fun v _ => (far v _ g (subset_closure m) z r).trans (prod_eq_one fun θ m => by simp [m])]; simp).and
    ((fade.isNef p.ample wide).and self_mem_nhdsWithin)).exists
  obtain ⟨φ, T, l, rfl⟩ := series s ((Label.mem_T w₁.1).2 ⟨m.1, C, bound.mono fun _ => same.mono fun i e g _ z _ => by simp only [e, mul_assoc, le_rfl]⟩)
  refine (mem_of_le_size (A := feeds j L A) l fun φ l => ?_).2
  refine (obj586.mul_left nef).skoda (X.controlled_prod_weight_pow M N fun _ => .univ) (q₂.trans l₂).le l₂ (A := (feeds j L A).toAddSubmonoid)
    (l.trans fun i g z => le_of_eq (by simp only [mixed]; ring)) fun x x₀ x₁ x₂ φ l => ?_
  let w (v) := ∑ k : mixes V M N, k.1 v * x k
  have w₀ (v) : 0 ≤ w v := sum_nonneg fun k _ => mul_nonneg (by simp) (x₀ k)
  have w₁ (v) : w v ≤ top := le_trans (sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((mem_mixes.1 k.2).1 v)) (x₀ k))
    (by grw [← mul_sum, x₂, l₁.le, eq])
  have w₂ : N * u₂ ≤ ∑ v, w v := by
    grw [x₁.le, mul_sum]; rw [sum_comm]; refine sum_le_sum fun k _ => ?_
    rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (mod_cast (mem_mixes.1 k.2).2) (x₀ k)
  refine Divides.prod (fun v => X.divides L.toCuts v o (E v) (w₀ v) (w₁ v) (sub_lt_self _ e))
    (fun v => (((X.controls_twist_pow_exponent v _).mul (X.isSemiAfterTwist_twist_weight v _) (w₀ v) o.le (by linarith [w₁ v])).mul (X.isSemiAfterTwist_twist_weight v _) o.le le_rfl (by simp)).isNef)
    (fun v a k => X.isNef_piece o.le v _ k.1 k.2.2) univ nef (l.mono fun _ => ?_) (A := feeds j L A) fun y hy φ l => ?_
  · filter_upwards [eventually_all.2 fun v => scaledExponent_sum (S := univ) (t := fun k : mixes V M N => k.1 v * x k) fun k _ => mul_nonneg (by simp) (x₀ k),
      eventually_all.2 fun v => eventually_all.2 fun k : mixes V M N => eventually_exponent_nat_mul (k.1 v) (x k)] with i a b g _ z _
    simp only [w, a, b, prod_mul_distrib, ← prod_pow, ← prod_pow_eq_pow_sum, pow_mul]; rw [Finset.prod_comm]; exact le_of_eq (by ring)
  replace l : L.Le φ fun i g z => μ i g z * ρ i g z * δ z ^ expo c i * ∏ v, X.piece top v (y v).1 (y v).2 i g z :=
    l.mono fun _ => same.mono fun i e g _ z _ => le_of_eq (by dsimp only; rw [e, prod_mul_distrib, prod_pow]; ring)
  have W' := W.mul (fade.isWeight.power (.expo c))
  refine l.1 ▸ k (fun v => (y v).1) (fun v => (y v).2) (fun v => (hy v (by simp)).1) (fun v => (hy v (by simp)).2.2) ?_ φ
    ⟨_, ⟨W', tw, _, nef, same.mono fun i e g z => by rw [e, mul_right_comm]⟩, fade.decays h.keeps W W' pos fun _ _ _ => le_rfl,
      fun i g z => mul_le_of_le_one_right' (pow_le_one' (fade.le_one z) _), l⟩
  refine lt_of_lt_of_le ?_ (sum_le_sum fun v m => (hy v m).2.1.le)
  simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]; linarith

end Cross
end SteinbergForms.Lam
