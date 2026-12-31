import Gln.GaussianModel.FormsAsCovers.Period.Basic
import Gln.GaussianModel.FormsAsCovers.Correspondence.Recurrences.Main

namespace FormsAsCovers.Period

open GaussianFoundations FormsAsCovers.Close MeasureTheory Filter Topology
open GaussianFoundations.Ideles (DegOne)

variable {Z : Flow} {φ ψ f g : Z → ℝ} {r δ : ℝ} {ν ν' : (Z → ℝ) → ℝ}

theorem eq_zero_of_le_mul {a C : ℝ} (h : ∀ᶠ δ in 𝓝[>] 0, |a| ≤ C * δ) : a = 0 :=
  abs_nonpos_iff.1 (ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) h)

def Under (δ : ℝ) (φ ψ : Z → ℝ) : Prop := ∀ σ, φ σ ≤ ψ σ ∧ ψ σ ≤ φ σ + δ

theorem Profile.support_le (a : Profile φ) (l : φ ≤ ψ) : φ.support ⊆ ψ.support := fun σ n z => n (((l σ).trans_eq z).antisymm (a.1 σ))

theorem Window.mono {s} (w : Window r s ψ) (a : Profile φ) (l : φ ≤ ψ) : Window r s φ := ⟨a, fun n => w.near (a.support_le l n)⟩

structure IsRadon (ν : (Z → ℝ) → ℝ) : Prop where
  add {φ ψ : Z → ℝ} : Profile φ → Profile ψ → ν (φ + ψ) = ν φ + ν ψ
  le {K} : IsCompact K → ∃ C, ∀ ψ, Profile ψ → ψ.support ⊆ K → ∀ b > 0, (∀ σ, ψ σ ≤ b) → |ν ψ| ≤ C * b

theorem isRadon_integral (c : Continuous f) : IsRadon fun ψ => ∫ σ, ψ σ * f σ := by
  refine ⟨fun a b => by simp [add_mul, integral_add (a.integrable_mul c) (b.integrable_mul c)], fun {K} k => ?_⟩
  obtain ⟨C, l⟩ := k.exists_bound_of_continuousOn c.continuousOn
  refine ⟨C * volume.real K, fun ψ a s b _ u => ?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) fun σ n => by simp [Function.support_subset_iff'.1 s σ n]]
  exact (norm_setIntegral_le_of_norm_le_const (f := fun σ => ψ σ * f σ) k.measure_lt_top fun σ m =>
    norm_mul_le_of_le ((abs_of_nonneg (a.1 σ)).trans_le (u σ)) (l σ m)).trans_eq (by ring)

theorem exists_glue (p : 0 < r) {m : ℝ → (Z → ℝ) → ℝ} (le : ∀ s, IsRadon (m s)) (same : ∀ {s s' ψ}, Window r s ψ → Window r s' ψ → m s ψ = m s' ψ) :
    ∃ ν, IsRadon ν ∧ ∀ {s ψ}, Window r s ψ → m s ψ = ν ψ := by
  obtain ⟨ρ, c, w, k⟩ := exists_partition Z p
  have add {s φ ψ} (a : Window r s φ) (b : Window r s ψ) := (le s).add a.1 b.1
  have zero (s) : m s 0 = 0 := by simpa using add (s := s) .zero .zero
  have eq {I : Finset ℝ} {ψ} (h : ∀ s ∉ I, ρ s * ψ = 0) : ∑' s, m s (ρ s * ψ) = ∑ s ∈ I, m s (ρ s * ψ) := tsum_eq_sum fun s n => by rw [h s n, zero]
  refine ⟨fun ψ => ∑' s, m s (ρ s * ψ), ⟨fun {φ ψ} a b => ?_, fun {K} o => ?_⟩, fun {s ψ} a => ?_⟩
  · have u {ψ} (a : Profile ψ) : Summable fun s => m s (ρ s * ψ) :=
      let ⟨I, k⟩ := k _ a.3; summable_of_ne_finset_zero (s := I) fun s n => by rw [(k ψ subset_closure).1 s n, zero]
    simp only [mul_add, add (w _ _ a) (w _ _ b), (u a).tsum_add (u b)]
  · obtain ⟨I, k⟩ := k K o
    choose C le using fun s => (le s).le o
    refine ⟨∑ s ∈ I, C s, fun ψ a l b p u => ?_⟩
    grw [eq (k ψ l).1, Finset.abs_sum_le_sum_abs, Finset.sum_mul]
    exact Finset.sum_le_sum fun s _ => le s _ (w s ψ a).1 (fun _ z => l (right_ne_zero_of_mul z)) b p fun σ =>
      (mul_le_of_le_one_left (a.1 σ) ((c s).2.2 σ)).trans (u σ)
  obtain ⟨I, k⟩ := k _ a.compact
  have sum (I : Finset ℝ) : Window r s (∑ i ∈ I, ρ i * ψ) ∧ m s (∑ i ∈ I, ρ i * ψ) = ∑ i ∈ I, m i (ρ i * ψ) := by
    induction I using Finset.cons_induction with
    | empty => exact ⟨.zero, zero s⟩
    | cons i I _ h =>
      have b := a.mul (c i).1 (c i).2.1
      rw [Finset.sum_cons, Finset.sum_cons, add b h.1, h.2, same b (w i ψ a.1)]; exact ⟨b.add h.1, rfl⟩
  beta_reduce
  rw [eq (k ψ subset_closure).1, ← (sum I).2, (k ψ subset_closure).2]

namespace IsRadon

variable (h : IsRadon ν)
include h

protected theorem zero : ν 0 = 0 := by simpa using h.add .zero .zero

protected theorem sub (k : IsRadon ν') : IsRadon fun ψ => ν ψ - ν' ψ :=
  ⟨fun a b => by rw [h.add a b, k.add a b]; ring, fun o => let ⟨C, x⟩ := h.le o; let ⟨C', y⟩ := k.le o
    ⟨C + C', fun ψ a s b p u => by grw [abs_sub, x ψ a s b p u, y ψ a s b p u, add_mul]⟩⟩

theorem moves (I : Finset ℕ) (c : ℕ → ℝ) (θ : ℕ → Z) : IsRadon fun ψ => ∑ j ∈ I, c j * ν (move (θ j) ψ) := by
  refine ⟨fun {φ ψ} a b => ?_, fun {K} k => ?_⟩
  · have e (θ) : ν (move θ (φ + ψ)) = ν (move θ φ) + ν (move θ ψ) := h.add (a.move θ) (b.move θ)
    simp [e, mul_add, Finset.sum_add_distrib]
  choose C l using fun θ : Z => h.le ((Homeomorph.mulLeft θ⁻¹).isCompact_preimage.2 k)
  refine ⟨∑ j ∈ I, |c j| * C (θ j), fun ψ a s b p u => ?_⟩
  grw [Finset.abs_sum_le_sum_abs, Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => by grw [abs_mul, l (θ j) _ (a.move (θ j)) (fun _ z => s z) b p fun _ => u _, mul_assoc]

theorem exists_near (a : Profile ψ) : ∃ C, ∀ δ > 0, ∀ φ, Profile φ → Under δ φ ψ → |ν ψ - ν φ| ≤ C * δ := by
  obtain ⟨C, l⟩ := h.le a.3
  refine ⟨C, fun δ p φ b u => ?_⟩
  have d : Profile (ψ - φ) := ⟨fun σ => sub_nonneg.2 (u σ).1, a.2.sub b.2, a.3.sub b.3⟩
  have e := h.add d b
  rw [sub_add_cancel] at e
  rw [e, add_sub_cancel_right]
  exact l _ d ((d.support_le (sub_le_self _ b.1)).trans subset_closure) δ p fun σ => sub_le_iff_le_add'.2 (u σ).2

theorem eq_zero (p : 0 < r) (z : ∀ s ψ, Window r s ψ → ∀ δ > 0, ∃ φ, Profile φ ∧ Under δ φ ψ ∧ ν φ = 0) (a : Profile ψ) : ν ψ = 0 := by
  refine a.induction (Q := (ν · = 0)) p (fun _ _ a b x y => by rw [h.add a b, x, y, add_zero]) fun s ψ w => ?_
  obtain ⟨C, l⟩ := h.exists_near w.1
  exact eq_zero_of_le_mul (C := C) (eventually_nhdsWithin_of_forall fun δ p => let ⟨φ, b, u, e⟩ := z s ψ w δ p; by simpa [e] using l δ p φ b u)

theorem isMeasure : IsMeasure fun ψ => ν ψ⁺ - ν ψ⁻ := by
  have pos {ψ} (m : ψ ∈ lipschitzCompactSupport Z) : Profile ψ⁺ := .posPart (lipschitzCompactSupport.continuous m) m.2
  have neg {ψ} (m : ψ ∈ lipschitzCompactSupport Z) : Profile ψ⁻ := pos (neg_mem m)
  have add (φ) (a : φ ∈ lipschitzCompactSupport Z) (ψ) (b : ψ ∈ lipschitzCompactSupport Z) : ν (φ + ψ)⁺ - ν (φ + ψ)⁻ = ν φ⁺ - ν φ⁻ + (ν ψ⁺ - ν ψ⁻) := by
    have e : (φ + ψ)⁺ + (φ⁻ + ψ⁻) = (φ + ψ)⁻ + (φ⁺ + ψ⁺) := by
      linear_combination posPart_sub_negPart (φ + ψ) - posPart_sub_negPart φ - posPart_sub_negPart ψ
    replace e := congrArg ν e
    rw [h.add (pos (add_mem a b)) ((neg a).add (neg b)), h.add (neg (add_mem a b)) ((pos a).add (pos b)), h.add (neg a) (neg b), h.add (pos a) (pos b)] at e
    linarith
  have le {K} (k : IsCompact K) : ∃ C, ∀ ψ ∈ lipschitzCompactSupport Z, ψ.support ⊆ K → ∀ b > 0, (∀ σ, |ψ σ| ≤ b) → |ν ψ⁺ - ν ψ⁻| ≤ C * b := by
    obtain ⟨C, l⟩ := h.le k
    have one (ψ) (m : ψ ∈ lipschitzCompactSupport Z) (s : ψ.support ⊆ K) (b) (p : 0 < b) (u : ∀ σ, |ψ σ| ≤ b) : |ν ψ⁺| ≤ C * b :=
      l _ (pos m) (fun σ z => s fun o => z (by simp [o])) b p fun σ => max_le (le_of_abs_le (u σ)) p.le
    refine ⟨2 * C, fun ψ m s b p u => (abs_sub _ _).trans ?_⟩
    have : |ν ψ⁻| ≤ _ := one (-ψ) (neg_mem m) (by simpa using s) b p (by simpa)
    linarith [one ψ m s b p u]
  refine ⟨add, fun c ψ m => ?_, fun K k => let ⟨C, l⟩ := le k; ⟨_, fun ψ m s => l ψ m (subset_closure.trans s) 1 one_pos⟩⟩
  obtain ⟨C, l⟩ := le m.2
  obtain ⟨b, u⟩ := (lipschitzCompactSupport.continuous m).bounded_above_of_compact_support m.2
  let A : ℝ →+ ℝ := .mk' (fun c => ν (c • ψ)⁺ - ν (c • ψ)⁻) fun a b => by rw [add_smul]; exact add _ ((lipschitzCompactSupport Z).smul_mem a m) _ ((lipschitzCompactSupport Z).smul_mem b m)
  simpa [A] using map_real_smul A (AddMonoidHomClass.continuous_of_bound A (C * max b 1) fun a => if z : a = 0 then by simp [z] else
    (l _ ((lipschitzCompactSupport Z).smul_mem a m) (fun σ z => subset_closure (right_ne_zero_of_mul z)) (|a| * max b 1) (by positivity)
      fun σ => by simpa using mul_le_mul_of_nonneg_left ((u σ).trans (le_max_left b 1)) (abs_nonneg a)).trans_eq (by simp; ring)) c 1

theorem exists_density {F : Type} [Field F] [NumberField F] (R : Recurrence F) {Fr : DegOne F → Z} (c : IsChebotarev Fr) (lie : Z.Lie)
    (e : ∀ᶠ v in cofinite, ∀ θ, IsConj (Fr v) θ → ∀ ψ, Profile ψ → ((R.h v).sum fun j c => c * ν (move (θ ^ j) ψ)) = 0) :
    ∃ f, R.Holds Fr f ∧ ∀ ψ, Profile ψ → ν ψ = ∫ σ, ψ σ * f σ := by
  obtain ⟨f, k, i⟩ := R.exists_density c lie h.isMeasure <| e.mono fun v e θ j => subset_closure fun ψ m => by
    simp only [Polynomial.sum, Complex.ofReal_sub, mul_sub, Finset.sum_sub_distrib]
    exact sub_eq_zero.2 ((e θ j _ (.posPart (lipschitzCompactSupport.continuous m) m.2)).trans (e θ j _ (.posPart (lipschitzCompactSupport.continuous m).neg m.2.neg)).symm)
  refine ⟨f, k, fun _ a => sub_eq_zero.1 ((h.sub (isRadon_integral k.1)).eq_zero one_pos (fun _ ψ w δ p => ?_) a)⟩
  obtain ⟨φ, m, u⟩ := w.1.exists_lipschitzCompactSupport p
  have n : 0 ≤ φ := fun σ => (u σ).1
  exact ⟨φ, ⟨n, lipschitzCompactSupport.continuous m, m.2⟩, fun σ => (u σ).2.imp id sub_le_iff_le_add.1, by
    rw [← i φ m, posPart_eq_self.2 n, negPart_eq_zero.2 n, h.zero, sub_zero, sub_self]⟩

end IsRadon

namespace IsDenseProfileMonoid

variable {𝒯 : AddSubmonoid (Z → ℝ)} (h : IsDenseProfileMonoid 𝒯)
include h

theorem exists_below (a : Profile ψ) (p : 0 < δ) : ∃ φ ∈ 𝒯, Under (2 * δ) φ ψ ∧ ∀ σ, φ σ ≤ max (ψ σ - δ) 0 := by
  have c := a.2
  have b {δ} (p : 0 < δ) : Profile fun σ => max (ψ σ - δ) 0 :=
    ⟨fun _ => le_max_right .., by fun_prop, a.3.comp_left (g := fun x => max (x - δ) 0) (by simp [p.le])⟩
  obtain ⟨φ, m, l, u⟩ := h.between (b (mul_pos two_pos p)) (b p) fun σ m => by
    have : 2 * δ ≤ ψ σ := closure_minimal (t := {σ | 2 * δ ≤ ψ σ}) (fun σ n => le_of_lt (by simpa using n)) (isClosed_le continuous_const c) m
    exact lt_max_of_lt_left (max_lt (by linarith) (by linarith))
  exact ⟨φ, m, fun σ => ⟨(u σ).trans (max_le (by linarith) (a.1 σ)), sub_le_iff_le_add.1 (le_of_max_le_left (l σ))⟩, u⟩

theorem exists_under (a : Profile ψ) (p : 0 < δ) : ∃ φ ∈ 𝒯, Under δ φ ψ :=
  let ⟨φ, m, u, _⟩ := h.exists_below a (half_pos p); ⟨φ, m, by rwa [mul_div_cancel₀ _ two_ne_zero] at u⟩

theorem exists_radon {t : (Z → ℝ) → ℝ} (add : ∀ φ ∈ 𝒯, ∀ ψ ∈ 𝒯, t (φ + ψ) = t φ + t ψ)
    (le : ∀ K, IsCompact K → ∃ C, ∀ φ ∈ 𝒯, ∀ ψ ∈ 𝒯, ψ.support ⊆ K → ∀ δ > 0, Under δ φ ψ → |t ψ - t φ| ≤ C * δ) : ∃ ν, IsRadon ν ∧ ∀ ψ ∈ 𝒯, ν ψ = t ψ := by
  choose! C le using le
  have two {K ψ φ φ' δ δ'} (k : IsCompact K) (a : Profile ψ) (s : ψ.support ⊆ K) (m : φ ∈ 𝒯) (m' : φ' ∈ 𝒯) (p : 0 < δ) (p' : 0 < δ') (u : Under δ φ ψ)
      (u' : Under δ' φ' ψ) : t φ - 4 * C K * δ ≤ t φ' + 4 * C K * δ' := by
    obtain ⟨χ, n, v, l⟩ := h.exists_below a (add_pos p p')
    have one {φ ε} (m : φ ∈ 𝒯) (u : Under ε φ ψ) (e : ε ≤ δ + δ') := abs_le.1 <| le K k χ n φ m (((h.profile m).support_le fun σ => (u σ).1).trans s)
      (2 * (δ + δ')) (by positivity) fun σ => ⟨(l σ).trans (max_le (by linarith [(u σ).2]) ((h.profile m).1 σ)), (u σ).1.trans (v σ).2⟩
    linarith [(one m u (by linarith)).2, (one m' u' (by linarith)).1]
  have ex (ψ : Z → ℝ) (a : Profile ψ) : ∃ x, ∀ δ > 0, ∀ φ ∈ 𝒯, Under δ φ ψ → |x - t φ| ≤ 4 * C (tsupport ψ) * δ := by
    let I := {x : ℝ × (Z → ℝ) | 0 < x.1 ∧ x.2 ∈ 𝒯 ∧ Under x.1 x.2 ψ}
    have n : I.Nonempty := let ⟨φ, m⟩ := h.exists_under a one_pos; ⟨(1, φ), one_pos, m⟩
    obtain ⟨x, l, u⟩ := exists_between_of_forall_le (n.image fun x => t x.2 - 4 * C (tsupport ψ) * x.1) (n.image fun x => t x.2 + 4 * C (tsupport ψ) * x.1) <| by
      rintro _ ⟨_, x, rfl⟩ _ ⟨_, y, rfl⟩; exact two a.3 a subset_closure x.2.1 y.2.1 x.1 y.1 x.2.2 y.2.2
    exact ⟨x, fun δ p φ m v => abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (u ⟨(δ, φ), ⟨p, m, v⟩, rfl⟩), sub_le_comm.1 (l ⟨(δ, φ), ⟨p, m, v⟩, rfl⟩)⟩⟩
  choose! ν near using ex
  refine ⟨ν, ⟨fun {φ ψ} a b => ?_, fun {K} k => ⟨C K, fun ψ a s b p u => ?_⟩⟩, fun ψ m => sub_eq_zero.1 <| eq_zero_of_le_mul <|
    eventually_nhdsWithin_of_forall fun δ p => near ψ (h.profile m) δ p ψ m fun _ => ⟨le_rfl, le_add_of_nonneg_right (le_of_lt p)⟩⟩
  · refine sub_eq_zero.1 (eq_zero_of_le_mul (C := 8 * C (tsupport (φ + ψ)) + 4 * C (tsupport φ) + 4 * C (tsupport ψ)) (eventually_nhdsWithin_of_forall fun δ p => ?_))
    obtain ⟨⟨φ', m, u⟩, ψ', n, v⟩ := And.intro (h.exists_under a p) (h.exists_under b p)
    have z := abs_le.1 (near _ (a.add b) (δ + δ) (add_pos p p) _ (add_mem m n) fun σ => by constructor <;> dsimp <;> linarith [u σ, v σ])
    rw [add _ m _ n] at z
    rw [abs_le]; constructor <;> linarith [abs_le.1 (near _ a δ p _ m u), abs_le.1 (near _ b δ p _ n v)]
  refine ge_of_tendsto (f := fun δ => C K * b + 4 * C (tsupport ψ) * δ) (x := 𝓝[>] 0)
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (eventually_nhdsWithin_of_forall fun δ q => ?_)
  obtain ⟨φ, m, v⟩ := h.exists_under a q
  have l := le K k 0 (zero_mem _) φ m (((h.profile m).support_le fun σ => (v σ).1).trans s) b p fun σ => ⟨(h.profile m).1 σ, by simpa using (v σ).1.trans (u σ)⟩
  rw [show t 0 = 0 by simpa using add 0 (zero_mem _) 0 (zero_mem _), sub_zero] at l
  linarith [abs_sub_abs_le_abs_sub (ν ψ) (t φ), near ψ a δ q φ m v]

end IsDenseProfileMonoid

end FormsAsCovers.Period
