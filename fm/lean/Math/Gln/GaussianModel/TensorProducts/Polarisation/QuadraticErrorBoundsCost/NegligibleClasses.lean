import Gln.GaussianModel.TensorProducts.Polarisation.QuadraticErrorBoundsCost.Basic

noncomputable section
namespace GaussianTensorProducts.Polar.IsPolarisationBoundedCost
open Grand.Limit Real Finset

variable {I P ι : Type} {n : I → ℕ} [Fintype I] [Setting I n P] {R : ι → ℝ} {H K L : P → ℝ} {y : ι → Cls P}

theorem summand_left (h : IsConvex fun p => H p - (K p + L p)) (l : IsConvex L) : IsConvex fun p => H p - K p := (h.add l).congr fun _ => by ring
theorem summand_right (h : IsConvex fun p => H p - (K p + L p)) (k : IsConvex K) : IsConvex fun p => H p - L p := (h.add k).congr fun _ => by ring
theorem summand_self : IsConvex fun p => H p - H p := by simpa using IsConvex.zero

variable (R) in
def Beyond (p : ι → (P → ℝ) → Prop) : Prop :=
  ∃ K : ι → P → ℝ, (∀ i, IsConvex (K i)) ∧ BoundedSize R K ∧ ∀ i H, IsConvex (fun p => H p - K i p) → p i H

namespace Beyond
variable {p q : ι → (P → ℝ) → Prop}

theorem mono (h : Beyond R p) (l : ∀ i H, IsConvex H → p i H → q i H) : Beyond R q :=
  let ⟨K, c, s, h⟩ := h; ⟨K, c, s, fun i H k => l i H ((k.add (c i)).congr (by simp)) (h i H k)⟩

theorem of_forall (l : ∀ i H, IsConvex H → q i H) : Beyond R q :=
  ⟨fun _ _ => 0, fun _ => .zero, NegligibleSize.zero.boundedSize, by simpa⟩

theorem and : Beyond R p → Beyond R q → Beyond R fun i H => p i H ∧ q i H
  | ⟨_, c, s, h⟩, ⟨_, c', s', h'⟩ => ⟨_, fun i => (c i).add (c' i), s.add s', fun i H k => ⟨h i H (summand_left k (c' i)), h' i H (summand_right k (c i))⟩⟩

theorem all {A : ι → Type} {s : ∀ i, Finset (A i)} {p : (Σ i, s i) → (P → ℝ) → Prop} (b : Bounded R fun i => (#(s i) : ℝ)) (h : Beyond (R ·.1) p) :
    Beyond R fun i H => ∀ a, p ⟨i, a⟩ H := by
  classical
  obtain ⟨K, c, ⟨M, m, size⟩, h⟩ := h
  obtain ⟨Q, q, -, l⟩ := m.exists_uniform Sigma.fst
  refine ⟨fun i p => ∑ a, K ⟨i, a⟩ p, fun _ => .sum fun _ _ => c _, ⟨_, b.mul q, fun i => ?_⟩, fun i H k a => h _ H ?_⟩
  · exact (SizeLE.sum fun a _ => (size ⟨i, a⟩).mono ((le_abs_self _).trans (l _))).mono (by simp)
  · exact (k.add (.sum (s := univ.erase a) fun a _ => c ⟨i, a⟩)).congr (by simp)

theorem dominates {u : ι → P → ℝ} (h : Normed R u) : Beyond R fun i H => Dominates H (u i) := by
  choose Q b _ K s d using h
  exact ⟨K, (d · |>.convex), ⟨Q, b, s⟩, fun i _ => (d i).mono⟩

end Beyond

def effective (H : P → ℝ) : Submonoid (Cls P) := .closure (cl '' {u | Dominates H u ∧ ∀ p, 0 ≤ u p})

theorem mem_effective (d : Dominates H K) (z : ∀ p, 0 ≤ K p) : cl K ∈ effective H := Submonoid.subset_closure ⟨K, ⟨d, z⟩, rfl⟩
theorem effective_le {S} : effective H ≤ monomials H S := Submonoid.closure_mono (Set.image_mono fun _ h => .of_dominates h.1)

theorem Beyond.parts {u : ι → P → ℝ} (h : Normed R u) : Beyond R fun i H => (Dominates H fun p => max (u i p) 0) ∧ Dominates H fun p => max (-u i p) 0 :=
  (dominates (h.max (.const .zero))).and (dominates (h.neg.max (.const .zero)))

theorem exists_sums (h : Bdd R y) : ∃ Q : ι → ℝ, Bounded R Q ∧ Beyond R fun i (H : P → ℝ) => Sums (effective H : Set (Cls P)) (Q i) (y i) := by
  induction h with
  | const b => exact ⟨_, (Bounded.const 1).max b.norm, .of_forall fun i H _ => (Sums.of _ (one_mem (effective H))).congr (Algebra.algebraMap_eq_smul_one _).symm⟩
  | @cl ι R u h => exact ⟨_, .const (1 + 1), (Beyond.parts h).mono fun i H _ d => (Sums.sub (S := (effective H : Set (Cls P))) (.single (mem_effective d.1 fun _ => le_max_right ..))
    (.single (mem_effective d.2 fun _ => le_max_right ..))).congr (cl_parts (u i)).symm⟩
  | add _ _ h k => obtain ⟨⟨_, a, h⟩, _, b, k⟩ := And.intro h k; exact ⟨_, a.add b, (h.and k).mono fun _ _ _ h => h.1.add h.2⟩
  | mul _ _ h k =>
    obtain ⟨⟨_, a, h⟩, _, b, k⟩ := And.intro h k
    exact ⟨_, b.mul a, (h.and k).mono fun _ H _ h => h.2.map (.mulLeft ℂ _) h.1.nonneg fun _ m => h.1.mul_right fun _ l => (effective H).mul_mem l m⟩
  | @sum_finset ι R A s y b _ h =>
    obtain ⟨M, m, h⟩ := h
    obtain ⟨Q, q, -, l⟩ := m.exists_uniform Sigma.fst
    exact ⟨_, b.mul q, (h.all b).mono fun i _ _ h => ((Sums.sum (k := Q i) (s := univ) fun a _ => (h a).le ((le_abs_self _).trans (l _))).le (by simp)).congr
      (sum_coe_sort (s i) (y i))⟩

variable (P) in
def unit : ℝ := const P * vol (majorant (P := P))

variable (P) in
theorem unit_nonneg : 0 ≤ unit P := mul_nonneg (const_pos P).le (vol_nonneg isConvex_majorant)

theorem price_const_mul_deg_re_le {V} {ε M : ℝ} (d : IsDivisor V) (c : IsConvex H) (s : SizeLE V ε) (m : SizeLE H M) (one : 1 ≤ M) :
    const P * (deg (cl V * cl H * cl H ^ (half n - 1) * cl H ^ (half n - 1))).re ≤ unit P * ε * M ^ (2 * half n - 1) := by
  have := const_pos P
  grw [deg_le isConvex_majorant d c c c s.nonneg m.nonneg m.nonneg m.nonneg s.le m.le m.le m.le,
    show 2 * half n - 1 = 1 + (half n - 1) + (half n - 1) by have := half_succ n; omega]
  exact le_of_eq (by unfold unit; ring)

theorem of_effective {x} {M : ℝ} (k : x ∈ effective H) (m : SizeLE H M) (one : 1 ≤ M) : IsPolarisationBoundedCost H (unit P * M ^ (2 * half n)) x := by
  induction k using Submonoid.closure_induction_left with
  | one => exact of_part (by simpa using Cls.part_of_mem (one_mem_grade (P := P)) (1 + half n)) (mul_nonneg (unit_nonneg P) (by positivity))
  | mul_left _ a _ k =>
    obtain ⟨V, ⟨d, z⟩, rfl⟩ := a
    have c := d.convex
    refine (plain ⟨z, d, effective_le k⟩).le (le_trans (mul_le_mul_of_nonneg_left ?_ (const_pos P).le) ((price_const_mul_deg_re_le c.isDivisor c m m one).trans_eq ?_))
    · obtain ⟨_, _, u, e⟩ := exists_prod (mul_mem (mul_mem (mul_mem (nef d.2) (nef c)) (pow_mem (nef c) (half n - 1))) (pow_mem (nef c) (half n - 1)))
      simpa [← e, cl_sub, sub_mul] using Setting.nonneg_convex u
    rw [mul_assoc, mul_pow_sub_one (by simp [half])]

theorem exists_negligible_bound_mul_effective (h : IsNegligibleClass R y) : ∃ δ : ι → ℝ, Negligible R δ ∧ (∀ i, 0 ≤ δ i) ∧
    Beyond R fun i H => ∀ M, SizeLE H M → 1 ≤ M → ∀ x ∈ effective H, IsPolarisationBoundedCost H (δ i * M ^ (2 * half n)) (y i * x) := by
  have := unit_nonneg P
  have := const_pos P
  induction h with
  | const b => exact ⟨_, ((b.norm.mul_bounded b.norm.bounded).mul_bounded (.const (unit P))), fun _ => by positivity, .of_forall fun i H _ M m o x k =>
    (((of_effective k m o).smul _).congr (Algebra.smul_def ..)).le (le_of_eq (by ring))⟩
  | @small ι R u b s =>
    obtain ⟨ε, e, s⟩ := s
    refine ⟨_, (Bounded.const _).mul_negligible e, fun i => mul_nonneg (a := 2 ^ (power P + 1) * unit P) (by positivity) (s i).nonneg,
      (Beyond.parts b).mono fun i H c d M m o x k => ?_⟩
    have key {u : P → ℝ} (s : SizeLE u (ε i)) (d : Dominates H fun p => max (u p) 0) :=
      (plain ⟨fun _ => le_max_right .., d, effective_le k⟩).le (price_const_mul_deg_re_le ⟨_, d⟩ c (s.max (.zero s.nonneg)) m o)
    have := (s i).nonneg
    exact (((key (s i) d.1).sub (key (s i).neg d.2)).congr (by rw [← sub_mul, ← cl_parts])).le (by simp only [← mul_assoc]; gcongr; omega)
  | @flat ι R δ D Y d z c s e small =>
    refine ⟨_, (Bounded.const (const P)).mul_negligible e.abs, fun _ => by positivity,
      ((Beyond.dominates d).and (.dominates (.of_convex c s))).mono fun i H cH d M m o x k =>
        (term ⟨z i, d.1, effective_le k⟩ summand_self (c i) (.of_dominates d.2)).le ?_⟩
    have pos : 0 < M⁻¹ := by positivity
    have l := small i (half n - 1 + (half n - 1)) _ (fun _ => cH.const_mul pos.le) fun _ => (m.const_mul pos.le).mono inv_mul_le_one
    rw [prod_const, card_fin, cl_mul, smul_pow, ← Complex.ofReal_pow, mul_smul_comm, deg_smul, inv_pow, inv_mul_le_iff₀' (by positivity)] at l
    grw [mul_assoc (_ * cl _), ← pow_add, l, mul_assoc, le_abs_self (δ i)]
    gcongr; omega
  | add _ _ h k =>
    obtain ⟨⟨_, a, z, h⟩, _, b, z', k⟩ := And.intro h k
    exact ⟨_, (Bounded.const (2 ^ power P)).mul_negligible (a.add b), fun i => mul_nonneg (by positivity) (add_nonneg (z i) (z' i)),
      (h.and k).mono fun _ _ _ h M m o x k => (((h.1 M m o x k).add (h.2 M m o x k)).le (by linarith)).congr (add_mul ..).symm⟩
  | @mul ι R y _ _ b h =>
    obtain ⟨⟨δ, a, z, h⟩, Q, b, k⟩ := And.intro h (exists_sums b)
    refine ⟨_, (b.big.pow (power P + 3)).mul_negligible a, fun i => mul_nonneg (pow_pos (big_pos _) _).le (z i), (h.and k).mono fun i H _ h M m o x k => ?_⟩
    exact ((sums (h.2.mul_right (y := y i * x) (T := {x | IsPolarisationBoundedCost H (δ i * M ^ (2 * half n)) x}) fun _ l => (h.1 M m o _ (mul_mem l k)).congr (by ring))
      (mul_nonneg (z i) (by positivity)) fun _ _ h => h).le (mul_assoc ..).ge).congr (by ring)
  | @sum_finset ι R A s y b _ h =>
    obtain ⟨δ, d, -, h⟩ := h
    obtain ⟨ε, e, z, l⟩ := d.exists_uniform Sigma.fst
    refine ⟨_, ((b.big.pow (power P)).mul b).mul_negligible e, fun i => by have := z i; have := big_pos #(s i); positivity, (h.all b).mono fun i H _ h M m o x k => ?_⟩
    exact ((sum (fun a => (h a M m o x k).le (γ' := ε i * M ^ (2 * half n)) (by gcongr; exact (le_abs_self _).trans (l _))) (one_le_big #(s i))
      (by simpa using le_big _)).le (by simp [mul_assoc])).congr (by rw [← sum_mul]; exact congrArg (· * x) (sum_coe_sort (s i) (y i)))

theorem exists_dominated {k} {x : Cls P} (h : x ∈ grade P k) : ∃ K, IsConvex K ∧ SizeLE K 1 ∧ ∀ H, ∀ q > 0, IsConvex (fun p => q * H p - K p) → x ∈ dominated H k := by
  suffices ∃ K, IsConvex K ∧ ∀ H, ∀ q > 0, IsConvex (fun p => q * H p - K p) → x ∈ dominated H k by
    obtain ⟨K, c, h⟩ := this
    obtain ⟨M, s⟩ := c.exists_size
    have o := big_pos M
    exact ⟨_, c.const_mul (inv_pos.2 o).le, (s.const_mul (inv_pos.2 o).le).mono (inv_mul_le_one_of_le₀ (le_big M) o.le),
      fun H q z k => h H _ (mul_pos o z) ((k.const_mul o.le).congr fun _ => by field_simp)⟩
  induction h using Submodule.pow_induction_on_left' with
  | algebraMap c => exact ⟨_, .zero, fun _ _ _ _ => by simp [dominated]⟩
  | add _ _ _ _ _ h k =>
    obtain ⟨⟨_, a, h⟩, _, b, k⟩ := And.intro h k
    exact ⟨_, a.add b, fun H q z c => add_mem (h H q z (summand_left c b)) (k H q z (summand_right c a))⟩
  | mem_mul v m j _ _ k =>
    obtain ⟨_, a, h⟩ : ∃ K, IsConvex K ∧ ∀ H, ∀ q > 0, IsConvex (fun p => q * H p - K p) → v ∈ Submodule.span ℂ (cl '' {u | Dominates H u}) := by
      induction m using Submodule.span_induction with
      | mem _ m =>
        obtain ⟨u, ⟨K, d⟩, rfl⟩ := m
        refine ⟨K, d.convex, fun H q z c => ?_⟩
        rw [← cl_congr fun p => mul_inv_cancel_left₀ z.ne' (u p), cl_mul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ((d.mono c).const_mul (inv_pos.2 z).le).congr (fun _ => inv_mul_cancel_left₀ z.ne' _) fun _ => rfl, rfl⟩)
      | zero => exact ⟨_, .zero, by simp⟩
      | add _ _ _ _ h k =>
        obtain ⟨⟨_, a, h⟩, _, b, k⟩ := And.intro h k
        exact ⟨_, a.add b, fun H q z c => add_mem (h H q z (summand_left c b)) (k H q z (summand_right c a))⟩
      | smul _ _ _ h => exact h.imp fun _ h => ⟨h.1, fun H q z c => Submodule.smul_mem _ _ (h.2 H q z c)⟩
    obtain ⟨_, b, k⟩ := k
    exact ⟨_, a.add b, fun H q z c => by rw [dominated, pow_succ']; exact Submodule.mul_mem_mul (h H q z (summand_left c b)) (k H q z (summand_right c a))⟩

end GaussianTensorProducts.Polar.IsPolarisationBoundedCost
