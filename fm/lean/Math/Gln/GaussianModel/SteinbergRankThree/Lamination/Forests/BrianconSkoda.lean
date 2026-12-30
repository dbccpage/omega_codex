import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Main
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Main
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Rees

noncomputable section

namespace SteinbergRankThree.Lam.Forests

open GaussianFoundations Maass RankTwoForms Half Finset Filter Topology MeasureTheory
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {P H κ : Type} [Leaf P] [Fintype κ] {t w : ℝ}

theorem generate_sup {𝕜 Y} (d : Domain 𝕜 Y) {𝓡 : Finset (P → ℝ≥0)} (h : ∀ ρ ∈ 𝓡, NefOn 𝕜 Y ρ) {τ : κ → P → ℝ≥0} (k : ∀ k, NefOn 𝕜 Y (τ k)) :
    ∀ᶠ n : ℕ in atTop, ∀ θ ∈ Submonoid.closure (𝓡 : Set (P → ℝ≥0)), ∀ m, ∀ ε > (0 : ℝ≥0), Sec 𝕜 Y (θ * univ.sup τ ^ (n + m)) ≤
      (⨆ (a : κ → ℕ) (_ : ∑ k, a k = m), Sec 𝕜 Y ((∏ k, τ k ^ a k) * (θ * univ.sup τ ^ n))) ⊔ Sec 𝕜 Y (ε • (θ * univ.sup τ ^ (n + m))) := by
  classical
  choose s a b using k
  filter_upwards [d.generate h (s := univ.biUnion s) (ω := univ.sup τ) (τ := 1) (by simpa using fun g k => a k g)
    (fun z m => by simp [maxNorm, sup_biUnion, ← b _ m]) ⟨1, by rintro _ ⟨_, _, rfl⟩; rfl⟩] with n h θ c m ε p
  specialize h θ c m ε p; rw [one_mul] at h
  refine h.trans (sup_le_sup_right ?_ _); clear h
  induction m with
  | zero => exact le_iSup₂_of_le 0 (by simp) (by simp)
  | succ m i =>
    grw [Submodule.pow_succ, Submodule.mul_comm (_ ^ m), mul_assoc, i]
    simp only [Submodule.mul_iSup]
    refine iSup₂_le fun e n => ?_
    rw [← (Sec 𝕜 Y _).span_eq, Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨g, o, f, l, rfl⟩
    obtain ⟨k, -, o⟩ := mem_biUnion.1 o
    refine Submodule.mem_iSup_of_mem (e + Pi.single k 1) (Submodule.mem_iSup_of_mem (by simp [sum_add_distrib, n]) ?_)
    convert mul_mem_Sec (ρ := τ k) ⟨a k g o, fun z m => (le_sup (f := fun g : P → Cl => ‖g z‖₊) o).trans (b k m).le⟩ l using 2
    simp [pow_add, prod_mul_distrib, Pi.single_apply, -mul_ite]; ring

section

variable [TopologicalSpace H] [MeasurableSpace H] {ρ A : σ → H → P → ℝ≥0} {B : κ → σ → H → P → ℝ≥0} {τ : κ → H → P → ℝ≥0}

theorem eventually_nef {τ : H → P → ℝ≥0} (h : IsNef fun _ : σ => τ) : ∀ᶠ 𝕜 in atTop, ∀ g, Nef 𝕜 (τ g) := by
  filter_upwards [h.eventually] with 𝕜 h g R
  obtain ⟨𝓡, a, b⟩ := h R {g} isCompact_singleton
  obtain ⟨τ, m, e⟩ := eventually_const.1 b g rfl
  exact (NefOn.of_closure a m).congr e.symm

theorem isNef_sup (h : ∀ k, IsNef fun _ : σ => τ k) : IsNef fun (_ : σ) g z => univ.sup (τ · g z) :=
  let ⟨𝕜, k⟩ := (eventually_all.2 fun k => eventually_nef (h k)).exists
  (IsWeight.finsetSup fun k _ => (h k).toIsWeight).isNef (𝕜 := 𝕜) fun g => by
    convert Nef.finsetSup (s := univ) fun n _ => k n g; simp

def Splits (A : σ → H → P → ℝ≥0) (B : κ → σ → H → P → ℝ≥0) : Prop :=
  ∀ᶠ 𝕜 in atTop, ∀ R g (𝓡 : Finset (P → ℝ≥0)), (∀ θ ∈ 𝓡, NefOn 𝕜 (region P R) θ) → ∀ᶠ i in σ.𝒰,
    ∀ θ ∈ Submonoid.closure (𝓡 : Set (P → ℝ≥0)), ∀ η > (0 : ℝ≥0),
      Sec 𝕜 (region P R) (θ * A i g) ≤ (⨆ k, Sec 𝕜 (region P R) (θ * B k i g)) ⊔ Sec 𝕜 (region P R) (η • (θ * A i g))

omit [Fintype κ] in
theorem Splits.mul (h : Splits A B) (n : IsNef ρ) : Splits (ρ * A) (ρ * B ·) := by
  classical
  filter_upwards [h, n.eventually] with 𝕜 h n R g 𝓡 a
  obtain ⟨𝓢, b, n⟩ := n R {g} isCompact_singleton
  filter_upwards [h R g (𝓡 ∪ 𝓢) (forall_mem_union.2 ⟨a, b⟩), n] with i h n θ m η p
  obtain ⟨τ, n, e⟩ := n g rfl
  convert h (θ * τ) (mul_mem (Submonoid.closure_mono (by simp) m) (Submonoid.closure_mono (by simp) n)) η p using 1
  on_goal 2 => refine congrArg₂ _ (iSup_congr fun _ => ?_) ?_
  all_goals exact Sec_congr fun z m => by simp [e m, mul_assoc]

theorem splits_sup [Nonempty κ] (h : ∀ k, IsNef fun _ : σ => τ k) {t : κ → ℝ} (p : ∀ k, 0 ≤ t k) (l : ∑ k, t k < w) :
    Splits (fun (i : σ) g z => univ.sup (τ · g z) ^ expo w i) fun k i g z => τ k g z ^ expo (t k) i * univ.sup (τ · g z) ^ expo (w - t k) i := by
  classical
  filter_upwards [eventually_all.2 fun k => eventually_nef (h k)] with 𝕜 h R g 𝓡 n
  filter_upwards [(tendsto_exponent_atTop (sub_pos.2 l)).eventually (generate_sup (domain_region 𝕜 R) n (h · g R)),
    eventually_exponent_eq_add_sub (sum_nonneg fun k _ => p k) l.le, scaledExponent_sum (S := univ) fun k _ => p k,
    eventually_all.2 fun k => eventually_exponent_eq_add_sub (p k) ((single_le_sum (fun k _ => p k) (mem_univ k)).trans l.le)] with i h a b c θ m η o
  have e : (fun z => univ.sup (τ · g z) ^ expo w i) = univ.sup (τ · g) ^ (expo (w - ∑ k, t k) i + ∑ k, expo (t k) i) := by
    ext1; simp [a, b, add_comm]
  rw [e]
  refine (h θ m _ η o).trans (sup_le_sup_right (iSup₂_le fun d s => ?_) _)
  obtain ⟨k, -, u⟩ := exists_le_of_sum_le univ_nonempty s.ge
  refine le_iSup_of_le k (Sec_mono le_rfl fun z _ => ?_)
  have v (k) : τ k g z ≤ univ.sup (τ · g z) := le_sup (f := (τ · g z)) (mem_univ k)
  obtain ⟨x, u⟩ := Nat.exists_eq_add_of_le u
  rw [← add_sum_erase _ _ (mem_univ k)] at s
  simp only [Pi.mul_apply, Pi.pow_apply, prod_apply, Finset.sup_apply]
  rw [← mul_prod_erase _ _ (mem_univ k), u, show expo (w - t k) i = x + ∑ j ∈ univ.erase k, d j + expo (w - ∑ k, t k) i by have := c k; omega,
    mul_left_comm]
  simp only [pow_add, ← prod_pow_eq_pow_sum, mul_assoc]
  gcongr <;> apply v

end

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {Γ : Type} [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
  [IsLamination P Γ H] {p : Polarisation P Γ} {j : Cocycle σ P Γ} {L : Label K P Γ H} {μ ρ A : σ → H → P → ℝ≥0} {B : κ → σ → H → P → ℝ≥0} {s : L.Fun}

theorem T_mono (l : ∀ᶠ i in σ.𝒰, ∀ g z, ρ i g z ≤ A i g z) : L.T j ρ ≤ L.T j A := by
  lamination_instances P Γ H
  exact inf_le_inf_left _ (Submodule.span_mono fun s (h : L.Le s ρ) => h.mono fun _ => l.mono fun _ l g _ z _ => l g z)

theorem Splits.exists_sum (h : Splits A B) (a : IsWeight A) (b : ∀ k, IsWeight (B k)) (l : L.Le s A) :
    ∃ u : κ → L.Fun, (∀ k, L.Le (u k) (B k)) ∧ ∑ k, u k = s := by
  lamination_instances P Γ H
  refine (l.split (B := fun _ _ f => f) a b (by ordinary) ?_).imp fun _ h => by simpa using h
  filter_upwards [h] with 𝕜 h R t ε o
  refine ⟨R, fun g _ => ?_⟩
  obtain ⟨c, a⟩ := a.le R g
  filter_upwards [h R g ∅ (by simp), a] with i h a f m
  specialize h 1 (one_mem _) (size (t - c) i) (by simp)
  simp only [one_mul] at h
  obtain ⟨x, u, y, v, rfl⟩ := Submodule.mem_sup.1 (h m)
  obtain ⟨x, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := univ) (fun k => Sec 𝕜 (region P R) (B k i g)) x).1 (by simpa using u)
  refine ⟨(x ·), fun k => Sec_mono le_rfl (fun _ _ => le_mul_of_one_le_left' (by simp [o.le])) (x k).2, fun z m => ?_⟩
  simpa [← size_add] using (v.2 z m).trans (mul_le_mul_right (a z m) _)

theorem Splits.T_le (h : Splits A B) (w : IsWide p.ω ρ) (a : IsNef A) (b : ∀ k, IsNef (B k)) (c : j.Keeps (ρ * A)) (d : ∀ k, j.Keeps (ρ * B k))
    (l : ∀ k, ∀ᶠ i in σ.𝒰, B k i ≤ A i) : L.T j (ρ * A) ≤ ⨆ k, L.T j (ρ * B k) := by
  lamination_instances P Γ H
  obtain ⟨ε, o, n⟩ := w.out
  have e (A) : (fun i g z => ρ i g z / p.ω z ^ expo ε i) * A * p.weight ε = ρ * A := by
    ext i g z : 3; have := p.ne_zero z; simp only [Pi.mul_apply, Polarisation.weight]; field_simp
  have k {A} (c : j.Keeps (ρ * A)) : (j / p.cocycle ε).Keeps ((fun i g z => ρ i g z / p.ω z ^ expo ε i) * A) :=
    (Cocycle.Keeps.div (by rwa [div_mul_cancel]) (p.keeps_weight ε)).congr (.of_forall fun i => by ext g z : 2; exact mul_div_right_comm ..)
  simpa only [e, div_mul_cancel] using L.T_le_iSup p (ρ := _ * A) (τ := (_ * B ·)) (n.mul a) (k c) (fun k => n.mul (b k)) (fun n => k (d n))
    (fun k R => (l k).mono fun i l g _ z _ => mul_le_mul_right (l g z) _) ((h.mul n).mono fun _ h R g _ => h R g) o

variable {r : κ → H → P → ℝ≥0} {θ : P → ℝ≥0}

theorem skoda [Nonempty κ] (n : ∀ k, IsNef fun (_ : σ) g z => θ z * r k g z) (v : ∀ k (γ : Γ) g z, r k (γ • g) (γ • z) = r k g z) (h : IsWide p.ω ρ)
    (one : ∀ k g z, r k g z ≤ 1) (c : j.Keeps μ) (e : ∀ᶠ i in σ.𝒰, ∀ g z, μ i g z = ρ i g z * θ z ^ expo w i) (o : 0 ≤ t) (l : t < w) :
    (L.T j fun i g z => μ i g z * univ.sup (r · g z) ^ expo w i) ≤
      ⨆ (a : κ → ℝ) (_ : 0 ≤ a ∧ ∑ k, a k = t), L.T j fun i g z => μ i g z * ∏ k, r k g z ^ expo (a k) i := by
  classical
  obtain ⟨m, u, d, q, x⟩ : ∃ (m : ℕ) (u : ℝ), m * u = t ∧ 0 ≤ u ∧ Fintype.card κ * u < w - t := by
    obtain ⟨m, a⟩ := exists_nat_gt (Fintype.card κ * t / (w - t))
    have l := sub_pos.2 l; have b : (0 : ℝ) < m := a.trans_le' (by positivity)
    exact ⟨m, t / m, by field, by positivity, by rwa [← mul_div_assoc, div_lt_comm₀ b l]⟩
  have y : u ≤ Fintype.card κ * u := le_mul_of_one_le_left q (mod_cast Fintype.card_pos)
  let Y (a : κ → ℝ) (i : σ) g z := ρ i g z * (∏ k, (θ z * r k g z) ^ expo (a k) i) * univ.sup (θ z * r · g z) ^ expo (w - ∑ k, a k) i
  have eq {a} (o : 0 ≤ a) (s : ∑ k, a k ≤ t) :
      ∀ᶠ i in σ.𝒰, Y a i = fun g z => μ i g z * ((∏ k, r k g z ^ expo (a k) i) * univ.sup (r · g z) ^ expo (w - ∑ k, a k) i) := by
    filter_upwards [e, eventually_exponent_eq_add_sub (sum_nonneg fun k _ => o k) (s.trans l.le), scaledExponent_sum (S := univ) fun k _ => o k] with i e b c
    ext g z : 2; simp only [Y, e, b, c, ← NNReal.mul_finset_sup, mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]; ring
  have keeps {a} (o : 0 ≤ a) (s : ∑ k, a k ≤ t) : j.Keeps (Y a) :=
    (c.mul_right (.of_invariant (by simp [v]))).congr ((eq o s).mono fun _ => Eq.symm)
  have all (m : ℕ) (s : m * u ≤ t) : L.T j (Y 0) ≤ ⨆ (a : κ → ℝ) (_ : 0 ≤ a ∧ ∑ k, a k = m * u), L.T j (Y a) := by
    induction m with
    | zero => exact le_iSup₂_of_le 0 (by simp) le_rfl
    | succ m ih =>
      push_cast at s ⊢
      refine (ih (by linarith)).trans (iSup₂_le fun a ⟨o, b⟩ => ?_)
      have o' (k) : 0 ≤ a + Pi.single k u := add_nonneg o (by simpa)
      have b' (k) : ∑ x, (a + Pi.single k u : κ → ℝ) x = (m + 1) * u := by simp [sum_add_distrib, b, add_one_mul]
      have f (k) : ∀ᶠ i in σ.𝒰, (fun g z => ρ i g z * (∏ k, (θ z * r k g z) ^ expo (a k) i) *
          ((θ z * r k g z) ^ expo u i * univ.sup (θ z * r · g z) ^ expo (w - ∑ k, a k - u) i)) = Y (a + Pi.single k u) i := by
        filter_upwards [scaledExponent_add (o k) q] with i h
        have this (x : κ) : expo (a x + Pi.single (M := fun _ => ℝ) k u x) i = expo (a x) i + if x = k then expo u i else 0 := by by_cases e : x = k <;> simp [e, h]
        simp [Y, this, pow_add, prod_mul_distrib, sum_add_distrib, sub_sub, mul_assoc, -mul_ite]
      have N := isNef_sup n
      refine ((splits_sup n (t := fun _ => u) (w := w - ∑ k, a k) (fun _ => q) (by simp; linarith)).T_le (p := p) (L := L) (j := j)
        (h.mul_right (.prod (s := univ) fun k _ => (n k).power (.expo (a k)))) (N.power (.expo _)) (fun k => ((n k).power (.expo _)).mul (N.power (.expo _)))
        (keeps o (by linarith)) (fun k => (keeps (o' k) ((b' k).trans_le s)).congr ((f k).mono fun _ => Eq.symm)) fun k => ?_).trans
        (iSup_le fun k => le_iSup₂_of_le _ ⟨o' k, b' k⟩ (T_mono ((f k).mono fun _ => Eq.le)))
      filter_upwards [eventually_exponent_eq_add_sub q (show u ≤ w - ∑ k, a k by linarith)] with i e g z
      simp only [e, pow_add]; gcongr ?_ ^ _ * _; exact le_sup (f := (θ z * r · g z)) (mem_univ k)
  refine (T_mono ((eq le_rfl (by simpa)).mono fun i e => by simp [e])).trans ((d ▸ all m d.le).trans (iSup₂_mono fun a h => T_mono ?_))
  filter_upwards [eq h.1 h.2.le] with i e g z
  rw [e]; exact mul_le_mul_right (mul_le_of_le_one_right' (pow_le_one' (Finset.sup_le fun k _ => one k g z) _)) _

theorem le_of_approx {r : H → P → ℝ≥0} (n : IsNef fun (_ : σ) g z => θ z * r g z) (m : IsNef fun (_ : σ) (_ : H) => θ) (one : ∀ g z, r g z ≤ 1)
    (h : IsNef ρ) (e : ∀ᶠ i in σ.𝒰, ∀ g z, μ i g z = ρ i g z * θ z ^ expo w i) (o : 0 ≤ t) (l : t < w)
    (b : ∀ η > 0, L.Le s fun i g z => μ i g z * (r g z ⊔ η) ^ expo w i) : L.Le s fun i g z => μ i g z * r g z ^ expo t i := by
  lamination_instances P Γ H
  have N : IsNef fun i g z => ρ i g z * ((θ z * r g z) ^ expo t i * θ z ^ expo (w - t) i) := by ordinary
  suffices L.Le s fun i g z => ρ i g z * ((θ z * r g z) ^ expo t i * θ z ^ expo (w - t) i) from this.mono fun _ => by
    filter_upwards [e, eventually_exponent_eq_add_sub o l.le] with i e a g _ z _ using le_of_eq (by rw [e, a]; ring)
  obtain ⟨𝕜, k⟩ := L.exists_field N
  obtain ⟨ε, q, x⟩ := exists_pos_add_of_lt' (left_lt_add_div_two.2 l)
  have (u : ℕ) : ∃ s' : L.Fun, (L.Le s' fun i g z => ρ i g z * ((θ z * r g z) ^ expo t i * θ z ^ expo (w - t) i)) ∧
      L.Le (s - s') fun i g z => size (u * -(ε / 2)) i * (ρ i g z * θ z ^ expo w i) := by
    let η := (ℓ : ℝ≥0)⁻¹ ^ u
    let τ (k : Bool) g z := θ z * bif k then r g z else η
    have a : ∀ k, IsNef fun _ : σ => τ k := Bool.rec (m.mul (.pow .inv_ell u)) n
    have c (g z) : univ.sup (τ · g z) = θ z * (r g z ⊔ η) := by simp [τ, mul_max]
    have d (g z) : univ.sup (τ · g z) ≤ θ z := c g z ▸ mul_le_of_le_one_right' (max_le (one g z) (pow_le_one' (inv_le_one_of_one_le₀ one_lt_ell.le) _))
    have f := isNef_sup a
    obtain ⟨v, f, rfl⟩ := ((splits_sup a (t := fun k => bif k then t else ε) (w := w) (by simp [o, q.le]) (by simp; linarith)).mul h).exists_sum
      (h.mul (f.power (.expo w))).1 (fun k => (h.mul (((a k).power (.expo _)).mul (f.power (.expo _)))).1)
      ((b η (pow_pos (inv_pos.2 ell_pos) _)).mono fun _ => e.mono fun i e g _ z _ => by simp only [Pi.mul_apply, c, e, mul_pow, mul_assoc, le_rfl])
    refine ⟨v true, (f true).trans fun i g z => ?_, ?_⟩
    · simp only [Pi.mul_apply]; grw [d]; rfl
    rw [Fintype.sum_bool, add_sub_cancel_left]
    refine (f false).mono fun _ => ?_
    filter_upwards [eventually_exponent_eq_add_sub q.le (show ε ≤ w by linarith), inv_pow_exponent_le_size (neg_lt_neg (half_lt_self q))] with i a b g _ z _
    simp only [Pi.mul_apply]; grw [d, ← size_pow, ← b, a]; exact le_of_eq (by simp only [τ, η, Bool.cond_false]; ring)
  choose v a c using this
  refine ⟨(b 1 one_pos).1, 𝕜, Cuts.LeOver.isClosed.mem_of_tendsto (f := fun u => ⇑(v u)) (b := atTop) (tendsto_pi_nhds.2 fun z => ?_)
    (.of_forall fun u => by simpa using k (v u) 0 (by simpa using a u))⟩
  obtain ⟨R, y⟩ := exists_region z
  obtain ⟨C, d⟩ := ((h.mul (m.power (.expo w))).eventually_le R L.bounded).exists
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun u => (norm_sub_rev ..).trans_le
    (((c u).bdd (t := u * -(ε / 2) + C) (d.mono fun i d g m z y => by grw [size_add, d g (subset_closure m) z y])).norm_le y)) ?_)
  exact (tendsto_rpow_atBot_of_base_gt_one _ (mod_cast one_lt_ell)).comp (tendsto_atBot_add_const_right _ _ (tendsto_atBot_add_const_right _ _
    (tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (by linarith))))

end SteinbergRankThree.Lam.Forests
