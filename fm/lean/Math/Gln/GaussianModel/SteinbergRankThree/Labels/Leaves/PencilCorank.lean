import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.ThinBoxes

noncomputable section

namespace SteinbergRankThree.Thick
open GaussianFoundations Maass RankTwoForms Half Filter Matrix Topology

variable [Datum] {σ : Scale} {P : Type} [Leaf P] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {a : Pencil P K} {ε : ℝ}
  {ι V : σ → Type} [∀ i, Fintype (ι i)] [∀ i, Fintype (V i)] {μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl}

def Multiplies (μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl) : Prop :=
  ∀ᶠ i in σ.𝒰, ∀ 𝕜 f g, IsFn 𝕜 f → IsFn 𝕜 g → (μ i fun y => f y * g y) = μ i f * μ i g

theorem Multiplies.conj [∀ i, DecidableEq (V i)] {g g' : ∀ i, Matrix (V i) (V i) Cl} (h : Multiplies μ) (e : ∀ᶠ i in σ.𝒰, g' i * g i = 1) :
    Multiplies fun i f => g' i * μ i f * g i := by
  filter_upwards [h, e] with i h e 𝕜 f f' a b
  simp only [h 𝕜 f f' a b, ← mul_assoc, mul_assoc _ (g i) (g' i), mul_eq_one_comm.1 e, mul_one]

theorem Multiplies.actOn {m n : P → ∀ i, Matrix (ι i) (ι i) Cl} (h : Multiplies μ) (k : Acts μ) : IsFnMat m → IsFnMat n →
    ∀ᶠ i in σ.𝒰, actOn μ (fun z i => m z i * n z i) i = actOn μ m i * actOn μ n i := fun ⟨𝕜, f⟩ ⟨𝕜', g⟩ => h.mono fun i h => by
  classical
  have f (u v) := (f i u v).mono (le_sup_left (b := 𝕜'))
  have g (u v) := (g i u v).mono (le_sup_right (a := 𝕜))
  have e (u v) (s : Finset (ι i)) : (μ i fun z => ∑ x ∈ s, m z i u x * n z i x v) = ∑ x ∈ s, μ i (m · i u x) * μ i (n · i x v) := by
    induction s using Finset.induction with
    | empty => simpa using k.map_smul i 0 (f u v)
    | insert x s o e =>
      simp only [Finset.sum_insert o]
      rw [k.map_add i ((f u x).mul (g x v)) (.sum fun x _ => (f u x).mul (g x v)), e, h _ _ _ (f u x) (g x v)]
  ext p q
  simp only [SteinbergRankThree.actOn, of_apply, mul_apply, e, Matrix.sum_apply, Fintype.sum_prod_type_right]

theorem exists_invertible (h : a.IsSlow) (y ρ) (pε : 0 < ε) : ∃ b : Pencil P K, b.IsIntegral ρ ∧ (∃ q > 0, 1 - ε < b.rank fun i => boxMul (σ.N i / q) y) ∧
    ∀ {V : σ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [HasChart V] {μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl},
      Acts μ → SmallOn ρ 0 μ → Multiplies μ → ∀ θ ≥ 0, b.len μ θ ≤ a.len μ θ + θ * (1 - (a.value y).rank + ε) := by
  obtain ⟨ρ', my⟩ := exists_region y
  obtain ⟨q, k, pq⟩ := ((h.eventually_intertwine ρ' (ε := ε / 3) (by positivity)).and (eventually_gt_atTop 0)).exists
  obtain ⟨T, aT, k⟩ := k y my
  obtain ⟨p, -, r⟩ := Bop.exists_inverse (a := a.value y) Set.countable_empty (by obtain ⟨_, -, o⟩ := (a.value y).exists_on; exact o.mono (by simp)) pε
  have ev (c : Bop K) {m : P → ∀ i, Matrix (a.Basis i) (a.Basis i) Cl} (h : IsAnalytic m) : ∀ᶠ t in atTop,
      ∃ r > (0 : ℝ), ‖(Bop.power K t).1 * c‖ * r ≤ 1 ∧ ∀ᶠ i in σ.𝒰, ∀ z ∈ region P ρ, ∀ u v, ‖m z i u v‖ ≤ r ^ σ.N i := by
    obtain ⟨C, b⟩ := h.bounded ρ
    have t := (((tendsto_rpow_atBot_of_base_gt_one ℓ (mod_cast one_lt_ell)).comp tendsto_neg_atTop_atBot).mul_const ‖c‖).mul_const (Real.exp C)
    filter_upwards [t.eventually_le_const (u := 1) (by simp)] with t l
    exact ⟨_, Real.exp_pos C, by grw [norm_mul_le, Bop.norm_power]; exact l, by simpa only [← Real.exp_nat_mul, mul_comm C] using b⟩
  obtain ⟨t, n, n₀, n₁⟩ := ((eventually_all.2 fun j => ev (p * a.coef j) (aT.mul (a.analytic j))).and ((ev (1 - p * a.value y) aT).and (ev p aT))).exists
  generalize Bop.power K t = s at n n₀ n₁
  let b : Pencil P K := { a with
    Index := Option a.Index
    finite := inferInstance
    coef j := s * j.elim (1 - p * a.value y) (p * a.coef ·)
    mat j := j.elim T fun j z i => T z i * a.mat j z i
    analytic := by rintro (_ | j); exacts [aT, aT.mul (a.analytic j)] }
  have op {V : σ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [HasChart V] {μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl} (k : Acts μ) (m : Multiplies μ) :
      ∃ (R : Chart V) (o : a.Off R.sites), b.Off R.sites ∧ ordMap K R (fun _ => 1) = 1 ∧ letI τ := ordOp K (R.tens a.chart o.chart) (actOn μ T)
        b.op R μ = s * (1 - p * a.value y) * τ + s * p * τ * a.op R μ := by
    obtain ⟨S, c, off⟩ := b.exists_off
    obtain ⟨R, o, d, e⟩ := a.exists_chart V c
    refine ⟨R, o, off _ d, e, ?_⟩
    rw [Pencil.op_eq o, Pencil.op_eq (off _ d), Finset.mul_sum]
    refine (Fintype.sum_option _).trans (congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => ?_))
    have d : Disjoint ((↑R.sites)ᶜ ∩ (↑a.chart.sites)ᶜ : Set Site) (R.tens a.chart o.chart).sites := by
      rw [← Set.compl_union, Chart.tens_sites, Finset.coe_union]; exact disjoint_compl_left
    change s * (p * a.coef j) * ordOp K (R.tens a.chart o.chart) (actOn μ fun z i => T z i * a.mat j z i) = _
    rw [ordOp_congr _ (m.actOn k aT.isFn (a.analytic j).isFn), ordOp_mul _ (k.ordinary aT) (k.ordinary (a.analytic j))]
    simp only [mul_assoc, (((o.coef j).inter (h.on j)).commute_ordOp _ d _).left_comm]
  refine ⟨b, by rintro (_ | j); exacts [n₀, n j], ⟨q, pq, ?_⟩, fun {V _ _ _ μ} k small m θ pθ => ?_⟩
  · have := NeZero.of_pos pq
    obtain ⟨R, o, o', e, f⟩ := op (Acts.boxMul (o := fun i => σ.N i / q) y) (.of_forall fun _ _ _ _ f g => (mulMat_mul Box.exp_injective Box.lower f g).symm)
    have l {τ x y : Bop K} (k : 1 - ε / 3 ≤ τ.rank ∧ (τ * x - y * τ).rank ≤ ε / 3) : 1 - ε < (s * (1 - p * y) * τ + s * p * τ * x).rank := by
      have := Bop.rank_sub_le (s⁻¹.1 * (s.1 * (1 - p * y) * τ + s.1 * p * τ * x)) (p * (τ * x - y * τ))
      grw [Bop.rank_mul_le_right p, Bop.rank_mul_le_right s⁻¹.1] at this
      rw [show s⁻¹.1 * (s.1 * (1 - p * y) * τ + s.1 * p * τ * x) - p * (τ * x - y * τ) = τ by simp only [mul_add, mul_assoc, s.inv_mul_cancel_left]; noncomm_ring] at this
      linarith
    rw [← Pencil.rank_op o' e, f]; exact l (k R o e)
  · obtain ⟨R, o, o', e, f⟩ := op k m
    have l {c : Bop K} : (∃ r > (0 : ℝ), ‖c‖ * r ≤ 1 ∧ ∀ᶠ i in σ.𝒰, ∀ z ∈ region P ρ, ∀ u v, ‖T z i u v‖ ≤ r ^ σ.N i) →
        ‖c * ordOp K (R.tens a.chart o.chart) (actOn μ T)‖ ≤ 1 := fun ⟨r, p, l, k⟩ => by grw [norm_mul_le, small.norm_le _ aT p k]; simpa
    rw [← Pencil.len_op o' e, ← Pencil.len_op o e, f]
    grw [Bop.len_add_le, Bop.len_mul_le_right (l n₁), Bop.len_le_rank (t := 0) ((l n₀).trans (by simp)) pθ, sub_zero, Bop.rank_mul_le_left,
      Bop.rank_mul_le_right, r, add_comm]

end SteinbergRankThree.Thick
