import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Colourings
import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Lemmas

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter MeasureTheory
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H : Type} [Leaf P] [TopologicalSpace H]
  [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H] {j : Cocycle σ P Γ} {ρ : σ → H → P → ℝ≥0} {v w : ℝ}

theorem exists_pos_pow_exponent_le_size (h : 0 < w) (t) : ∃ η > (0 : ℝ≥0), ∀ᶠ i : σ in σ.𝒰, η ^ expo w i ≤ size t i := by
  obtain ⟨n, l⟩ := exists_nat_gt (-t / w)
  refine ⟨_, pow_pos (inv_pos.2 ell_pos) n, ?_⟩
  filter_upwards [eventually_exponent_nat_mul n w, inv_pow_exponent_le_size (neg_lt.1 ((div_lt_iff₀ h).1 l))] with i u v
  rwa [← pow_mul, ← u]

theorem Cuts.Models.intSmul [OpensMeasurableSpace H] {L : Cuts K P H} {κ} {Φ : (κ → L.Fun) → _} {A} (h : L.Models Φ A) (n : ℤ) :
    L.Models (fun s => n • Φ s) fun i g f => n • A i g f := by
  induction n with
  | zero => simpa using Models.zero
  | succ n k => simpa only [add_smul, one_smul] using k.add h
  | pred n k => simpa only [sub_smul, one_smul] using k.sub h

namespace Net

variable (N : Net P Γ H)

@[simp] theorem cocycle_zero : N.cocycle (σ := σ) 0 = 1 := by ext; simp

@[simp] theorem weight_zero : N.weight (σ := σ) 0 = 1 := by ext; simp [weight]

theorem cocycle_add (a : 0 ≤ v) (b : 0 ≤ w) : (N.cocycle (σ := σ) (v + w)).Same (N.cocycle v * N.cocycle w) :=
  fun _ => (scaledExponent_add a b).mono fun i e => by ext; simp [e, pow_add]

theorem weight_add (a : 0 ≤ v) (b : 0 ≤ w) : ∀ᶠ i : σ in σ.𝒰, ∀ g z, N.weight (v + w) i g z = N.weight v i g z * N.weight w i g z :=
  (scaledExponent_add a b).mono fun i e => by simp [weight, e, pow_add]

theorem keeps_weight (w) : (N.cocycle (σ := σ) w).Keeps (N.weight w) := fun _ => .of_forall (by simp [weight, ← mul_pow, N.keeps])

theorem isNef (w) : IsNef (N.weight (σ := σ) w) := N.nef.isNef.power (.expo w)

theorem isScalar (h : 0 < w) (c) : IsScalar (N.Z c) fun a (i : σ) z => N.θ c a z ^ expo w i where
  measurable := N.measurable c
  isMult a := (N.isFn c a).isMult_pow (.expo w)
  coef := ⟨⊥, fun a => .of_forall fun _ => (N.isFn c a).pow _⟩
  small R t k := by
    obtain ⟨η, p, e⟩ := exists_pos_pow_exponent_le_size (σ := σ) h t
    obtain ⟨b, l⟩ := (domain_region ⊥ R).exists_le (N.nef R)
    refine (N.small c R k (ε := η / (b + 1)) (by positivity)).mono fun a s n => e.mono fun i e z m => ?_
    grw [nnnorm_pow, s n z m, (l z m).trans (le_self_add (b := 1)), div_mul_cancel₀ _ (by positivity), e]

variable [IsLamination P Γ H]

@[reducible] def scalars (L : Cuts K P H) : Scalars (Bop K)ᵐᵒᵖ L.Fun :=
  ⟨N.m, N.scalar L, fun h c c' => by lamination_instances P Γ H; exact (N.isScalar h c).commute (N.isScalar h c')⟩

theorem le_scalar {L : Cuts K P H} {s} (l : L.Le s ρ) (k : IsWeight ρ) (h : 0 < w) (c) : L.Le (N.scalar L w c s) (ρ * N.weight w) := by
  lamination_instances P Γ H
  refine (N.isScalar h c).le k (k.mul (N.isNef w).1) (fun a _ => .of_forall fun i g _ z _ => ?_) l
  grw [nnnorm_pow, N.le, mul_comm]; rfl

theorem le_scalar_add {L : Cuts K P H} {s} (l : L.Le s (ρ * N.weight v)) (k : IsWeight ρ) (p : 0 ≤ v) (h : 0 < w) (c) :
    L.Le (N.scalar L w c s) (ρ * N.weight (v + w)) := by
  lamination_instances P Γ H
  exact (N.le_scalar l (k.mul (N.isNef v).1) h c).mono fun _ => (N.weight_add p h.le).mono fun i e => by simp [e, mul_assoc]

variable (L : Label K P Γ H)

theorem scalar_mem {s} (m : s ∈ L.sections j) (h : 0 < w) (c) : N.scalar L.toCuts w c s ∈ L.sections (j * N.cocycle w) :=
  L.scalar_mem (j' := N.cocycle w) (N.isScalar h c) (fun γ => (N.permutes γ).imp fun _ e a => by simp [e, mul_pow])
    (fun _ => .of_forall fun _ _ => mul_comm ..) m

theorem scalar_mem_add {s} (m : s ∈ L.sections (j * N.cocycle v)) (p : 0 ≤ v) (h : 0 < w) (c) :
    N.scalar L.toCuts w c s ∈ L.sections (j * N.cocycle (v + w)) := by
  lamination_instances P Γ H
  rw [L.sections_congr ((Cocycle.Same.refl j).mul (N.cocycle_add p h.le)), ← mul_assoc]; exact N.scalar_mem L m h c

theorem graded (h : IsWeight ρ) : (N.scalars L.toCuts).Graded fun v => L.T (j * N.cocycle v) (ρ * N.weight v) := by
  intro v a w b c s m
  obtain ⟨m, t, l⟩ := (L.mem_T (h.mul (N.isNef v).1)).1 m
  refine (L.mem_T (h.mul (N.isNef _).1)).2 ⟨N.scalar_mem_add L m a b c, t, ?_⟩
  simp only [← mul_assoc] at l ⊢
  exact N.le_scalar_add l ((IsMetric.size t).1.mul h) a b c

end Net

end SteinbergRankThree.Lam
