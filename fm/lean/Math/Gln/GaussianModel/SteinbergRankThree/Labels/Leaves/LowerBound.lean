import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.PencilCorank
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.JetComparison

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms Half Filter Matrix Topology Thick
open scoped Kronecker

variable [Datum] {σ : Scale} {P : Type} [Leaf P] {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {a : Pencil P K} {ε : ℝ}

namespace Thick.Short
variable {V : σ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [HasChart V] {μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl} {ρ t : ℕ} {δ : ℝ}

protected theorem jetMul {z} (h : Short a ρ t δ fun i => scaled ρ (Jet.exp (n := t * σ.N i)) z) :
    Short a ρ t δ fun i f => scale ρ Jet.exp * jetMul (t * σ.N i) z f * invScalingMatrix ρ Jet.exp := by
  refine ⟨((Acts.jetMul z).mul_left (denom_scale ..).1).mul_right (denom_invScalingMatrix (d := fun i => Jet.exp (n := t * σ.N i)) _ fun _ u => u.2.le).1,
    fun 𝕜 => (h.small 𝕜).imp fun _ k => k.mono fun _ k f a => by simpa only [jetMul_eq_exp a, scaled] using k f a, fun θ p => ?_⟩
  have e (j) : actOn (fun i f => scale ρ Jet.exp * jetMul (t * σ.N i) z f * invScalingMatrix ρ Jet.exp) (a.mat j) = actOn (fun _ => scaled ρ Jet.exp z) (a.mat j) := by
    obtain ⟨_, f⟩ := (a.analytic j).isFn
    ext; simp only [actOn, jetMul_eq_exp (f _ _ _), scaled]
  simpa only [Pencil.len, Pencil.op, e] using h.le θ p

protected theorem kronecker (U : σ → Type) [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] [HasChart U] (h : Short a ρ t δ μ) :
    Short a ρ t δ fun i f => μ i f ⊗ₖ (1 : Matrix (U i) (U i) Cl) :=
  ⟨h.acts.kronecker .one, fun 𝕜 => (h.small 𝕜).imp fun _ k => k.mono fun _ k f a B p l u v => le_trans (by simp only [kroneckerMap_apply, one_apply]; split <;> simp)
    (k f a B p l u.1 v.1), by simpa only [a.len_kronecker _ h.acts] using h.le⟩

protected theorem blockDiagonal {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {μ : α → ∀ i, (P → Cl) → Matrix (V i) (V i) Cl}
    (h : ∀ x, Short a ρ t δ (μ x)) : Short a ρ t δ fun i f => blockDiagonal fun x => μ x i f := by
  have k := Acts.blockDiagonal fun x => (h x).acts
  refine ⟨k, fun 𝕜 => ?_, fun θ p => ?_⟩
  · choose c k using fun x => (h x).small 𝕜
    obtain ⟨C, b⟩ := Finite.exists_le c
    refine ⟨C, (eventually_all.2 k).mono fun i k f a B p l u v => ?_⟩
    grw [← b u.2, ← k u.2 f a B p l u.1 v.1]; simp only [blockDiagonal_apply]; split <;> simp
  · have l := a.sum_len_le (C := Fintype.card α) 0 (fun x _ u => (u, x)) (by simp [mul_comm]) (fun x y n _ i f => by ext; simp [blockDiagonal_apply, n]) θ k
    have e (x i f) : (blockDiagonal fun x => μ x i f).submatrix (·, x) (·, x) = μ x i f := by ext; simp
    simp only [e] at l
    have l := (Finset.card_nsmul_le_sum _ _ _ fun x _ => sub_le_comm.1 ((h x).le θ p)).trans l
    rwa [nsmul_eq_mul, Finset.card_univ, mul_le_mul_iff_right₀ (by positivity), sub_le_comm] at l

end Thick.Short

private theorem exists_short [Nonempty P] (h : a.IsSlow) (ρ) (p : 0 < ε) : ∃ ρ' ≥ ρ, ∀ δ > 0, ∃ b : Pencil P K, b.IsIntegral ρ' ∧
    (∀ᶠ t in atTop, ∀ z ∈ region P ρ, Short b ρ' t δ fun i => scaled ρ' (Jet.exp (n := t * σ.N i)) z) ∧
    ∀ {V : σ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [HasChart V] {μ : ∀ i, (P → Cl) → Matrix (V i) (V i) Cl} {t δ},
      Short b ρ' t δ μ → Multiplies μ → ∀ θ ≥ 0, (a.maxRank - ε) * θ - δ * (t + θ) ≤ a.len μ θ := by
  obtain ⟨y, ry⟩ := exists_lt_of_lt_ciSup (sub_lt_self a.maxRank (half_pos p))
  obtain ⟨ρ', my⟩ := exists_region y
  have my := region_mono (le_max_right ρ ρ') my
  obtain ⟨s, ps, C, pC, k⟩ := exists_short_jets (K := K) my
  refine ⟨max ρ ρ' + 1, by omega, fun δ pδ => ?_⟩
  obtain ⟨b, n, ⟨q, pq, r⟩, l⟩ := exists_invertible h y (max ρ ρ' + 1) (lt_min (half_pos p) (div_pos pδ pC))
  have := NeZero.of_pos pq
  refine ⟨b, n, ?_, fun s m θ pθ => ?_⟩
  · filter_upwards [eventually_short_box (region_mono (Nat.le_succ _) my) (div_pos pδ pC) (r.trans_le' (by grw [min_le_right])), eventually_gt_atTop 0]
      with t h pt z m
    simpa only [mul_div_cancel₀ _ pC.ne'] using k b n t pt _ (by positivity) (h _ (mul_pos ps pt)) z (region_mono (le_max_left ..) m)
  · have l := l s.acts s.small m θ pθ
    grw [min_le_left, ← ry.le] at l
    linarith [s.le θ pθ]

theorem Pencil.IsSlow.eventually_le_rank (h : a.IsSlow) (ρ) (p : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ z ∈ region P ρ, a.maxRank - ε ≤ a.rank fun i => jetMul (t * σ.N i) z := by
  cases isEmpty_or_nonempty P; · simp
  obtain ⟨ρ', -, k⟩ := exists_short h ρ (half_pos p)
  obtain ⟨b, -, s, l⟩ := k (ε / 4) (by positivity)
  filter_upwards [s, eventually_gt_atTop 0] with t s pt z m
  have := NeZero.of_pos pt
  have s := (s z m).jetMul
  refine le_trans (ge_of_tendsto (a.tendsto_len s.acts) ?_) ((a.rank_mul_le (C := 1) (by simp) (denom_scale ..).1
    (denom_invScalingMatrix (d := fun i => Jet.exp (n := t * σ.N i)) _ fun _ u => u.2.le).1 (.jetMul z)).trans (one_mul _).le)
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (t : ℝ)] with θ pθ lθ
  rw [le_div_iff₀ pθ]; grw [← l s (.conj (.of_forall fun _ _ _ _ => jetMul_mul) (by simp)) θ pθ.le, lθ]; linarith

theorem Pencil.IsSlow.eventually_le_len (h : a.IsSlow) (ρ C : ℕ) (p : 0 < ε) : ∀ᶠ t : ℕ in atTop,
    ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {U : σ → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] [HasChart U] (z : α → P)
      (g g' : ∀ i, Matrix ((Jet P (t * σ.N i) × U i) × α) ((Jet P (t * σ.N i) × U i) × α) Cl), (∀ x, z x ∈ region P ρ) → Ordinary g → Ordinary g' →
      (∀ᶠ i in σ.𝒰, g' i * g i = 1 ∧ ∀ u v, ‖g i u v‖ ≤ ℓ ^ (C * t * σ.N i) ∧ ‖g' i u v‖ ≤ ℓ ^ (C * t * σ.N i)) →
      letI ν i f := g' i * (blockDiagonal fun x => jetMul (t * σ.N i) (z x) f ⊗ₖ 1) * g i
      SmallOn ρ 0 ν → (a.maxRank - ε) * (ε * t) ≤ a.len ν (ε * t) := by
  cases isEmpty_or_nonempty P; · exact .of_forall fun _ _ _ _ n _ _ _ _ z => isEmptyElim (z n.some)
  obtain ⟨ρ', lρ, k⟩ := exists_short h ρ (half_pos p)
  obtain ⟨δ, pδ, lδ⟩ := exists_pos_mul_lt (show 0 < ε * ε / 2 by positivity) ((4 * (C + (ρ' + 1)) + 1) * (1 + ε))
  obtain ⟨b, n, s, l⟩ := k δ pδ
  filter_upwards [s, eventually_gt_atTop 0] with t s pt α _ _ _ U _ _ _ z g g' m og og' e small
  have := NeZero.of_pos pt
  have s := Short.blockDiagonal fun x => ((s _ (m x)).jetMul).kronecker U
  have d (i f) : (blockDiagonal fun x => (scale ρ' Jet.exp * jetMul (t * σ.N i) (z x) f * invScalingMatrix ρ' Jet.exp) ⊗ₖ (1 : Matrix (U i) (U i) Cl)) =
      (blockDiagonal fun _ => scale ρ' Jet.exp ⊗ₖ 1) * (blockDiagonal fun x => jetMul (t * σ.N i) (z x) f ⊗ₖ (1 : Matrix (U i) (U i) Cl)) *
        blockDiagonal fun _ => invScalingMatrix ρ' Jet.exp ⊗ₖ 1 := by simp only [← blockDiagonal_mul, ← mul_kronecker_mul, mul_one]
  simp only [d] at s
  have one : Denom 0 fun i => (1 : Matrix ((Jet P (t * σ.N i) × U i) × α) _ Cl) := .of_int fun _ _ _ => by rw [one_apply]; split <;> simp
  have s := s.conj (C := 1) (c := C + (ρ' + 1)) n pδ.le zero_le_one (by simp) one one
    ((((denom_invScalingMatrix (d := fun i => Jet.exp (n := t * σ.N i)) _ fun _ u => u.2.le).kronecker U).blockDiagonal α).mono (by simp [add_mul]))
    ((((denom_scale ..).kronecker U).blockDiagonal α).mono zero_le) (.mono ⟨og, e.mono fun _ e u v => (e.2 u v).1⟩ (by gcongr; simp))
    (.mono ⟨og', e.mono fun _ e u v => (e.2 u v).2⟩ (by gcongr; simp)) (by acts) (small.mono lρ le_rfl)
    (e.mono fun i e => ⟨by simp [← blockDiagonal_mul, ← mul_kronecker_mul, ← Pi.one_def], e.1, by simp⟩)
  grw [← l s (.conj (.of_forall fun _ _ _ _ f g => by simp only [← blockDiagonal_mul, ← mul_kronecker_mul, mul_one, jetMul_mul f g])
    (e.mono fun _ e => e.1)) _ (by positivity)]
  push_cast; linarith [mul_le_mul_of_nonneg_right lδ.le t.cast_nonneg]

end SteinbergRankThree
