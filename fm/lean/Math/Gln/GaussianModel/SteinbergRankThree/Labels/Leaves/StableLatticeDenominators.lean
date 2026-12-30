import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.Linearisation
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.UpperBound
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.Naturality

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms ValuedField Half Filter Matrix Topology
open Fintype (card)
open scoped Kronecker

variable [Datum] {σ : Scale} {P : Type} [Leaf P] {K : Lin} [Tensor K] [ValuedField K] {δ ε θ r : ℝ}

theorem Bop.exists_related {Y : K.Sub (Unit ⊕ Unit)} (p : 0 < θ) (h : θ * (1 - r) ≤ len ((lat Y).map .fst) (ball θ)) :
    ∃ e d : Bop K, (1 - e).rank ≤ r ∧ ‖d‖ ≤ (ℓ : ℝ) ^ θ ∧ e.Related Y d := by
  obtain ⟨A, l, a⟩ := exists_lat_le_lead θ ((lat Y).map .fst)
  have h := le_of_mul_le_mul_left (h.trans (len_ball_le_lead (map_le_ball _ inf_le_right) p.le)) p
  obtain ⟨e, n, i, rfl⟩ := exists_proj A
  obtain ⟨π, m, -, b⟩ := exists_proj_act (ball 0) Y
  obtain ⟨c, k, x⟩ := exists_comp_of_act_le (a := val (e * (power K θ).1)) (b := (Lin.Map.ofMat .fst).comp π) <| by
    rw [act_comp, b, act_ofMat, inf_comm, map_mul, act_mul, val_power, act_scalarMap, act_twist]
    exact ((twist θ).mono (le_lat_iff.2 ⟨by simp, norm_le_one_iff.1 n⟩)).trans l
  have d : Divisible 0 ((Lin.Map.ofMat .snd).comp (π.comp c)) := by
    rw [Divisible, act_comp, act_comp, act_ofMat]; exact map_le_ball _ ((act_mono π k).trans (b.trans_le inf_le_left))
  refine ⟨e, mk _ ⟨0, d⟩ * (power K θ)⁻¹.1, ?_, ?_, ?_⟩
  · rw [rank_one_sub i, rank, sub_le_comm]; simpa only [← a, red.rk_eq] using h
  · have o := (on_power (K := K) ∅ θ).of_mul_eq_one (power K θ).mul_inv
    have e := o.norm_mul (on_power ∅ θ) (by simp)
    rw [Units.inv_mul, norm_one, norm_power, Real.rpow_neg ℓ.cast_nonneg] at e
    grw [norm_mul_le, (norm_le_iff (a := mk _ ⟨0, d⟩)).2 d, eq_of_mul_inv_eq_one e.symm]; simp
  · have : Related Y (e * (power K θ).1) (mk _ ⟨0, d⟩) := fun v => by rw [← x, Lin.Sub.Rel]; convert m (c v); ext (_ | _) <;> simp
    simpa using this.mul_right (power K θ)⁻¹.1

variable [AdicField σ K]

theorem Pencil.rank_blocks_le (a : Pencil P K) {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {V : σ → Type} [∀ i, Fintype (V i)]
    [∀ i, DecidableEq (V i)] [HasChart V] {μ : α → ∀ i, (P → Cl) → Matrix (V i) (V i) Cl} {u v : ∀ i, Matrix (V i × α) (V i × α) Cl} (ou : Ordinary u)
    (ov : Ordinary v) (h : ∀ x, Acts (μ x)) (l : ∀ x, a.rank (μ x) ≤ r) : (a.rank fun i f => u i * (blockDiagonal fun x => μ x i f) * v i) ≤ r := by
  have e (i f) : u i * (blockDiagonal fun x => μ x i f) * v i = ∑ x, (u i).submatrix id (·, x) * μ x i f * (v i).submatrix (·, x) id := by
    ext; simp [mul_apply, Matrix.sum_apply, blockDiagonal_apply, Fintype.sum_prod_type_right]
  simp only [e]
  refine (a.rank_sum_le _ (by acts)).trans ((Finset.sum_le_sum (g := fun _ => (card α : ℝ)⁻¹ * r) fun x _ => ?_).trans (by simp))
  grw [← l x]
  exact a.rank_mul_le (.of_forall fun i => by simp [mul_comm _ (card α : ℝ)]) (by fun_prop) (by fun_prop) (h x)

theorem Formula.eventually_related (F : Formula (Unit ⊕ Unit) P K) (h : ∀ᶠ z in generic P, 1 - δ ≤ rk ((F.value z).map .fst)) (ρ C : ℕ) (p : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ {α : Type} [Fintype α] [DecidableEq α] [Nonempty α] {U : σ → Type} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)] [HasChart U]
      (z : α → P) (g g' : ∀ i, Matrix ((Jet P (t * σ.N i) × U i) × α) ((Jet P (t * σ.N i) × U i) × α) Cl), (∀ x, z x ∈ region P ρ) → Ordinary g →
      Ordinary g' → (∀ᶠ i in σ.𝒰, g' i * g i = 1 ∧ ∀ u v, ‖g i u v‖ ≤ ℓ ^ (C * t * σ.N i) ∧ ‖g' i u v‖ ≤ ℓ ^ (C * t * σ.N i)) →
      letI ν i f := g' i * (blockDiagonal fun x => jetMul (t * σ.N i) (z x) f ⊗ₖ 1) * g i
      SmallOn ρ 0 ν → ∀ R, ordMap K R (fun _ => 1) = 1 → F.Within (↑R.sites)ᶜ →
        ∃ e d : Bop K, (1 - e).rank ≤ δ + ε ∧ ‖d‖ ≤ (ℓ : ℝ) ^ (ε * t) ∧ e.Related (F.onSpace R ν) d := by
  obtain ⟨w, a, b, L⟩ := F.exists_isPencilDifference .inl
  have pw := L.pos
  have m := ge_of_tendsto ((L.left.tendsto_generic.sub L.right.tendsto_generic).const_mul w) (h.mono fun z h => h.trans (L.value z).le)
  obtain ⟨η, q, l⟩ := exists_pos_mul_lt p (3 * w + 1)
  obtain ⟨c, pc, n⟩ := a.exists_norm_op_le ρ
  filter_upwards [L.left.eventually_le_len ρ C q, L.right.eventually_jets ρ q, eventually_gt_atTop 0,
    ((tendsto_natCast_atTop_atTop.const_mul_atTop q).const_mul_atTop q).eventually_ge_atTop c] with t lo hi pt big α _ _ _ U _ _ _ z g g' r o o' i s R e f
  have := NeZero.of_pos pt
  have lo := lo z g g' r o o' i s
  have hi := b.rank_blocks_le (r := b.maxRank + η) (μ := fun x i f => jetMul (t * σ.N i) (z x) f ⊗ₖ 1) o' o (by acts) fun x => by
    rw [b.rank_kronecker (.jetMul _)]; linarith [le_of_abs_le (hi _ (r x))]
  set ν := fun i f => g' i * (blockDiagonal fun x => jetMul (t * σ.N i) (z x) f ⊗ₖ 1) * g i
  have A : Acts ν := by unfold ν; acts
  obtain ⟨R', x, y, e, k⟩ := L.space ν e f <| i.mono fun i h c => by
    simp only [ν, jetMul_const, smul_kronecker, one_kronecker_one]; rw [← Matrix.kronecker_one]; simp [smul_kronecker, h.1]
  have pθ : 0 < η * t := by positivity
  have k := k.len_le (c := -c) (θ := η * t) (by simpa using n R' ν 0 s) (by linarith)
  rw [Pencil.len_op x e _ A, Pencil.rank_op y e A] at k
  obtain ⟨e, d, x, y, z⟩ := Bop.exists_related (Y := F.onSpace R ν) (r := δ + ε) pθ <| by
    linear_combination k + w * lo + η * t * w * hi + c * w * b.rank_le_one ν + w * big + η * t * m + η * t * l.le + η * t * q.le
  exact ⟨e, d, x, y.trans (Real.rpow_le_rpow_of_exponent_le one_lt_ell.le (by gcongr; nlinarith)), z⟩

end SteinbergRankThree
