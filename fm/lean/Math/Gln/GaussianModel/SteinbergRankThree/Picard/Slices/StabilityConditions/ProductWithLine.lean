import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.ComplexOnLine
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.StabilityConditions.ComplexMean
import Mathlib.Analysis.Complex.Convex

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Lines
open Real Triangles Angles

variable {C ι : Type*} [Triangles C] [DecidableEq ι] [AddAction (ι → ℤ) C] {𝓛 : Lines C ι} {σ : Angles C} {j k : ι} {τ z : ℂ}

variable (𝓛) in
abbrev line (k : ι) (τ : ℂ) (σ : Angles C) : Angles C := blend σ (𝓛.twist (step k) σ) τ

theorem Fresh.line (J : 𝓛.Fresh j σ) (K : 𝓛.Fresh k σ) (n : j ≠ k) (m : τ ∈ weights) : 𝓛.Fresh j (𝓛.line k τ σ) where
  cuts := blend_cuts K.pair m
  null {E} z := by
    obtain ⟨M, -, l⟩ := (moves_blend K.pair m).mass_le
    have : σ.mass (step k +ᵥ E) = 0 := J.null fun a e => by rw [vadd_vadd]; exact z _ (by simp [e, n])
    exact le_antisymm (by simpa [J.null z, this] using l E) (mass_nonneg _ _)

theorem Fresh.twist_step (H : 𝓛.Fresh k σ) (p : 0 < τ.im) : 𝓛.twist (step k) (𝓛.line k τ σ) = 𝓛.line k (τ + 1) σ := by
  have m : τ ∈ weights := .inl p
  have n : τ + 1 ∈ weights := .inl (by simpa using p)
  have l : 𝓛.twist (step k) (𝓛.line k τ σ) ≤ (1 - τ) • 𝓛.twist (step k) σ + τ • 𝓛.twist (step k) (𝓛.twist (step k) σ) :=
    ⟨fun _ => (blend_le H.pair m).1 _, fun θ _ => (blend_le H.pair m).2 θ _⟩
  have e : (1 - (τ + 1)).arg = τ.arg - π := by rw [sub_add_cancel_right, Complex.arg_neg_eq_arg_sub_pi_of_im_pos p]
  have := arg_sub_lt m; have := arg_sub_lt n; have := arg_one_sub_nonpos m; have := Angles.arg_nonneg m
  have M : Moves (𝓛.pair k σ) (𝓛.twist (step k) (𝓛.line k τ σ)) (τ.arg - π) τ.arg :=
    .le (.add ((Moves.of_le le_rfl).right.smul _).mono (moves_second.smul _).mono) l
  refine ((blend_cuts H.pair n).eq (fun E θ ε p => ?_) ((blend_moves H.pair n).trans M).mono fun E => ?_).symm
  · obtain ⟨A, Q, T, c⟩ := blend_cuts H.pair m (step k +ᵥ E) θ ε p
    exact ⟨-step k +ᵥ A, -step k +ᵥ Q, by simpa using 𝓛.tri (-step k) T, by simpa using c⟩
  · obtain ⟨D, S, T⟩ := 𝓛.euler k (step k +ᵥ E)
    rw [neg_vadd_vadd] at T
    simp only [twist_Z, blend_Z H.pair m, blend_Z H.pair n]
    linear_combination τ * (σ.Z_add T - σ.Z_add S)

theorem Fresh.twist_line (H : 𝓛.Fresh k σ) (p : 0 < τ.im) (n : ℤ) : 𝓛.twist (Pi.single k n) (𝓛.line k τ σ) = 𝓛.line k (τ + n) σ := by
  induction n using Int.inductionOn' (b := 0) with
  | zero => simp
  | succ n _ ih => rw [Pi.single_add, ← twist_twist, ih, H.twist_step (by simpa using p)]; simp [add_assoc]
  | pred n _ ih =>
    rw [sub_eq_add_neg, Pi.single_add, ← twist_twist, ih, show τ + n = τ + (n + -1 : ℤ) + 1 by push_cast; ring,
      ← H.twist_step (by simpa using p), twist_twist, Pi.single_neg, add_neg_cancel, twist_zero]

variable (𝓛) in
def Turns (σ : Angles C) (a : ι → ℤ) (β : ℝ) : Prop := Moves σ (𝓛.twist a σ) (-β) β

theorem turns_zero : 𝓛.Turns σ 0 0 := (Moves.of_le twist_zero.le).mono

theorem Turns.add {a b x y} (H : 𝓛.Turns σ a x) (K : 𝓛.Turns σ b y) : 𝓛.Turns σ (a + b) (x + y) := by
  rw [Turns, ← twist_twist]; exact (Moves.trans K (moves_twist H b)).mono

theorem Turns.sum {α : Type*} {a : α → ι → ℤ} {x : α → ℝ} (H : ∀ i, 𝓛.Turns σ (a i) (x i)) (s : Finset α) :
    𝓛.Turns σ (∑ i ∈ s, a i) (∑ i ∈ s, x i) := by
  induction s using Finset.cons_induction with
  | empty => exact turns_zero
  | cons i s _ ih => simpa only [Finset.sum_cons] using (H i).add ih

theorem Fresh.turns (H : 𝓛.Fresh k σ) {v : ℝ} (l : 1 ≤ v) (n : ℤ) : 𝓛.Turns (𝓛.line k (v * Complex.I) σ) (Pi.single k n) (|n| * (10 / v)) := by
  obtain ⟨p, q⟩ := blend_turn H.pair l
  have e := H.twist_step (τ := v * Complex.I) (by simp; linarith)
  unfold Lines.line at e
  rw [← e] at p q
  have q := moves_twist (𝓛 := 𝓛) q (-step k)
  rw [twist_twist, add_neg_cancel, twist_zero] at q
  have e (n : ℕ) : n • step k = Pi.single k (n : ℤ) := by rw [← Pi.single_smul', nsmul_one]
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa [← e] using Turns.sum (fun _ => p) (.range n)
  · simpa [← e, Pi.single_neg] using Turns.sum (fun _ => q) (.range n)

theorem Fresh.line_comm (J : 𝓛.Fresh j σ) (K : 𝓛.Fresh k σ) (n : j ≠ k) (m : τ ∈ weights) (w : z ∈ weights) :
    𝓛.line j τ (𝓛.line k z σ) = 𝓛.line k z (𝓛.line j τ σ) := by
  have X := (K.line J n.symm m).pair
  have Y {z} (w : z ∈ weights) := (J.line K n w).pair
  have l := arg_sub_lt m
  have key {z} (w : z ∈ weights) (M : Moves (𝓛.line j τ (𝓛.line k z σ)) (𝓛.line k z (𝓛.line j τ σ)) (-π) π) :=
    (blend_cuts (Y w) m).eq (blend_cuts X w) M fun E => by
      simp only [blend_Z (Y w) m, blend_Z X w, blend_Z J.pair m, blend_Z K.pair w, twist_Z, vadd_comm (step j) (step k)]; ring
  have c : IsPreconnected weights := (convex_halfSpace_im_gt 0).isPreconnected.subset_closure (fun _ => .inl) <| by
    rw [Complex.closure_setOfPred_lt_im]; rintro z (p | rfl); exacts [p.le, by simp]
  have h : (1 / 2 : ℂ) ∈ weights := .inr rfl
  let P z := 𝓛.line j τ (𝓛.line k z σ) = 𝓛.line k z (𝓛.line j τ σ)
  refine c.induction₂' (fun x y => P x → P y) (fun x p => ?_) (fun _ _ _ _ _ _ f g => g ∘ f) h w (key h ?_)
  · obtain ⟨η, q, e⟩ : ∃ η > 0, τ.arg - (1 - τ).arg + 2 * η = π := ⟨(π - (τ.arg - (1 - τ).arg)) / 2, by linarith, by ring⟩
    have go {x y} (p : x ∈ weights) (q : y ∈ weights) (M : Moves (𝓛.line k y σ) (𝓛.line k x σ) (-η) η)
        (N : Moves (𝓛.line k x (𝓛.line j τ σ)) (𝓛.line k y (𝓛.line j τ σ)) (-η) η) (e : P x) : P y :=
      key q (((((blend_moves (Y q) m).trans (moves_pair M j)).trans (moves_blend (Y p) m)).le (le_of_eq e.symm)).trans N).mono
    filter_upwards [self_mem_nhdsWithin, blend_continuous K.pair p q, blend_continuous X p q] with y q M N
    exact ⟨go p q M.2 N.1, go q p M.1 N.2⟩
  · have : (1 / 2 : ℂ).arg = 0 := by simp [Complex.arg_eq_zero_iff]
    have : (1 - 1 / 2 : ℂ).arg = 0 := by rwa [sub_half]
    exact (((((blend_moves (Y h) m).trans (moves_pair (blend_moves K.pair h) j)).le (pair_comm k j).le).trans
      (moves_pair (moves_blend J.pair m) k)).trans (moves_blend X h)).mono

end SteinbergRankThree.Picard.Slices.Lines
