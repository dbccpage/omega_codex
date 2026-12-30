import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.ExponentialDecay

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology Hodge

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) [v.Pointed]
  {X : Sys Ω} {d : ℝ}

def _root_.Maass.Sys.Twist (Z X Q : Sys Ω) (δ : ℝ) : Prop := ∃ (R : Set Site) (M K N A B : Ω.Sub Unit), On R N ∧ On R A ∧ On Rᶜ M ∧ On Rᶜ K ∧
  sys M K = Z ∧ sys N A = X ∧ sys (M ⊓ N) B = Q ∧ M ⊓ N ⊓ K ≤ B ∧ dist (M ⊓ N ⊓ B) (M ⊓ N ⊓ (K ⊔ A)) ≤ δ * (Z.rank * X.rank)

def Near (X : Sys Ω) (d : ℝ) : Prop := ∃ C, ∀ δ > 0, ∃ b, ∀ η > 0, ∃ Z X' Q : Sys Ω, v.Flat Z b η ∧ X'.Over v.const v.field ∧
  X'.size ≤ C * X'.rank ∧ Sys.Covers v.const δ X' X ∧ Z.Twist X' Q δ ∧ v.variety.Finite Q ∧ v.H ⬝ v.variety.cls Q ≤ b + d + δ

variable {v}

open TwistedKernelSorting Twisted Finset in
theorem Flat.twist_le {Z Q : Sys Ω} {b η δ C r u : ℝ} {m i : ℕ} (z : v.Flat Z b η) (x : X.Over v.const v.field) (h : Z.Twist X Q δ)
    (q : v.variety.Finite Q) (c : X.size ≤ C * X.rank) (p : 0 ≤ r) (m0 : 0 < m) (i0 : 0 < i) (u0 : 0 ≤ u)
    (hu : u ≤ v.H ⬝ v.variety.cls Z + r - v.H ⬝ v.variety.cls Q) :
    (1 - δ) * u ≤ r - v.stableRadius X r + 2 * r * δ * 4 ^ m + C * (r / m + 2 * (↑(m * i) * b + r) * (1 / 2) ^ (m * i) + 2 * ↑(m * i) * η) := by
  obtain ⟨R', M, K, N, A, B, n, a, om, ok, rfl, rfl, rfl, ge, near⟩ := h
  have ⟨cn, fa, q0⟩ := Sys.over_sys.1 x
  have ⟨_, _, z0⟩ := Sys.over_sys.1 z.finite.over
  have ⟨cs, fb, _⟩ := Sys.over_sys.1 q.over
  simp only [Sys.rank_sys, Sys.size_sys] at near c
  have ⟨tm, le⟩ := (tame q).congr (Class.inf _ (v.const_le cs) fb) (inf_left_idem ..)
  have ker : Ker v N M K (M ⊓ N ⊓ B) := ⟨le_inf inf_le_left ge, inf_le_left, tm⟩
  have lo : exc M K * (exc N A * ((1 - δ) * u)) ≤ gap v r N M K (M ⊓ N ⊓ B) := by
    have l := (v.tower.nef_H.dot_le le).trans_eq (dot_smul ..)
    have s := excess_le_add_inf₂ (M ⊓ N) (K ⊔ A) B
    rw [excess_inf_sup_of_on_compl₂ om ok (by rwa [compl_compl]) (by rwa [compl_compl])] at s
    rw [dist_inf_eq] at near
    rw [Sys.rank_sys] at l
    rw [gap, excess_self_inf₃]
    linear_combination l + u * (s + near + exc_nonneg (M ⊓ N ⊓ (K ⊔ A)) B) + mul_le_mul_of_nonneg_left hu (exc_nonneg (M ⊓ N) B)
  replace near : exc (N ⊓ A ⊓ M) (M ⊓ N ⊓ B) ≤ δ * (exc M K * exc N A) :=
    (excess_mono₃ (by order) le_rfl).trans ((excess_le_dist₂ ..).trans ((dist_comm ..).trans_le near))
  generalize M ⊓ N ⊓ B = D at ker lo near
  obtain ⟨U, cu, n', a', om', ok', od⟩ := Site.exists_large <|
    (eventually_on N).and <| (eventually_on A).and <| (eventually_on M).and <| (eventually_on K).and (eventually_on D)
  rw [← Set.inter_union_compl U R'] at od
  replace n := On.inter n' n
  have na := Class.inf _ n (On.inter a' a)
  have dj : Disjoint (U ∩ R') (U ∩ R'ᶜ) := disjoint_compl_right.mono inf_le_right inf_le_right
  obtain ⟨Y, pet, on, -⟩ := exists_isPetridis v.field (t := (1 / 4) ^ m * exc M K) (by positivity) (cu.mono Set.inter_subset_left)
    (On.inter om' om) (N ⊓ A) D
  have y := on _ na od
  have l := pet.le.trans inf_le_left
  have small : exc (N ⊓ A) Y ≤ δ * 4 ^ m * exc N A := by
    have e : (1 / 4 : ℝ) ^ m * 4 ^ m = 1 := by simp
    rw [excess_of_ge₂ pet.le]
    refine le_of_mul_le_mul_left (a := (1 / 4) ^ m * exc M K) ?_ (by positivity)
    linear_combination pet.min (Class.inf _ (v.const_le cn) fa) le_rfl (On.compl na dj.symm) + near + exc_nonneg (Y ⊓ M) D -
      δ * exc M K * exc N A * e
  obtain ⟨M', K', E, e, m', k', ker', -, sum, err⟩ := ker.exists_sorted z.finite pet (by positivity) cn l (cu.mono Set.inter_subset_left) dj n y
    (On.inter ok' ok) od lo (m * i)
  have pw : (2 : ℝ) ^ (m * i) * ((1 / 4) ^ m) ^ i = (1 / 2) ^ (m * i) := by rw [← pow_mul, ← mul_pow]; norm_num
  have ik : (i : ℝ) = ↑(m * i) / m := by push_cast; field_simp
  have k0 := Nat.mul_pos m0 i0
  have il := Nat.le_mul_of_pos_left i m0
  generalize m * i = k at *
  have z' := e ▸ z.pow k
  have ⟨_, _, z1⟩ := Sys.over_sys.1 z'.finite.over
  have := z.nonneg
  have := z.error_nonneg
  have := rk_nonneg N
  have df {Y} (f : v.field Y) : exc N Y * (r - v.stableRadius (sys N Y) r) ∈ Set.Icc 0 (exc N Y * r) := by
    obtain e | q := (exc_nonneg N Y).eq_or_lt
    · simp [← e]
    have o := Sys.over_sys.2 ⟨cn, f, q⟩
    simp [q, stableRadius_le o p, stableRadius_nonneg o p]
  have each (j) : gap v r N M' K' (E j) ≤ exc M' K' * (exc N Y * (r - v.stableRadius (sys N Y) r) + rk N * (2 * (k * b + r) * (1 / 2) ^ k + 2 * k * η)) +
      if j ∈ range i then exc M' K' * (rk N * r) else 0 := by
    split_ifs with w
    · have g := (ker' j).gap_le z' cn (Class.bot _) bot_le p n (Class.bot _) m' k'
      have f := (df (Class.bot _)).2
      simp only [inf_bot_eq, excess_eq_zero₂.2 bot_le, excess_bot₂] at g f
      linear_combination g + exc M' K' * (f + (df pet.mem).1 + (by positivity : 0 ≤ rk N * (2 * (k * b + r) * (1 / 2) ^ k)))
    · have f : exc (M' ⊓ Y) (E j) ≤ exc M' K' * rk N * (1 / 2) ^ k := (err j).trans <| by
        rw [← pw]; gcongr _ * ?_ * (_ * ?_)
        exacts [rk_mono l, pow_le_pow_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by simpa using w)]
      linear_combination (ker' j).gap_le z' cn pet.mem l p n y m' k' + 2 * (k * b + r) * f
  replace sum := sum.trans (sum_le_sum fun j _ => each j)
  simp only [sum_add_distrib, sum_ite_mem, range_inter_range, min_eq_right il, sum_const, card_range, nsmul_eq_mul, ik] at sum
  refine le_of_mul_le_mul_left (a := exc M' K' * k * exc N A) ?_ (by positivity)
  linear_combination sum + exc M' K' * k * (stableRadius_quot cn fa pet.mem p + 2 * r * small + (r / m + 2 * (k * b + r) * (1 / 2) ^ k + 2 * k * η) * c)

theorem Near.stableRadius_le (h : v.Near X d) (x : X.Over v.const v.field) {r : ℝ} (p : 0 < r) : v.stableRadius X r ≤ d := by
  obtain ⟨C, h⟩ := h
  by_contra! lt
  have small {f g : ℝ → ℝ} {a} (f' : Continuous f) (g' : Continuous g) (l : f 0 < g 0) (p : 0 < a) : ∃ δ ∈ Set.Ioo 0 a, f δ < g δ :=
    (Eventually.and (Ioo_mem_nhdsGT p) ((f'.continuousAt.eventually_lt g'.continuousAt l).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨m, m0, hm⟩ := ((eventually_gt_atTop 0).and
    (((tendsto_const_div_atTop_nhds_zero_nat r).const_mul C).eventually_lt_const (u := v.stableRadius X r - d) (by simpa))).exists
  obtain ⟨δ, ⟨δ0, δ1⟩, hδ⟩ := small (f := fun δ => r - v.stableRadius X r + δ * r + 2 * r * δ * 4 ^ m + C * (r / m)) (g := fun δ => (1 - δ) * (r - d - δ))
    (by fun_prop) (by fun_prop) (by simp; linarith) (sub_pos.2 (lt.trans_le (Var.stableRadius_le x p.le)))
  obtain ⟨b, h⟩ := h δ δ0
  have t : Tendsto (fun k : ℕ => C * (2 * (k * b + r) * (1 / 2) ^ k)) atTop (𝓝 0) := by
    convert ((tendsto_self_mul_const_pow_of_lt_one one_half_pos.le one_half_lt_one).const_mul (2 * C * b)).add
      ((tendsto_pow_atTop_nhds_zero_of_lt_one one_half_pos.le one_half_lt_one).const_mul (2 * C * r)) using 2 <;> ring
  obtain ⟨i, i0, hi⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_mul_atTop' m0).eventually (t.eventually_lt_const (sub_pos.2 hδ)))).exists
  obtain ⟨η, ⟨η0, η1⟩, hη⟩ := small (g := fun η => (1 - δ) * (r - d - δ - η))
    (f := fun η => r - v.stableRadius X r + δ * r + 2 * r * δ * 4 ^ m + C * (r / m + 2 * (↑(m * i) * b + r) * (1 / 2) ^ (m * i) + 2 * ↑(m * i) * η))
    (by fun_prop) (by fun_prop) (by dsimp only [id] at hi ⊢; linarith) (sub_pos.2 δ1)
  obtain ⟨Z, X', Q, z, x', c, cov, w, q, l⟩ := h η η0
  linarith [stableRadius_le_of_covers x' x cov p.le,
    z.twist_le x' w q c p.le m0 i0 (sub_pos.2 η1).le (by linarith [z.le_stableRadius, stableRadius_le_dot z.finite z.nonneg])]

theorem degLe_of_near (x : X.Over v.const v.field) (h : v.Near X d) : v.DegLe X d := degLe_of_stableRadius x fun _ => h.stableRadius_le x

end SteinbergRankThree.Surface.Var
