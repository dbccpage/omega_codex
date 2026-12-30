import Gln.GaussianModel.RankTwo.Lift.MatchedUnits.GaussPointSolutions
import Gln.GaussianModel.RankTwo.Lift.MatchedUnits.Defs

noncomputable section

namespace RankTwoForms.Lift.Kit.Data

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Amb Match

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝒦 : Kit K P} {N : Amb K P} {θ e : ℝ} {ν : Numbers} {i : Bool}

theorem Frame.jet_le_vanishing {I : Bool → K.Mod Unit} (n : 𝒦.Frame N) (v : ∀ i, 𝒦.Vanishing N θ i (I i)) (h : 1 ≤ θ) (b : ∀ i, 4 * θ ≤ N.deg i) :
    𝒦.length N (𝒦.jet N (2 * θ)) (I true ⊔ I false ⊔ 𝒦.zero N θ) ≤ 21 * (𝒦.H ^ 2 * 𝒦.η) := by
  obtain ⟨J, j, g⟩ := 𝒦.glue n h b
  have l (i) := (j i).1
  have := n.jet_le (by linarith : 1 ≤ 2 * θ)
  have k (i) : 𝒦.length N (J i) (I true ⊔ I false ⊔ 𝒦.zero N θ) ≤ 9 * 𝒦.H ^ 2 * 𝒦.η + 𝒦.η := by
    have s : I i ≤ I true ⊔ I false := by cases i <;> simp
    refine (𝒦.length_mono N (le_refl (J i)) (sup_le_sup_right s (𝒦.zero N θ))).trans (((v i).complete (l i)).trans ?_)
    linarith [mul_le_mul_of_nonneg_left (j i).2 (sq_nonneg 𝒦.H)]
  have t := 𝒦.length_triangle N (𝒦.jet N (2 * θ)) (J true ⊔ J false ⊔ 𝒦.zero N θ) (I true ⊔ I false ⊔ 𝒦.zero N θ)
  rw [𝒦.length_sup_of_le _ _ le_sup_right] at t
  linarith [𝒦.length_sup_le N (J true) (J false) (I true ⊔ I false ⊔ 𝒦.zero N θ), k true, k false, 𝒦.η_le 2]

namespace Roomy

variable (r : 𝒦.Roomy e ν)
include r

theorem bounds : 2 ≤ ν.Θ ∧ 8 * ν.Θ ≤ ν.θ ∧ ν.m = 4 * ν.θ ∧ 2 * ν.m ≤ ν.d ∧ ν.d ≤ ν.n ∧ 128 * ν.n ≤ ν.A ∧ 4 * ν.A ≤ 𝒦.H := by
  have h : 8 * ν.Θ ≤ ν.θ := by unfold Numbers.θ; nlinarith [r.two_le]
  have m : ν.m = 4 * ν.θ := rfl
  have : 128 ≤ ν.n := by linarith [r.two_le, r.m_le, r.d_le]
  exact ⟨r.two_le, h, m, r.m_le, r.d_le, by nlinarith [r.le_A], r.le_H⟩

theorem error_succ (k : ℕ) : 1000 * (𝒦.H ^ k * 𝒦.η) ≤ 𝒦.H * (𝒦.H ^ k * 𝒦.η) := by
  obtain ⟨_, _, _, _, _, _, _⟩ := r.bounds
  exact mul_le_mul_of_nonneg_right (by linarith) (𝒦.η_pos.le.trans (𝒦.η_le k))

theorem error_le (k : ℕ) (h : k < 30 := by norm_num) : 1000 * (𝒦.H ^ k * 𝒦.η) ≤ 1 := by
  refine (r.error_succ k).trans ?_
  rw [← mul_assoc, ← pow_succ']; exact (𝒦.error_mono h).trans (by linarith [r.η_le])

protected theorem wide (G : 𝒦.Cut true ν.A (ν.n + ν.m)) : Wide 𝒦 G.V G.Q (ν.A / (ν.n + ν.m)) (ν.n + ν.m) := by
  obtain ⟨_, _, _, _, _, _, _⟩ := r.bounds
  apply wide <;> linarith [r.error_le 2]

theorem size_block (G : 𝒦.Cut true ν.A (ν.n + ν.m)) : G.V.size ≤ 𝒦.H / 3 := by
  obtain ⟨_, _, _, _, _, _, _⟩ := r.bounds
  linarith [size_eq G.V, G.V.tot_eq true, G.deg, G.deg', show (G.V.count : ℝ) ≤ 9 by exact_mod_cast G.count]

theorem le_deficit {x : ℝ} (h : (ν.d - ν.m) * x ^ 2 / 4 ≤ 8 * (2 * ν.θ) ^ 3) : x + 2 * 𝒦.η ≤ e := by
  obtain ⟨t, _, _, _, _, _, _⟩ := r.bounds
  have d : 0 < ν.d := by linarith
  have k {y} (h : y ^ 2 * ν.d ≤ ν.Θ ^ 30) : y ≤ e := le_of_pow_le_pow_left₀ two_ne_zero r.e_mem.1 (le_of_mul_le_mul_right (h.trans r.le_d) d)
  have a : 2 * x ≤ e := k <| by
    have : 2 ^ 24 * ν.Θ ^ 6 ≤ ν.Θ ^ 24 * ν.Θ ^ 6 := by gcongr
    unfold Numbers.θ at h
    linarith [mul_le_mul_of_nonneg_left r.m_le (sq_nonneg x), (by positivity : 0 ≤ ν.Θ ^ 6)]
  have b : 4 * 𝒦.η ≤ e := k <| by
    have := 𝒦.η_pos
    have : 𝒦.η * (ν.d * 𝒦.η) ≤ 1 * (𝒦.H * 𝒦.η) := by gcongr <;> linarith [r.error_le 0]
    linarith [r.error_le 1, one_le_pow₀ (n := 30) (by linarith : 1 ≤ ν.Θ)]
  linarith

end Roomy

namespace Equation

variable {G : 𝒦.Cut true ν.A (ν.n + ν.m)} (u : 𝒦.Equation ν G i)

theorem tot_amb_eq_add : u.amb.tot = ν.n + ν.d := by rw [tot_eq _ i, u.deg, u.deg']

theorem gen_amb_eq_one : u.amb.gen = 1 := by simp [u.gen, u.gen']

theorem equation_amb_admissible : 𝒦.Late u.amb := u.late.mul u.plain (by simp [u.gen, u.gen']) u.disjoint

theorem disjoint_Q : Disjoint u.amb.sites G.Q.sites := u.apart.mono_left u.subset

theorem B_le : u.B ≤ (u.amb * G.Q).source := u.solves.le

variable (r : 𝒦.Roomy e ν)
include r

theorem le_deg (j) : ν.d ≤ u.amb.deg j := by
  obtain rfl | rfl := Bool.eq_or_eq_not j i
  exacts [r.d_le.trans u.deg.ge, u.deg'.ge]

theorem size_ambient_le_div_twenty : u.amb.size ≤ 𝒦.H / 20 := by
  obtain ⟨_, _, _, _, _, _, _⟩ := r.bounds
  linarith [size_eq u.amb, u.tot_amb_eq_add, show (u.amb.count : ℝ) ≤ 9 by exact_mod_cast u.count]

theorem frame_equation_amb : 𝒦.Frame u.amb := u.equation_amb_admissible.frame (by linarith [u.size_ambient_le_div_twenty r, 𝒦.one_le])

theorem frame_V : 𝒦.Frame (u.amb * G.V) :=
  (u.equation_amb_admissible.mul G.plain (G.gen ▸ u.equation_amb_admissible.gen_pos) (u.disjoint_Q.mono_right Set.subset_union_left)).frame <| by
    linarith [mul_size u.amb G.V, u.size_ambient_le_div_twenty r, r.size_block G, 𝒦.one_le]

theorem frame_Q : 𝒦.Frame (u.amb * G.Q) := (u.frame_equation_amb r).mul_const (r.wide G).matrix.const u.disjoint_Q

theorem le_deg_mul {M : Amb K P} (m : M.Valid) (j) : 2 * (2 * ν.θ) ≤ (u.amb * M).deg j := by
  obtain ⟨_, _, _, _, _, _, _⟩ := r.bounds
  linarith [mul_deg u.amb M j, u.le_deg r j, m.deg_nonneg j]

theorem share_V : (u.amb * G.V).share 𝒦.γ (2 * ν.Θ) u.g ≤ 6 * (𝒦.H * 𝒦.η) := by
  obtain ⟨t, _, _, _, _, _, _⟩ := r.bounds
  obtain ⟨R, l, s, b⟩ := u.solves.sound
  have f := u.frame_V r
  have k (j) {X} (l : X ≤ (u.amb * G.V).source) (h : (u.amb * G.V).share (𝒦.page j) ν.θ X ≤ 𝒦.η) :
      (u.amb * G.V).share 𝒦.γ (2 * ν.Θ) X ≤ 2 * (𝒦.H * 𝒦.η) := by
    have m := mul_le_mul_of_nonneg_left ((inv_le_iff_one_le_mul₀ (by linarith)).1 (r.mass j)) (by linarith : 0 ≤ ν.Θ)
    have := 𝒦.maximum (i := j) (θ := 2 * ν.Θ) (t := ν.θ) f ⟨by linarith, by linarith⟩ ⟨by linarith, by unfold Numbers.θ; linarith⟩ l
    linarith [mul_le_mul_of_nonneg_left h 𝒦.H_pos.le, 𝒦.η_le 1]
  have v (j) := (u.vanishing j).le
  linarith [share_le_of_le_sup 𝒦.γ _ (2 * ν.Θ) (u.le.trans b) f.valid (sup_le (v _) (v _)) l, share_sup_le 𝒦.γ _ (2 * ν.Θ) _ _ f.valid (v true) (v false),
    k true (v _) (u.vanishing _).sound, k false (v _) (u.vanishing _).sound, k true l ((𝒦.proportion_part_le _ _ _ _ f.valid l).trans s)]

theorem solutions_le : 𝒦.length (u.amb * G.Q) ((u.amb * G.Q).source ⊓ 𝒦.jet (u.amb * G.V) (2 * ν.θ)) (u.B ⊔ 𝒦.zero (u.amb * G.Q) 𝒦.H) ≤
    22 * (𝒦.H ^ 2 * 𝒦.η) := by
  obtain ⟨_, _, -⟩ := r.bounds
  have f := u.frame_V r
  have q := (u.frame_Q r).valid
  have j := f.jet_le (by linarith : 1 ≤ 2 * ν.θ)
  have h₁ := f.jet_le_vanishing u.vanishing (by linarith) fun j => by linarith [u.le_deg_mul r G.plain.valid j]
  have h₂ := u.solves.complete
  rw [← mul_source] at h₂
  have v : 𝒦.jet (u.amb * G.V) (2 * ν.θ) ≲ u.I true ⊔ u.I false ⊔ 𝒦.zero (u.amb * G.V) ν.θ := (within_zero j).trans_le le_sup_right
  generalize u.I true ⊔ u.I false ⊔ 𝒦.zero (u.amb * G.V) ν.θ = Z at h₁ h₂ v
  generalize 𝒦.jet (u.amb * G.V) (2 * ν.θ) = J at *
  have h₃ := 𝒦.length_triangle (u.amb * G.Q) ((u.amb * G.Q).source ⊓ J) ((u.amb * G.Q).source ⊓ Z) (u.B ⊔ 𝒦.zero (u.amb * G.Q) 𝒦.H) q
    (Within.rfl.inf_inf v)
  rw [inf_comm _ Z, 𝒦.length_inf_of_le _ _ inf_le_left, inf_comm Z] at h₃
  linarith [𝒦.length_mono (u.amb * G.Q) (inf_le_right (a := (u.amb * G.Q).source)) le_rfl q v, (r.wide G).length_le q J Z, 𝒦.η_le 2]

theorem jet_le : 𝒦.length (u.amb * G.Q) (𝒦.jet (u.amb * G.Q) (2 * ν.θ)) (u.B ⊔ 𝒦.zero (u.amb * G.Q) 𝒦.H) ≤ 𝒦.H ^ 4 * 𝒦.η := by
  obtain ⟨_, _, _, _, -⟩ := r.bounds
  have h : 1 ≤ 2 * ν.θ := by linarith
  have f := u.frame_Q r
  have c := r.wide G
  have p := (u.frame_V r).price_length_dimension_bound_of_one_le _ h (u.le_deg_mul r G.plain.valid)
  have l := f.jet_le h
  have l' := l.trans (c.source_le u.equation_amb_admissible.valid u.disjoint_Q)
  have s := c.share_jet (u.frame_equation_amb r) u.disjoint_Q h fun j => by linarith [u.le_deg r j]
  have h₁ := u.solutions_le r
  generalize 𝒦.jet (u.amb * G.Q) (2 * ν.θ) = X at *
  generalize 𝒦.jet (u.amb * G.V) (2 * ν.θ) = J at *
  have h₂ := 𝒦.length_le_add_inf (u.amb * G.Q) X J (u.B ⊔ 𝒦.zero (u.amb * G.Q) 𝒦.H) f.valid ((p.within l').inf (by within))
  have h₃ := 𝒦.length_mono (u.amb * G.Q) (inf_le_inf_right J l) (le_refl (u.B ⊔ 𝒦.zero (u.amb * G.Q) 𝒦.H))
  have h₄ := mul_le_mul (le_trans (le_add_of_nonneg_right zero_le_one) p.coeffAddOneLeSq) s (share_nonneg _ _ _ _ p.valid l') (sq_nonneg _)
  linarith [c.length_le f.valid X J, p.length_le l', r.error_succ 2, r.error_succ 3, 𝒦.η_le 2, 𝒦.η_pos]

theorem rk_g : rk (span u.g) = (u.amb * G.Q).rank := by
  obtain ⟨_, _, _, _, _, _, _⟩ := r.bounds
  refine u.rank.trans (min_eq_left (not_lt.1 fun k => ?_))
  have h : 1 ≤ 2 * ν.θ := by linarith
  have t : 2 * ν.θ ≤ 𝒦.H := by linarith
  have f := u.frame_Q r
  have b := u.le_deg_mul r (r.wide G).matrix.const.valid
  have l := u.B_le
  have j := u.jet_le r
  generalize u.amb * G.Q = M at *
  generalize 2 * ν.θ = θ at *
  have H := 𝒦.H_pos.le
  have h₁ : 𝒦.dim M 𝒦.H u.B ≤ 𝒦.H := (div_le_iff₀ (𝒦.scale_pos f.valid)).2 <| (len_le_mul_rk H (le_sup_of_le_left ((twist _).mono l))).trans <|
    mul_le_mul_of_nonneg_left (k.le.trans (le_mul_of_one_le_left f.valid.rank_pos.le (𝒦.one_le_unit _))) H
  have h₂ := 𝒦.length_triangle M M.source (𝒦.jet M θ) (u.B ⊔ 𝒦.zero M 𝒦.H)
  have h₃ := (abs_le.1 (𝒦.gauss_source f h b)).2
  have h₄ : 2 * θ * (2 * θ) ≤ M.vol := mul_le_mul (b _) (b _) (by linarith) (f.valid.deg_nonneg _)
  rw [Data.gauss] at h₃
  linarith [𝒦.dim_le_add M 𝒦.H M.source u.B, 𝒦.le_dim f ⟨H, le_rfl⟩, mul_le_mul_of_nonneg_left h₄ H, mul_le_mul_of_nonneg_left t (sq_nonneg θ),
    mul_le_mul_of_nonneg_left f.tot_le (sq_nonneg θ), mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) h) H, r.error_le 4, 𝒦.η_le 4, 𝒦.one_le, sq_nonneg θ]

theorem share_w : 𝒦.H ≤ (u.amb * G.Q).share 𝒦.w 𝒦.H u.g + 𝒦.H ^ 9 * 𝒦.η := by
  obtain ⟨_, _, -⟩ := r.bounds
  linarith [𝒦.jet_generates (u.frame_Q r) (by linarith) (u.le_deg_mul r (r.wide G).matrix.const.valid) u.B_le, u.share ⟨𝒦.H_pos.le, le_rfl⟩,
    mul_le_mul_of_nonneg_left (u.jet_le r) 𝒦.H_pos.le, r.error_succ 5, 𝒦.error_mono (by norm_num : 6 ≤ 9), 𝒦.η_le 5, 𝒦.η_pos]

theorem share_γ : 2 * ν.Θ ≤ (u.amb * G.Q).share 𝒦.γ (2 * ν.Θ) u.g + e := by
  obtain ⟨_, _, _, _, _, _, _⟩ := r.bounds
  have h : 1 ≤ 2 * ν.θ := by linarith
  have t : 2 * ν.Θ ≤ 𝒦.H := by linarith
  have f := u.frame_Q r
  have z := Data.zero_le (𝒦 := 𝒦.toData) (N := u.amb * G.Q) 𝒦.H_pos.le
  have rod : 𝒦.Rod true (ν.d - ν.m) u.F := ⟨u.plain, u.gen', u.rod, u.deg_false_eq_zero⟩
  have h₁ := (r.wide G).deficit_sq u.late rod (u.frame_V r) u.disjoint u.disjoint_Q h
    (fun j => by have := u.le_deg r j; rw [mul_deg] at this; cases j <;> linarith [u.rod, u.deg_false_eq_zero])
    (by linarith [u.tot_amb_eq_add, mul_tot u.N u.F, rod.tot]) (by
      have : ν.n / 2 ≤ ν.A / (ν.n + ν.m) := by rw [le_div_iff₀ (by linarith)]; nlinarith [r.le_A]
      linarith [mul_le_mul (by linarith : 4 ≤ 2 * ν.θ) this (by linarith) (by linarith)])
    (sup_le u.B_le z) ((within_zero le_rfl).trans_le le_sup_right)
  have h₂ := r.le_deficit (h₁.trans (by linarith [u.solutions_le r, r.error_le 2, r.error_le 3, one_le_pow₀ (n := 3) h]))
  have h₃ := deficit_mono 𝒦.γ (by linarith : 2 * ν.Θ ≤ 2 * ν.θ) le_rfl f.valid (sup_le u.B_le z)
  rw [deficit_eq] at h₃
  linarith [share_sup_le 𝒦.γ _ (2 * ν.Θ) _ _ f.valid u.B_le z, f.share_zero' _ le_rfl, share_mono 𝒦.γ t le_rfl f.valid z, u.share' ⟨by linarith, t⟩]

theorem divisor : 𝒦.Divisor ν.Θ e (u.amb * G.Q) (u.S ∪ G.Q.sites ∪ u.T) u.g :=
  ⟨(u.frame_Q r).plain, (u.countable.union (r.wide G).matrix.const.valid.countable).union u.countable',
    (Set.union_subset_union_left _ u.subset).trans Set.subset_union_left, u.lies', u.le.trans u.B_le, u.rk_g r, u.share_w r, u.share_γ r⟩

end Equation

end RankTwoForms.Lift.Kit.Data
