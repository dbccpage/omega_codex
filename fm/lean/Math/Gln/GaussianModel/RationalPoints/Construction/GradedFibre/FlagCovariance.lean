import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.Defs

noncomputable section
namespace GaussianFoundations.Points.Construction.Recording
open Finset Lin.Sub GaussianFoundations.Flag Maass MeasureTheory
variable {L : Lin} [World L] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] (F : Flag (L.Sub Unit)) (X Y : L.Sub ι) (T U : L.Map ι κ) {δ : ℝ}

def bias : ℝ := (F.map (powMap ι)).meanOn X - rk X * F.mean

theorem integrates_bias : Integrates (fun u => rk ((F u).pow ι ⊓ X) - rk X * rk (F u)) (bias F X) :=
  (((F.map (powMap ι)).integrates_meanOn X).sub (F.integrates_mean.mul (rk X))).congr (fun u => by split <;> simp [mul_sub]) rfl

def lag : ℝ := -bias F T.graph

theorem excess_image₃ (Y : L.Sub κ) : exc (T.image X) Y = exc X (T.preimage Y) := by
  have := T.rk_exact (X ⊓ T.preimage Y)
  rw [inf_assoc, inf_eq_right.2 (T.preimage_mono bot_le), T.image_inf_preimage] at this
  simp only [excess_eq_rank_sub_rank_inf₂]; linarith [T.rk_exact X]

theorem integrates_flagCovarianceLag : Integrates (fun u => exc (T.image ((F u).pow ι)) ((F u).pow κ)) (lag F T) := by
  refine (Integrates.zero.sub (integrates_bias F T.graph)).congr (fun u => ?_) (zero_sub _)
  have : (F u).pow _ ⊓ T.graph = (Lin.Map.pair 1 T).image ((F u).pow ι ⊓ T.preimage ((F u).pow κ)) := by
    ext x; simp only [Lin.Map.mem_image]
    exact ⟨fun h => ⟨fun i => x (.inl i), by simp_all [Lin.Map.mem_graph, funext_iff]⟩, by rintro ⟨x, h, rfl⟩; simp_all [Lin.Map.mem_graph]⟩
  rw [this, (Lin.Map.pair 1 T).rk_image_eq _ fun x y h => funext fun i => by simpa using congrFun h (.inl i), excess_image₃, excess_eq_rank_sub_rank_inf₂]; simp

variable {F X} in
theorem bias_indep (h : ∀ u, Indep X (F u)) : bias F X = 0 :=
  (integrates_bias F X).unique .zero fun u => by rw [inf_comm, rk_inf_pow (h u), sub_self]

variable {X Y} in
theorem flagCovariance_projAlong_le (c : IsCompl X Y) : lag F (projAlong c) ≤ -bias F X - bias F Y := by
  refine (integrates_flagCovarianceLag ..).le (((Integrates.zero.sub (integrates_bias F X)).sub (integrates_bias F Y)).congr (fun _ => rfl) (by simp)) fun u => ?_
  have l : (F u).pow ι ⊓ X ⊔ (F u).pow ι ⊓ Y ≤ (F u).pow ι ⊓ (projAlong c).preimage ((F u).pow ι) :=
    sup_le (fun x h => ⟨h.1, Lin.Map.mem_preimage.2 (((projAlong_eq_self c).2 h.2).symm ▸ h.1)⟩)
      fun x h => ⟨h.1, Lin.Map.mem_preimage.2 (((projAlong_eq_zero c).2 h.2).symm ▸ zero_mem _)⟩
  have := rk_sup_add_inf ((F u).pow ι ⊓ X) ((F u).pow ι ⊓ Y)
  rw [(c.disjoint.mono inf_le_right inf_le_right).eq_bot, rk_bot] at this
  rw [excess_image₃, excess_eq_rank_sub_rank_inf₂, rk_pow, ← rk_add_of_isCompl c]; linarith [rk_mono l]

theorem bias_exact : bias F X ≤ bias F (X ⊓ T.ker) + bias F (T.image X) + lag F T := by
  refine (integrates_bias ..).le (((integrates_bias ..).add (integrates_bias ..)).add (integrates_flagCovarianceLag ..)) fun u => ?_
  have e := T.rk_exact ((F u).pow ι ⊓ X)
  have l : exc (T.image ((F u).pow ι ⊓ X)) ((F u).pow κ) ≤ exc (T.image ((F u).pow ι)) ((F u).pow κ) := by gcongr; exact inf_le_left
  have l' : rk ((F u).pow κ ⊓ T.image ((F u).pow ι ⊓ X)) ≤ rk ((F u).pow κ ⊓ T.image X) := by gcongr; exact inf_le_right
  rw [excess_eq_rank_sub_rank_inf₂, inf_comm (T.image _)] at l; rw [inf_assoc] at e; rw [← T.rk_exact X]; linarith

theorem flagCovarianceLag_nonneg : 0 ≤ lag F T := Integrates.zero.le (integrates_flagCovarianceLag ..) (by simp)

theorem flagCovariance_comp_le (U : L.Map κ μ) : lag F (U.comp T) ≤ lag F T + lag F U :=
  (integrates_flagCovarianceLag ..).le ((integrates_flagCovarianceLag ..).add (integrates_flagCovarianceLag ..)) fun u => by
    rw [Lin.Map.image_comp]; exact (excess_triangle₄ _ (U.image ((F u).pow κ)) _).trans (add_le_add (U.excess_image_le₄ ..) le_rfl)

theorem flagCovariance_add_le : lag F (T + U) ≤ lag F T + lag F U :=
  (integrates_flagCovarianceLag ..).le ((integrates_flagCovarianceLag ..).add (integrates_flagCovarianceLag ..)) fun _ => (excess_mono₃ (T.image_add_le ..) le_rfl).trans (excess_sup_le₂ ..)

variable {T} in
theorem image_pow_le {Q : L.Sub Unit} (h : Indep T.graph Q) : T.image (Q.pow ι) ≤ Q.pow κ := Lin.Map.image_le_iff.2 fun x m => by
  obtain ⟨v, k, rfl⟩ := Lin.Sub.mem_map.1 ((map_inf_pow h .fst).ge (show x ∈ _ by simpa only [T.graph_total, top_inf_eq]))
  simp_all [Lin.Map.mem_graph]

variable {F T} in
theorem flagCovariance_eq_zero_of_indep (h : ∀ u, Indep T.graph (F u)) : lag F T = 0 := by rw [lag, bias_indep h, neg_zero]

@[simp] theorem flagCovariance_ofMat (f : Mat ι κ) : lag F (.ofMat f) = 0 := flagCovariance_eq_zero_of_indep fun u => Class.HasMap.ofMat (P := Apart (F u)) f
@[simp] theorem flagCovariance_zero : lag F (0 : L.Map ι κ) = 0 := by rw [← Lin.Map.ofMat_zero, flagCovariance_ofMat]
@[simp] theorem flagCovariance_one : lag F (1 : L.Map ι ι) = 0 := by rw [← Lin.Map.ofMat_one, flagCovariance_ofMat]

theorem flagCovariance_sub_le : lag F (T - U) ≤ lag F T + lag F U := by
  rw [show T - U = T + (Lin.Map.ofMat (-1)).comp U by ext; simp [sub_eq_add_neg]]
  exact (flagCovariance_add_le ..).trans (by simpa using flagCovariance_comp_le F U (.ofMat (-1 : Mat κ κ)))

theorem flagCovarianceLag_sum_le {σ : Type*} (s : Finset σ) (T : σ → L.Map ι κ) : lag F (∑ a ∈ s, T a) ≤ ∑ a ∈ s, lag F (T a) :=
  le_sum_of_subadditive _ (flagCovariance_zero F).le (flagCovariance_add_le F) s T

theorem bias_image_le {T : L.Map ι ι} (h : Function.Injective T) : bias F (T.image X) ≤ bias F X + lag F T := by
  refine (integrates_bias ..).le ((integrates_bias ..).add (integrates_flagCovarianceLag ..)) fun u => ?_
  have l := (rk_le_rk_add_excess _ _).trans (add_le_add le_rfl (excess_inf_right_le ((F u).pow ι) (T.image ((F u).pow ι)) (T.image X)))
  have e := rk_sup_add_inf (T.image ((F u).pow ι)) (T.image X)
  rw [excess_swap₂] at l; simp only [← T.image_sup, T.rk_image_eq _ h] at *
  linarith [rk_sup_add_inf ((F u).pow ι) X]

variable {F X} in
theorem bias_pack {Φ : L.Sub (ι ⊕ Unit)} (p : IsPacking Φ) (i : Indep X Φ) (h : ∀ u, Indep (F u) Φ) :
    bias F (pack Φ X) = (Nat.card ι : ℝ)⁻¹ * bias F X := (integrates_bias ..).unique ((integrates_bias ..).mul _) fun u => by
  rw [← p.packs.pack_pow (h u).symm, ← p.packs.pack_inf, p.rk_pack i, p.rk_pack (Indep.inf_left ((Apart Φ).pow (h u)) i)]; ring

def Lowers (δ : ℝ) (T : L.Map Unit Unit) : Prop := ∀ u, T.image (F u) ≤ F (u - δ)

variable {F} in
theorem Lowers.flagCovarianceLag_le {T : L.Map Unit Unit} (h : Lowers F δ T) (pos : 0 ≤ δ) : lag F T ≤ δ * rk T.range := by
  have e : (F.shift δ).meanOn T.range - F.meanOn T.range = δ * rk T.range := by simp [← pair_ind, pair_shift_left]
  refine (integrates_flagCovarianceLag ..).le (e ▸ (integrates_meanOn ..).sub (integrates_meanOn ..)) fun u => ?_
  simp only [pow_unit, shift_apply, sub_sub_sub_cancel_right]
  rw [← excess_of_ge₂ (inf_le_inf_right _ (F.antitone (by linarith)))]
  exact excess_mono₃ (le_inf (h u) (T.image_mono le_top)) inf_le_left

section
variable {F} {G : Flag (L.Sub Unit)} {T : L.Map Unit Unit} (i : Function.Involutive T) (e : ∀ u, G u = T.image (F u))
include i e

theorem dist_eq_two_mul_flagCovarianceLag : dist G F = 2 * lag F T :=
  (integrates_dist ..).unique ((integrates_flagCovarianceLag ..).mul 2) fun u => by simp [e, dist_eq_two_mul_excess, T.rk_image_eq _ i.injective, pow_unit]

theorem flagCovariance_le_d2 : lag F T ≤ d2 G F := by
  linarith [dist_eq_two_mul_flagCovarianceLag i e, flagCovarianceLag_nonneg F T, le_of_sq_le_sq (by simpa using dist_sq_le G F) (d2_nonneg G F)]

theorem Lowers.d2_sq_le (h : Lowers F δ T) : d2 G F ^ 2 ≤ δ * (2 * lag F T) := by
  have a {F G : Flag (L.Sub Unit)} (h : ∀ u, G u ≤ F (u - δ)) : ∀ᵐ p ∂joint G F, p.1 ≤ p.2 + δ := by
    have := le_iff_ae.1 (show G.comp _ .id ≤ F.shift δ by simpa [Flag.le_def])
    rw [shift, joint_comp] at this; exact ae_of_ae_map (by fun_prop) this
  have b := a (F := G) (G := F) fun u x m => e _ ▸ Lin.Map.mem_image.2 ⟨_, h u (Lin.Map.mem_image.2 ⟨x, m, rfl⟩), i x⟩
  rw [joint_swap] at b
  rw [← dist_eq_two_mul_flagCovarianceLag i e, d2_sq_eq_integral, dist_def, ← integral_const_mul]
  refine integral_mono_ae (memLp_sub ..).integrable_sq (((memLp_sub ..).integrable one_le_two).abs.const_mul _) ?_
  filter_upwards [a fun u => (e u).trans_le (h u), ae_of_ae_map (by fun_prop) b] with p l (l' : p.2 ≤ p.1 + δ)
  rw [← sq_abs, sq]; gcongr; rw [abs_le]; constructor <;> linarith

end

variable {P : Type*} [Fintype P] {Q : Partition L P} {T : P → L.Map ι κ} (o : ∀ a, Q.Off.HasMap (T a))
include o

theorem op_comp (U : P → L.Map κ μ) : (op Q fun a => (U a).comp (T a)) = (op Q U).comp (op Q T) := map_ext Q fun a x h => by
  simp [op_apply Q _ h, op_apply Q U (image_pow_le (o a a) (Lin.Map.mem_image.2 ⟨x, h, rfl⟩))]

theorem proj_op (a x) : proj Q a (op Q T x) = T a (proj Q a x) := by
  classical simp [op, fun b => proj_apply Q (a := a) (image_pow_le (o b b) (Lin.Map.mem_image.2 ⟨_, proj_mem Q b x, rfl⟩))]

theorem preimage_op (Y : P → L.Sub κ) : (op Q T).preimage (Q.mix Y) = Q.mix fun a => (T a).preimage (Y a) := by ext; simp [mem_mix, proj_op o]

theorem ker_op : (op Q T).ker = Q.mix fun a => (T a).ker := by rw [← preimage_op o, Q.mix_bot]

theorem injective_op (h : ∀ a, Function.Injective (T a)) : Function.Injective (op Q T) := by
  simp_all only [Lin.Map.injective_iff, ker_op o, Q.mix_bot]

theorem image_op (X : P → L.Sub ι) (x : ∀ a, Q.Off (X a)) : (op Q T).image (Q.mix X) = Q.mix fun a => (T a).image (X a) := by
  have : Q.mix (fun a => (T a).graph) = (op Q T).graph := eq_of_le_of_rk_le (Q.mix_le_iff'.2 fun a v h => by
    rw [Lin.Map.mem_graph, op_apply Q (a := a) T (by simp_all)]; exact Lin.Map.mem_graph.1 h.1) (by simp [Q.rk_mix o])
  rw [Lin.Map.image, ← this, ← Q.mix_relImage o x]; rfl

end GaussianFoundations.Points.Construction.Recording
