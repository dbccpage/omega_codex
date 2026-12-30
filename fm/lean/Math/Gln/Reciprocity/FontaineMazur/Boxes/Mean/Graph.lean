import Gln.Reciprocity.FontaineMazur.Boxes.Mean.Arrow
import Gln.Reciprocity.FontaineMazur.Boxes.Basic
import Gln.Reciprocity.FontaineMazur.Boxes.Reading.Basic
import Gln.Reciprocity.FontaineMazur.Boxes.Tight.Defs

noncomputable section

open Finset Real NumberField CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped NNReal RealInnerProductSpace BigOperators

namespace FontaineMazurTheory.Boxes.Mean

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} {L : AdicRep Γ B} (R : L.Reader)
  {D 𝒮 : Type} [Finite D] [Nonempty D] [AddCommGroup 𝒮] [Finite 𝒮] {t K : ℕ}

section

variable (S : W.Stage) (t) (h : ℝ → Γ → D → B.Torus) (x : ℝ)

def data (p : ℕ) (v : S.Place p) : S.Point (L.Reg t × D) :=
  R.displaced S.toPoints t t (S.frob v) (h (log p - x) (S.frob v))

def graph : S.Point (L.Reg t × D) := S.barycentre (data R t S h x) 1 1 (exp x)

theorem isBarycentre_graph :
    S.IsBarycentre (window 1 (exp x)) (exp x) (data R t S h x) (graph R t S h x) := by
  simpa only [one_mul, graph] using S.isBarycentre (data R t S h x) 1 one_pos (exp_pos x)

theorem centre_eq (b : ℝ) : S.centre (fun u g => R.displaced S.toPoints t t g (h u g)) b (exp x) 1 =
    S.barycentre (data R t S h x) 1 b (exp x) := by
  simp only [FrobModel.centre, log_exp, inv_one, one_mul]
  rfl

theorem data_shift (y : ℝ) : data R t S (fun u => h (u + y)) (x + y) = data R t S h x := by
  ext p v
  simp only [data, ← sub_sub, sub_add_cancel]

theorem height_data (p v) : S.HeightLE (data R t S h x p v) 0 := R.height_displaced S.toModel le_rfl _ _

end

def heft : ℝ≥0 := 4 * R.exists_weight_le.choose + 1

theorem windowWeightBound_pos : (0 : ℝ) < heft R := by unfold heft; positivity

theorem integral_window_le_heft_mul (S : W.Stage) (x : ℝ) {f : ∀ p, S.Place p → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ p v, f p v ≤ R.weight (S.frob v) * c) : S.integral (window 1 (exp x)) f ≤ heft R * c := by
  refine (S.integral_le (c := R.exists_weight_le.choose * c) fun p _ v => (h p v).trans ?_).trans ?_
  · gcongr
    exact_mod_cast R.exists_weight_le.choose_spec _
  · grw [Window.weight_le_four le_rfl (exp_pos x)]
    simp only [heft]; push_cast; linarith

theorem integral_norm_data_le (t) (S : W.Stage) (h : ℝ → Γ → D → B.Torus) (x) :
    (S.integral (window 1 (exp x)) fun p v => ‖data R t S h x p v‖) ≤ heft R * √B.unit * √t := by
  rw [mul_assoc, mul_comm √_, ← sqrt_mul t.cast_nonneg]
  exact integral_window_le_heft_mul R S x (sqrt_nonneg _) fun _ _ => R.norm_displaced_le _ le_rfl _ _

theorem norm_graph_le (t) (S : W.Stage) (h : ℝ → Γ → D → B.Torus) (x) :
    ‖graph R t S h x‖ ≤ heft R * √B.unit * √t :=
  (isBarycentre_graph ..).norm_le_integral.trans (integral_norm_data_le ..)

variable (B) in
def cost (r : ℝ) (K : ℕ) : ℝ := √(B.carry * (log (2 + r) + K))

theorem le_of_sq_le_carry_mul_log_for_cost {d r : ℝ} {n : ℕ} (h : d ^ 2 ≤ B.carry * (log (2 + r) + log n)) (le : n ≤ K) :
    d ≤ cost B r K := by
  have := B.one_le_carry
  refine le_sqrt_of_sq_le (h.trans ?_)
  grw [log_le_self n.cast_nonneg, le]

theorem strain_graph_le (S : W.Stage) (x : ℝ) {h : ℝ → Γ → D → B.Torus} {h' : ℝ → Γ → 𝒮 → B.Torus}
    (add : ∀ u g, NearlyAdditive K (h' u g)) (a : 𝓞 B.E) (ψ : D → 𝒮)
    (eq : ∀ u g z, h' u g (ψ z) = a • h u g z) :
    strain (fun w => (algebraMap _ B.Adic a • w.1, ψ w.2)) (graph R t S h x) (graph R t S h' x) ≤
      heft R * cost B ‖B.emb a‖ K := by
  classical
  refine (strain_le_integral (isBarycentre_graph ..) (isBarycentre_graph ..) _).trans
    (integral_window_le_heft_mul R S x (sqrt_nonneg _) fun p v => ?_)
  simp only [data, AdicRep.Reader.displaced, strain_smul]
  generalize S.frob v = g, log p - x = u
  obtain ⟨F, card, mem⟩ := add u g
  gcongr
  have := S.dist_relabel_sum_reading_sq_le (R.fills_displaced (le_refl t) g (h' u g))
    (R.fills_displaced (le_refl t) g (h u g)) (F := F.image (-·)) (a := a) (r := ‖B.emb a‖)
    (((Equiv.prodComm _ _).trans (tilt fun w => (algebraMap _ B.Adic a • w.1, ψ w.2))).trans (.prodComm _ _))
    (by simpa using B.norm_mul_div_le (B.emb a) (le_refl t))
    (fun w => ⟨_, mem_image_of_mem _ (mem w.1.2 (ψ w.2.2)), le_trans (le_of_eq (by
      rw [← B.len_zero t]
      congr 1
      simp only [Equiv.trans_apply, Equiv.prodComm_apply, tilt_apply, Prod.fst_swap, Prod.snd_swap,
        Prod.fst_add, Prod.snd_add, map_add, B.read_smul, eq, smul_sub]
      abel)) (_root_.norm_nonneg _)⟩) fun _ => rfl
  rw [strain, ← S.dist_relabel (.prodComm _ _), S.relabel_prodComm]
  rw [← S.relabel_relabel, ← S.relabel_relabel, S.relabel_prodComm] at this
  exact le_of_sq_le_carry_mul_log_for_cost this (card_image_le.trans card)

theorem dist_graph_le (S : W.Stage) (x : ℝ) {h : ℝ → Γ → D → B.Torus} {h' : ℝ → Γ → 𝒮 → B.Torus}
    (add : ∀ u g, NearlyAdditive K (h' u g)) (ψ : D → 𝒮) (eq : ∀ u g z, h' u g (ψ z) = -h u g z) {d : ℝ}
    (hd : strain (fun z => (0, ψ z)) 0 (graph R t S h' x) + ‖graph R t S h' x ∔ S.sum (S.neg _) 0‖ ≤ d) :
    dist (graph R t S h x) (S.sum (S.whole _) 0) ≤
      heft R * (cost B 0 K + B.error 0) + d + √(2 * (1 + heft R) * (‖S.whole 𝒮‖ * d)) := by
  have fills (u g) : Fills t fun w : (L.Reg t × D) × 𝒮 => B.read t (R.form g) w.1.1 - h' u g (w.2 - ψ w.1.2) :=
    (fillsGiven_snd fun y => R.fills_displaced le_rfl g fun z => h' u g (y - ψ z)).fills
  refine dist_le_of_strain (isBarycentre_graph R t S h' x) (isBarycentre_graph R t S h x) _
    (z' := fun p v => R.weight (S.frob v) • S.reading t fun w =>
      B.read t (R.form (S.frob v)) w.1.1 - h' (log p - x) (S.frob v) (w.2 - ψ w.1.2))
    (a := fun _ v => R.weight (S.frob v)) (fun p v => ?_) (fun p v => ?_)
    (by simpa using integral_window_le_heft_mul R S x (f := fun _ v => R.weight (S.frob v)) zero_le_one (by simp))
    (integral_window_le_heft_mul R S x (add_nonneg (sqrt_nonneg _) (B.error_nonneg _)) fun p v => ?_) hd
  · rw [data, AdicRep.Reader.displaced, ← EuclideanCone.smul_zero (X := S.Point D) (R.weight (S.frob v)),
      ← S.smul_sum, S.relabel_smul, ← S.reading_comp_snd (R.fills_displaced le_rfl _ _)]
    congr 1
    exact S.relabel_reading_eq (R.fills_displaced le_rfl _ _).comp_snd _ (by simp)
  · rw [EuclideanCone.inner_smul_right, ← S.info_snd]
    exact mul_nonneg NNReal.zero_le_coe (S.inner_info_reading_nonneg (fills _ _) _)
  rw [data, AdicRep.Reader.displaced, ← EuclideanCone.smul_zero (X := S.Point 𝒮) (R.weight (S.frob v)),
    ← S.smul_sum, ← smul_coneAdd, ← smul_coneAdd, dist_smul_smul, S.sum_coneAdd_sum, coneAdd_zero, zero_coneAdd]
  generalize S.frob v = g, log p - x = u
  obtain ⟨F, card, mem⟩ := add u g
  gcongr
  have shift := S.dist_reading_add_coneAdd_le (R.fills_displaced (le_refl t) g (h u g)) le_rfl
    fun y => -h' u g y
  rw [Nat.sub_self] at shift
  refine (dist_triangle _ _ _).trans (add_le_add ((dist_coneAdd_right_le ..).trans (le_of_sq_le_carry_mul_log_for_cost ?_ card)) shift)
  refine S.dist_reading_sq_le (fills u g) ((R.fills_displaced le_rfl g (h u g)).add_snd fun y => -h' u g y)
    fun w => ⟨_, mem (w.2 - ψ w.1.2) (ψ w.1.2), le_of_eq ?_⟩
  rw [← B.len_zero t, sub_add_cancel, eq]
  congr 1
  abel

variable (ι : InfinitePlace B.E)

def along : ℂ →+ B.Torus := B.toTorus.comp (AddMonoidHom.single (fun _ => ℂ) ι)

theorem along_apply (c : ℂ) : along ι c = B.toTorus (Pi.single ι c) := rfl

theorem smul_along (a : 𝓞 B.E) (c : ℂ) : a • along ι c = along ι (B.emb a ι * c) := by
  rw [along_apply, along_apply, B.smul_toTorus, Pi.single_mul_right]

theorem len_along_le (t : ℕ) (c : ℂ) : B.len t (along ι c) ≤ exp (‖B.radix‖ * t) * ‖c‖ := by
  grw [along_apply, B.len_toTorus_le, norm_mul_le, Pi.norm_single, norm_pow_le, mul_comm _ (t : ℝ), exp_nat_mul]
  gcongr
  linarith [add_one_le_exp ‖B.radix‖]

theorem norm_seed_apply_le (z : B.Digits t) : ‖B.seed z ι‖ ≤ B.radius :=
  (norm_le_pi_norm _ ι).trans (B.norm_seed_le z)

def line (t : ℕ) (c : ℝ → Γ → ℂ) (u : ℝ) (g : Γ) (z : B.Digits t) : B.Torus := along ι (B.seed z ι * c u g)

def lines (t : ℕ) {n : ℕ} (c : Fin n → ℝ → Γ → ℂ) (u : ℝ) (g : Γ) (z : Fin n → B.Digits t) : B.Torus :=
  along ι (∑ j, B.seed (z j) ι * c j u g)

omit [Group Γ]

theorem nearlyAdditive_line (t) (c : ℝ → Γ → ℂ) (u g) :
    NearlyAdditive #(B.ball (3 * B.radius)) (line ι t c u g) := by
  classical
  refine ⟨image (fun b => along ι (B.emb b ι * c u g)) _, card_image_le, fun z z' => ?_⟩
  obtain ⟨b, mem, eq⟩ := B.exists_seed_add z z'
  refine mem_image.2 ⟨b, mem, ?_⟩
  simp only [line, eq, Pi.add_apply, add_mul, map_add]
  abel

theorem nearlyAdditive_lines (t) {n : ℕ} (c : Fin n → ℝ → Γ → ℂ) (u g) :
    NearlyAdditive (#(B.ball (3 * B.radius)) ^ n) (lines ι t c u g) := by
  classical
  refine ⟨(Fintype.piFinset fun _ => B.ball (3 * B.radius)).image
    fun b => along ι (∑ j, B.emb (b j) ι * c j u g), card_image_le.trans (by simp), fun z z' => ?_⟩
  choose b mem eq using fun j => B.exists_seed_add (z j) (z' j)
  refine mem_image.2 ⟨b, Fintype.mem_piFinset.2 mem, ?_⟩
  simp only [lines, eq, Pi.add_apply, add_mul, sum_add_distrib, map_add]
  abel

end FontaineMazurTheory.Boxes.Mean
