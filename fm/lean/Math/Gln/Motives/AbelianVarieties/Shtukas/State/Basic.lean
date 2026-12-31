import Gln.Motives.AbelianVarieties.Shtukas.State.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Size
import Gln.Motives.AbelianVarieties.Shtukas.Chart.Product
open scoped FiniteCoverTheory.Flags

set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags Filter Topology MeasureTheory

theorem State.dist_le_of_gap {L M : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] [CompleteLattice M] [GaussianFoundations.RankLattice M] [CompleteSpace M] {y z : GaussianFoundations.Flag L} {y' z' : GaussianFoundations.Flag M}
    (h : ∀ s t, GaussianFoundations.exc (y s) (z t) ≤ GaussianFoundations.exc (y' s) (z' t))
    (h' : ∀ s t, GaussianFoundations.exc (z s) (y t) ≤ GaussianFoundations.exc (z' s) (y' t)) : dist y z ≤ dist y' z' := by
  have key {y z : GaussianFoundations.Flag L} {y' z' : GaussianFoundations.Flag M} (h : ∀ s t, GaussianFoundations.exc (y s) (z t) ≤ GaussianFoundations.exc (y' s) (z' t)) (s) :
      GaussianFoundations.Flag.excess y z s ≤ GaussianFoundations.Flag.excess y' z' s := by
    rw [FiniteCoverTheory.Flags.excess_eq_shift z y s, FiniteCoverTheory.Flags.excess_eq_shift z' y' s, ← integral_gap_cut y, ← integral_gap_cut y']
    exact integral_mono (integrable_gap_cut ..) (integrable_gap_cut ..) fun t => by
      simpa only [GaussianFoundations.Flag.shift_apply] using h t (t - s)
  refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
  rw [FiniteCoverTheory.Flags.dist_sq_eq_calls, FiniteCoverTheory.Flags.dist_sq_eq_calls]
  exact mul_le_mul_of_nonneg_left (integral_mono (Integrable.add (integrableOn_call ..) (integrableOn_call ..))
    (Integrable.add (integrableOn_call ..) (integrableOn_call ..)) fun t => by
      first | exact add_le_add (key h t) (key h' t) | exact add_le_add (key h' t) (key h t)) (by norm_num)

namespace Index
variable {I : Index}

section
variable {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, GaussianFoundations.RankLattice (L i)] [∀ i, CompleteSpace (L i)] {y z : ∀ i, GaussianFoundations.Flag (L i)}

theorem Normed.zero : I.Normed (L := L) fun _ => 0 := ⟨0, by simp⟩

theorem Normed.add : I.Normed y → I.Normed z → I.Normed fun i => (y i + z i)
  | ⟨a, h⟩, ⟨b, k⟩ => ⟨a + b, by filter_upwards [h, k] with i h k; linarith [GaussianFoundations.Flag.norm_add_le (y i) (z i)]⟩

theorem Normed.smul {c : ℝ} (hc : 0 ≤ c) : I.Normed y → I.Normed fun i => ((c : ℝ) • y i)
  | ⟨a, h⟩ => ⟨c * a, h.mono fun i h => by rw [GaussianFoundations.Flag.norm_smul _ hc, mul_assoc]; gcongr⟩

theorem Normed.of_sq {C : ℝ} (h : ∀ᶠ i in I.𝒰, ‖y i‖ ^ 2 ≤ C * I.U i) : I.Normed y :=
  ⟨√C, h.mono fun i h => by rw [← Real.sqrt_mul' _ (I.U_nonneg i)]; exact Real.le_sqrt_of_sq_le h⟩

theorem Normed.mul_le : I.Normed y → I.Normed z →
    ∃ C, ∀ᶠ i in I.𝒰, ‖y i‖ * ‖z i‖ ≤ C * I.U i
  | ⟨a, h⟩, ⟨b, k⟩ => ⟨a * b, by
    filter_upwards [h, k] with i h k
    refine (mul_le_mul h k (GaussianFoundations.Flag.norm_nonneg _) ((GaussianFoundations.Flag.norm_nonneg _).trans h)).trans_eq ?_
    linear_combination a * b * I.sq_sqrt i⟩

theorem Normed.bounded_pair (h : I.Normed y) (k : I.Normed z) : I.Bounded fun i => GaussianFoundations.Flag.pair (y i) (z i) / I.U i :=
  (h.mul_le k).imp fun _ h => h.mono fun i h => by
    rw [abs_div, abs_of_pos (I.U_pos i), div_le_iff₀ (I.U_pos i)]
    exact (GaussianFoundations.Flag.abs_pair_le ..).trans h

end

variable {S : I → System} {Ω Ω' : I → Type} {y : ∀ i, (S i).Flag (Ω i)} {y' : ∀ i, (S i).Flag (Ω' i)}

theorem Tame.normed (h : I.Tame y) : I.Normed y := by
  obtain ⟨b, hb, h⟩ := h 1 one_pos
  refine ⟨1 + 2 * b, h.mono fun i h => ?_⟩
  have p : 0 ≤ b * √(I.U i) := by positivity
  have c := clip_mem_Icc_const (y i) (neg_le_self p)
  have z : (0 : (S i).Flag (Ω i)) ∈ Set.Icc (GaussianFoundations.Flag.const (-(b * √(I.U i)))) (GaussianFoundations.Flag.const (b * √(I.U i))) :=
    InCap.mono (a := 0) (b := 0) ⟨by simp, by simp⟩ (by linarith) p
  have d := dist_sq_cap c z
  have u := len_mono (FiniteCoverTheory.Flags.InCap.sup c z).2
  have l := len_mono (FiniteCoverTheory.Flags.InCap.inf c z).1
  simp only [GaussianFoundations.Flag.mean_const, System.rate_eq] at u l
  rw [d1_eq_sub] at d
  have : dist (clip (y i) (-(b * √(I.U i))) (b * √(I.U i))) 0 ≤ 2 * (b * √(I.U i)) :=
    (abs_le_of_sq_le_sq' (by nlinarith) (by positivity)).2
  have t := dist_triangle (y i) (clip (y i) (-(b * √(I.U i))) (b * √(I.U i))) 0
  simp -failIfUnchanged only [FiniteCoverTheory.Flags.norm_eq_dist]
  linarith

variable [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

theorem Normed.move (h : I.Normed y) (e : ∀ i, Ω i ≃ Ω' i) : I.Normed fun i => (S i).move (e i) (y i) := by
  simpa only [Normed, System.size_move] using h

theorem Normed.oplus [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)] :
    I.Normed y → I.Normed y' → I.Normed fun i => (S i).oplus (y i) (y' i)
  | ⟨a, h⟩, ⟨b, k⟩ => ⟨a + b, by
    filter_upwards [h, k] with i h k
    have := (S i).dist_oplus_le (y i) 0 (y' i) 0
    simp only [System.zero_oplus_zero, FiniteCoverTheory.Flags.norm_eq_dist] at *
    linarith⟩

end Index

namespace Fibre
variable {I : Index} {S : I → System} {φ : Fibre I S} {Ω Ω' : I → Type}

def Close (φ : Fibre I S) (u v : ∀ c i, (φ.R c i).Flag (Ω i)) : Prop :=
  ∀ ε > 0, ∀ᶠ c in 𝓝[>] 0, ∀ᶠ i in I.𝒰, dist (u c i) (v c i) ≤ ε * √(I.U i)

theorem Close.of_le {Ω'' : I → Type} {u v : ∀ c i, (φ.R c i).Flag (Ω i)} {u' v' : ∀ c i, (φ.R c i).Flag (Ω' i)}
    {a b : ∀ c i, (φ.R c i).Flag (Ω'' i)} (h : φ.Close u v) (h' : φ.Close u' v')
    (le : ∀ c i, dist (a c i) (b c i) ≤ dist (u c i) (v c i) + dist (u' c i) (v' c i)) : φ.Close a b := fun ε hε => by
  filter_upwards [h (ε / 2) (half_pos hε), h' (ε / 2) (half_pos hε)] with c h h'
  filter_upwards [h, h'] with i h h'
  linarith [le c i]

variable {y z w y₁ z₁ w₁ : ∀ i, (S i).Flag (Ω i)} {y' z' : ∀ i, (S i).Flag (Ω' i)}

theorem Same.of_eq (h : ∀ᶠ i in I.𝒰, y i = z i) : φ.Same y z := fun ε hε => .of_forall fun c =>
  h.mono fun i h => by rw [h, dist_self]; positivity

theorem Same.refl (y : ∀ i, (S i).Flag (Ω i)) : φ.Same y y := .of_eq (.of_forall fun _ => rfl)

theorem Same.symm (h : φ.Same y z) : φ.Same z y := by simpa only [Same, dist_comm] using h

theorem Same.trans (h : φ.Same y z) (k : φ.Same z w) : φ.Same y w :=
  Close.of_le (φ := φ) h k fun _ _ => dist_triangle ..

theorem IsSum.symm (h : φ.IsSum y z w) : φ.IsSum z y w := by simpa only [IsSum, FiniteCoverTheory.Flags.coneAdd_comm₂] using h

theorem IsSum.same (h : φ.IsSum y z w) (k : φ.IsSum y z w₁) : φ.Same w w₁ :=
  Close.of_le (φ := φ) h k fun _ _ => dist_triangle_left ..

theorem IsSum.congr (h : φ.IsSum y z w) (ey : φ.Same y y₁) (ez : φ.Same z z₁) (ew : φ.Same w w₁) :
    φ.IsSum y₁ z₁ w₁ :=
  Close.of_le (φ := φ) (Close.of_le (φ := φ) (Close.of_le (φ := φ) ey ez fun _ _ => dist_coneAdd_le₂ ..) h
    fun _ _ => dist_triangle_left ..) ew fun _ _ => dist_triangle ..

variable [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

theorem Same.of_dist (h : ∀ ε > 0, ∀ᶠ i in I.𝒰, dist (y i) (z i) ≤ ε * √(I.U i)) : φ.Same y z :=
  fun ε hε => .of_forall fun c => (h ε hε).mono fun i h => ((φ.red c i).dist_flag_le ..).trans h

theorem Same.move (h : φ.Same y z) (e : ∀ i, Ω i ≃ Ω' i) :
    φ.Same (fun i => (S i).move (e i) (y i)) fun i => (S i).move (e i) (z i) := by
  simpa only [Same, System.Hom.flag_move, System.dist_move] using h

theorem Close.smul {u v : ∀ c i, (φ.R c i).Flag (Ω i)} (h : φ.Close u v) (t : ℝ) :
    φ.Close (fun c i => ((t : ℝ) • u c i)) fun c i => ((t : ℝ) • v c i) := fun ε hε => by
  rcases le_or_gt t 0 with ht | ht
  · exact .of_forall fun c => .of_forall fun i => by simp only [dil_nonpos ht, dist_self]; positivity
  · exact (h (ε / t) (by positivity)).mono fun c h => h.mono fun i h => by
      rw [dist_dil ht.le]; exact (mul_le_mul_of_nonneg_left h ht.le).trans_eq (by field_simp)

theorem Same.smul (h : φ.Same y z) (t : ℝ) : φ.Same (fun i => ((t : ℝ) • y i)) fun i => ((t : ℝ) • z i) := by
  simpa only [Same, Close, System.Hom.flag_dil] using Close.smul (φ := φ) h t

theorem Same.oplus [∀ i, Finite (Ω' i)] [∀ i, Nonempty (Ω' i)] (h : φ.Same y z) (h' : φ.Same y' z') :
    φ.Same (fun i => (S i).oplus (y i) (y' i)) fun i => (S i).oplus (z i) (z' i) :=
  Close.of_le (φ := φ) h h' fun c i => by
    simpa only [System.Hom.flag_oplus _ _ _ (φ.base i)] using System.dist_oplus_le ..

theorem IsSum.smul (h : φ.IsSum y z w) (t : ℝ) :
    φ.IsSum (fun i => ((t : ℝ) • y i)) (fun i => ((t : ℝ) • z i)) fun i => ((t : ℝ) • w i) := by
  simpa only [IsSum, Close, System.Hom.flag_dil, flag_smul_add] using Close.smul (φ := φ) h t

theorem IsSum.move (h : φ.IsSum y z w) (e : ∀ i, Ω i ≃ Ω' i) :
    φ.IsSum (fun i => (S i).move (e i) (y i)) (fun i => (S i).move (e i) (z i)) fun i => (S i).move (e i) (w i) := by
  simpa only [IsSum, System.Hom.flag_move, ← System.move_add₃, System.dist_move] using h

theorem dist_red_mono (φ : Fibre I S) {c c' : ℝ} (hc : 0 < c) (le : c ≤ c') (i : I) (y z : (S i).Flag (Ω i)) :
    dist ((φ.red c i).flag y) ((φ.red c i).flag z) ≤ dist ((φ.red c' i).flag y) ((φ.red c' i).flag z) := by
  have key (X Y : (S i).L (Ω i)) :
      GaussianFoundations.exc ((φ.red c i).sub X) ((φ.red c i).sub Y) ≤ GaussianFoundations.exc ((φ.red c' i).sub X) ((φ.red c' i).sub Y) := by
    simp only [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, System.Hom.len_sub]
    exact sub_le_sub_left (φ.antitone i X Y hc (hc.trans_le le) le) _
  apply ShtukaTheory.State.dist_le_of_gap <;> intro s t <;> simp only [System.Hom.cut_flag] <;> exact key _ _

theorem pair_red_anti (φ : Fibre I S) {c c' : ℝ} (hc : 0 < c) (le : c ≤ c') (i : I) (y z : (S i).Flag (Ω i)) :
    GaussianFoundations.Flag.pair ((φ.red c' i).flag y) ((φ.red c' i).flag z) ≤ GaussianFoundations.Flag.pair ((φ.red c i).flag y) ((φ.red c i).flag z) := by
  simp only [FiniteCoverTheory.Flags.pair_eq, System.Hom.size_flag]
  have := φ.dist_red_mono hc le i y z
  gcongr

theorem bound_pair (φ : Fibre I S) (h : I.Normed y) (k : I.Normed z) :
    ∃ C, ∀ c, ∀ᶠ i in I.𝒰, |GaussianFoundations.Flag.pair ((φ.red c i).flag (y i)) ((φ.red c i).flag (z i)) / I.U i| ≤ C :=
  (h.mul_le k).imp fun _ h c => h.mono fun i h => by
    rw [abs_div, abs_of_pos (I.U_pos i), div_le_iff₀ (I.U_pos i)]
    exact (GaussianFoundations.Flag.abs_pair_le ..).trans (by simpa using h)

theorem tendsto_pair (φ : Fibre I S) (h : I.Normed y) (k : I.Normed z) (c : ℝ) :
    Tendsto (fun i => GaussianFoundations.Flag.pair ((φ.red c i).flag (y i)) ((φ.red c i).flag (z i)) / I.U i) I.𝒰
      (𝓝 (I.lim fun i => GaussianFoundations.Flag.pair ((φ.red c i).flag (y i)) ((φ.red c i).flag (z i)) / I.U i)) :=
  Index.Bounded.tendsto ((φ.bound_pair h k).imp fun _ h => h c)

theorem tendsto_pairing (φ : Fibre I S) (h : I.Normed y) (k : I.Normed z) :
    Tendsto (fun c => I.lim fun i => GaussianFoundations.Flag.pair ((φ.red c i).flag (y i)) ((φ.red c i).flag (z i)) / I.U i) (𝓝[>] 0)
      (𝓝 (φ.pairing y z)) := by
  refine tendsto_nhds_limUnder ⟨_, AntitoneOn.tendsto_nhdsGT (fun c hc c' _ le => ?_) ?_⟩
  · exact le_of_tendsto_of_tendsto' (φ.tendsto_pair h k c') (φ.tendsto_pair h k c) fun i =>
      div_le_div_of_nonneg_right (φ.pair_red_anti hc le ..) (I.U_nonneg i)
  · obtain ⟨C, hC⟩ := φ.bound_pair h k
    exact ⟨C, Set.forall_mem_image.2 fun c _ =>
      le_of_tendsto (φ.tendsto_pair h k c) ((hC c).mono fun _ h => (le_abs_self _).trans h)⟩

theorem tendsto_curry (φ : Fibre I S) (h : I.Normed y) (k : I.Normed z) :
    Tendsto (fun j : ℝ × I => GaussianFoundations.Flag.pair ((φ.red j.1 j.2).flag (y j.2)) ((φ.red j.1 j.2).flag (z j.2)) / I.U j.2)
      ((𝓝[>] 0).curry I.𝒰) (𝓝 (φ.pairing y z)) :=
  tendsto_nhds.2 fun _ o m => ((φ.tendsto_pairing h k).eventually (o.mem_nhds m)).mono fun c m =>
    (φ.tendsto_pair h k c).eventually (o.mem_nhds m)

theorem pairing_spec (φ : Fibre I S) (h : I.Normed y) (k : I.Normed z) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ c in 𝓝[>] 0, ∀ᶠ i in I.𝒰, |GaussianFoundations.Flag.pair ((φ.red c i).flag (y i)) ((φ.red c i).flag (z i)) / I.U i - φ.pairing y z| < ε :=
  Metric.tendsto_nhds.1 (φ.tendsto_curry h k) ε hε

theorem pairing_comm (φ : Fibre I S) (y z : ∀ i, (S i).Flag (Ω i)) : φ.pairing y z = φ.pairing z y := by
  simp only [pairing, GaussianFoundations.Flag.pair_comm]

theorem pairing_eq_lim {a : I → ℝ} (h : ∀ c i, GaussianFoundations.Flag.pair ((φ.red c i).flag (y i)) ((φ.red c i).flag (z i)) = a i) :
    φ.pairing y z = I.lim fun i => a i / I.U i := by
  simp only [pairing, h]
  exact tendsto_const_nhds.limUnder_eq

theorem pairing_self (φ : Fibre I S) (y : ∀ i, (S i).Flag (Ω i)) :
    φ.pairing y y = I.lim fun i => ‖y i‖ ^ 2 / I.U i := pairing_eq_lim (by simp)

@[simp] theorem pairing_zero_left (φ : Fibre I S) (y : ∀ i, (S i).Flag (Ω i)) : φ.pairing (fun _ => 0) y = 0 := by
  rw [pairing_eq_lim (a := fun _ => 0) (by simp)]; simp

@[simp] theorem pairing_zero_right (φ : Fibre I S) (y : ∀ i, (S i).Flag (Ω i)) : φ.pairing y (fun _ => 0) = 0 := by
  rw [pairing_comm, pairing_zero_left]

theorem pairing_move (φ : Fibre I S) (e : ∀ i, Ω i ≃ Ω' i) (y z : ∀ i, (S i).Flag (Ω i)) :
    φ.pairing (fun i => (S i).move (e i) (y i)) (fun i => (S i).move (e i) (z i)) = φ.pairing y z := by
  simp only [pairing, System.Hom.flag_move, System.pair_move]

theorem pairing_smul_left (h : I.Normed y) (k : I.Normed z) {t : ℝ} (ht : 0 ≤ t) :
    φ.pairing (fun i => ((t : ℝ) • y i)) z = t * φ.pairing y z := by
  refine Tendsto.limUnder_eq (((φ.tendsto_pairing h k).const_mul t).congr fun c => (Index.lim_eq ?_).symm)
  simpa only [System.Hom.flag_dil, GaussianFoundations.Flag.pair_smul_left _ _ ht, mul_div_assoc] using (φ.tendsto_pair h k c).const_mul t

theorem pairing_smul_right (h : I.Normed y) (k : I.Normed z) {t : ℝ} (ht : 0 ≤ t) :
    φ.pairing y (fun i => ((t : ℝ) • z i)) = t * φ.pairing y z := by
  rw [pairing_comm, pairing_smul_left k h ht, pairing_comm]

theorem lim_red_le_pairing (φ : Fibre I S) (h : I.Normed y) (k : I.Normed z) {c : ℝ} (hc : 0 < c) :
    (I.lim fun i => GaussianFoundations.Flag.pair ((φ.red c i).flag (y i)) ((φ.red c i).flag (z i)) / I.U i) ≤ φ.pairing y z :=
  ge_of_tendsto (φ.tendsto_pairing h k) <| mem_of_superset (Ioo_mem_nhdsGT hc) fun d hd =>
    le_of_tendsto_of_tendsto' (φ.tendsto_pair h k c) (φ.tendsto_pair h k d) fun i =>
      div_le_div_of_nonneg_right (φ.pair_red_anti hd.1 hd.2.le ..) (I.U_nonneg i)

theorem lim_le_pairing (φ : Fibre I S) (h : I.Normed y) (k : I.Normed z) :
    (I.lim fun i => GaussianFoundations.Flag.pair (y i) (z i) / I.U i) ≤ φ.pairing y z :=
  ge_of_tendsto' (φ.tendsto_pairing h k) fun c =>
    le_of_tendsto_of_tendsto' (h.bounded_pair k).tendsto (φ.tendsto_pair h k c) fun i =>
      div_le_div_of_nonneg_right ((φ.red c i).le_pair_flag ..) (I.U_nonneg i)

theorem same_iff_pairing (h : I.Normed y) (k : I.Normed z) :
    φ.Same y z ↔ φ.pairing y y + φ.pairing z z ≤ 2 * φ.pairing y z := by
  have T (c) := ((h.bounded_pair h).tendsto.add (k.bounded_pair k).tendsto).sub ((φ.tendsto_pair h k c).const_mul 2)
  have E (c i) : GaussianFoundations.Flag.pair (y i) (y i) / I.U i + GaussianFoundations.Flag.pair (z i) (z i) / I.U i -
      2 * (GaussianFoundations.Flag.pair ((φ.red c i).flag (y i)) ((φ.red c i).flag (z i)) / I.U i) =
      dist ((φ.red c i).flag (y i)) ((φ.red c i).flag (z i)) ^ 2 / I.U i := by
    rw [dist_sq_eq]; simp only [GaussianFoundations.Flag.pair_self, System.Hom.size_flag]; ring
  simp only [E] at T
  simp only [GaussianFoundations.Flag.pair_self, ← φ.pairing_self] at T
  have Q {d ε : ℝ} (i) (hd : 0 ≤ d) (hε : 0 < ε) : d ≤ ε * √(I.U i) ↔ d ^ 2 / I.U i ≤ ε ^ 2 := by
    rw [div_le_iff₀ (I.U_pos i), ← sq_le_sq₀ hd (by positivity), mul_pow, I.sq_sqrt]
  constructor
  · refine fun s => le_of_forall_pos_le_add fun ε hε => ge_of_tendsto (((φ.tendsto_pairing h k).const_mul 2).add_const ε) ?_
    filter_upwards [s √ε (by positivity)] with c s
    have := le_of_tendsto (T c) (s.mono fun i s => (Q i dist_nonneg (by positivity)).1 s)
    rw [Real.sq_sqrt hε.le] at this
    linarith
  · intro le ε hε
    filter_upwards [(φ.tendsto_pairing h k).eventually (lt_mem_nhds (sub_lt_self _ (show 0 < ε ^ 2 / 2 by positivity)))] with c hc
    exact ((T c).eventually (ge_mem_nhds (by linarith))).mono fun i s => (Q i dist_nonneg hε).2 s

theorem Same.normed (e : φ.Same y z) : I.Normed y → I.Normed z
  | ⟨C, h⟩ => ⟨C + 1, by
    obtain ⟨c, e⟩ := (e 1 one_pos).exists
    filter_upwards [h, e] with i h e
    have := abs_size_sub ((φ.red c i).flag (y i)) ((φ.red c i).flag (z i))
    simp only [System.Hom.size_flag, abs_le] at this
    linarith⟩

theorem Same.pairing_left (e : φ.Same y y₁) (h : I.Normed y) (k : I.Normed z) : φ.pairing y z = φ.pairing y₁ z := by
  have h₁ := e.normed h
  obtain ⟨C, hC⟩ := id k
  have (ε) (hε : ε > 0) : |φ.pairing y z - φ.pairing y₁ z| ≤ ε * C := by
    refine le_of_tendsto ((φ.tendsto_pairing h k).sub (φ.tendsto_pairing h₁ k)).abs ((e ε hε).mono fun c e =>
      le_of_tendsto ((φ.tendsto_pair h k c).sub (φ.tendsto_pair h₁ k c)).abs ?_)
    filter_upwards [e, hC] with i e hC
    rw [← sub_div, abs_div, abs_of_pos (I.U_pos i), div_le_iff₀ (I.U_pos i)]
    refine (abs_pair_sub_left ..).trans ((mul_le_mul e (by simpa using hC) (GaussianFoundations.Flag.norm_nonneg _) (by positivity)).trans_eq ?_)
    linear_combination ε * C * I.sq_sqrt i
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto (f := fun ε => ε * C) (x := 𝓝[>] 0) ?_ (eventually_nhdsWithin_of_forall this)))
  exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul_const C)

theorem pairing_congr (e : φ.Same y y₁) (e' : φ.Same z z₁) (h : I.Normed y) (k : I.Normed z) :
    φ.pairing y z = φ.pairing y₁ z₁ := by
  rw [e.pairing_left h k, pairing_comm, e'.pairing_left k (e.normed h), pairing_comm]

theorem isSum_add_of_pair (h : I.Normed y) (k : I.Normed z) (le : φ.pairing y z ≤ I.lim fun i => GaussianFoundations.Flag.pair (y i) (z i) / I.U i) :
    φ.IsSum y z fun i => (y i + z i) := fun ε hε => by
  have p : 0 < ε ^ 2 / 4 := by positivity
  filter_upwards [φ.pairing_spec h k p] with c a
  filter_upwards [a, (h.bounded_pair k).tendsto.eventually (lt_mem_nhds (sub_lt_self _ p))] with i a b
  rw [dist_comm, ← sq_le_sq₀ dist_nonneg (by positivity), mul_pow, I.sq_sqrt]
  refine ((φ.red c i).dist_flag_add_sq_le₂ ..).trans ?_
  rw [← div_le_iff₀ (I.U_pos i), mul_div_assoc, sub_div]
  linarith [(abs_lt.1 a).2]

theorem pairing_of_self (ex : ∀ i, (S i).Exact) (y z : ∀ i, (S i).Flag (Ω i)) :
    (Fibre.self I S ex).pairing y z = I.lim fun i => GaussianFoundations.Flag.pair (y i) (z i) / I.U i :=
  pairing_eq_lim fun _ _ => congrArg₂ GaussianFoundations.Flag.pair (FiniteCoverTheory.Flags.push_id _) (FiniteCoverTheory.Flags.push_id _)

theorem isSum_self (ex : ∀ i, (S i).Exact) (y z : ∀ i, (S i).Flag (Ω i)) :
    (Fibre.self I S ex).IsSum y z fun i => (y i + z i) := fun ε hε => .of_forall fun c => .of_forall fun i => by
  beta_reduce
  rw [((Fibre.self I S ex).red c i).flag_add₂ (y := y i) (z := z i) (congrArg₂ GaussianFoundations.Flag.pair (FiniteCoverTheory.Flags.push_id _) (FiniteCoverTheory.Flags.push_id _)), dist_self]
  positivity

variable {X X' : I → Type} [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (X' i)]
  {Y Z : ∀ i, (S i).Flag (X i)} {Y' Z' : ∀ i, (S i).Flag (X' i)} {f g : ∀ i, X i →+ X' i}

theorem State.normed (h : φ.State Y) : I.Normed Y := h.tame.normed

theorem Mor.of_eq (m : φ.Mor Y Y' f) (e : ∀ᶠ i in I.𝒰, f i = g i) : φ.Mor Y Y' g :=
  (Same.of_eq (e.mono fun i e => by rw [e])).trans m

theorem Mor.ext (m : φ.Mor Y Y' f) (e : ∀ i x, f i x = g i x) : φ.Mor Y Y' g :=
  m.of_eq (.of_forall fun i => AddMonoidHom.ext (e i))

variable [∀ i, Finite (X i)] [∀ i, Finite (X' i)]

theorem Mor.congr (m : φ.Mor Y Y' f) (e : φ.Same Y Z) (e' : φ.Same Y' Z') : φ.Mor Z Z' f :=
  ((e.oplus e').symm.move _).trans (Same.trans m (e.oplus e'))

theorem Mor.zero : φ.Mor Y Y' fun _ => 0 := Same.of_eq <| .of_forall fun i => by
  rw [show shear (0 : X i →+ X' i) = .refl _ by ext <;> simp, System.move_refl]

theorem Mor.add (m : φ.Mor Y Y' f) (m' : φ.Mor Y Y' g) : φ.Mor Y Y' fun i => f i + g i :=
  Same.trans (.of_eq <| .of_forall fun i => by
    rw [System.move_move]; congr 1; ext <;> simp [add_assoc]) ((Same.move m fun i => shear (g i)).trans m')

theorem Mor.neg (m : φ.Mor Y Y' f) : φ.Mor Y Y' fun i => -f i :=
  (Same.move m fun i => shear (-f i)).symm.trans <| .of_eq <| .of_forall fun i => by
    rw [System.move_move, show (shear (f i)).trans (shear (-f i)) = .refl _ by ext <;> simp, System.move_refl]

theorem Mor.sub (m : φ.Mor Y Y' f) (m' : φ.Mor Y Y' g) : φ.Mor Y Y' fun i => f i - g i := by
  simpa only [sub_eq_add_neg] using m.add m'.neg

theorem Mor.finsetSum {ι : Type*} (s : Finset ι) {f : ι → ∀ i, X i →+ X' i} (m : ∀ k ∈ s, φ.Mor Y Y' (f k)) :
    φ.Mor Y Y' fun i => ∑ k ∈ s, f k i := by
  simpa only [Finset.sum_fn] using Finset.sum_induction f (φ.Mor Y Y') (fun _ _ => Mor.add) Mor.zero m

theorem Mor.smul (m : φ.Mor Y Y' f) (t : ℝ) : φ.Mor (fun i => ((t : ℝ) • Y i)) (fun i => ((t : ℝ) • Y' i)) f := by
  simpa only [Mor, ← System.move_dil, System.dil_oplus] using Same.smul m t

theorem mor_smul_iff {t : ℝ} (ht : 0 < t) : φ.Mor (fun i => ((t : ℝ) • Y i)) (fun i => ((t : ℝ) • Y' i)) f ↔ φ.Mor Y Y' f :=
  ⟨fun m => by simpa only [inv_dil_dil ht] using m.smul t⁻¹, (·.smul t)⟩

end Fibre
end ShtukaTheory
