import Gln.GaussianModel.RankTwo.Planes.Codes.IntegerDirections
import Gln.GaussianModel.RankTwo.Lattices.Mertens
import Gln.GaussianModel.RankTwo.Planes.Sheets.ScaledLattices
import Gln.GaussianModel.RankTwo.Planes.ColouredLattices.LevelStructure

noncomputable section
namespace RankTwoForms.Planes.Codes
open GaussianFoundations Maass Lattices Filter Topology
open GaussianFoundations.Motives (Qbar)
open Sheets (Tame)
variable {τ : Scale} {L : Lin} [World L] (W : AllFields τ L)

structure Count where
  val : Problem → L.Sub Unit
  count : Problem → ℝ
  defect : L.Div → Problem → ℝ
  C : ℝ
  sites : Set Site
  countable : sites.Countable
  on (P) : On sites (val P)
  rk_val (P) : rk (val P) = 1 / 2
  bdl (P : Problem) : Bdl (val P)
  abs_le (P) : |count P| ≤ C
  defect_mem {V} (P) : Modulus W V → defect V P ∈ Set.Icc 0 C
  ht_le {P l} : Tame P l → ht (val P) ≤ C * l
  sums {P l} : Tame P l → Sums W (defect · P) (C * l)
  congruent {V h P Q} : Modulus W V → Congruent W V h P Q → |count P + defect V P - (count Q + defect V Q)| ≤ C * h
  flat {V B e} {s w : Leg} {α} : Modulus W V → (s : ℝ) ≤ w → count (.on e B s w α) + defect V (.on e B s w α) = count (.on e B s w 0) + defect V (.on e B s w 0)
  dist_le {V h P Q} : Modulus W V → Congruent W V h P Q → distAt V (val P) (val Q) ^ 2 ≤ C * h + defect V P + defect V Q

def deep : Filter L.Div := atTop.comap ddeg ⊓ 𝓟 {V | Modulus W V}

theorem deep_modulus : ∀ᶠ V in deep W, Modulus W V := mem_inf_of_right (mem_principal_self _)

instance : (deep W).NeBot := Tendsto.neBot (x := atTop) (f := power W (Classical.arbitrary _)) <| tendsto_inf.2
  ⟨tendsto_comap_iff.2 (((tendsto_id.atTop_mul_const (log_prime_pos _)).atTop_div_const (Nat.cast_pos.2 classDeg_pos)).congr fun _ => divisorDegree_power.symm),
    tendsto_principal.2 ((eventually_gt_atTop 0).mono fun _ => modulus_power)⟩

variable {W} {P Q : Problem} {h : ℝ}

theorem tendsto_deep {e : L.Div → ℝ} {M} (h : ∀ V, Modulus W V → 0 ≤ e V ∧ ddeg V * e V ≤ M) : Tendsto e (deep W) (𝓝 0) :=
  squeeze_zero' ((deep_modulus W).mono fun V m => (h V m).1) ((deep_modulus W).mono fun V m => (le_div_iff₀' m.pos).2 (h V m).2)
    (tendsto_const_nhds.div_atTop (tendsto_inf_left tendsto_comap))

namespace Count
variable (Y : Count W)

theorem tendsto_defect (P) : Tendsto (Y.defect · P) (deep W) (𝓝 0) :=
  let ⟨l, s⟩ := Sheets.exists_tame P
  tendsto_deep (M := Y.C * l) fun V m => ⟨(Y.defect_mem P m).1, by simpa using Y.sums s {()} (fun _ => V) (by simpa) (by simp)⟩

theorem count_near (n : Near h P Q) : |Y.count P - Y.count Q| ≤ Y.C * h := by
  simpa using le_of_tendsto (((Y.tendsto_defect P).const_add _).sub ((Y.tendsto_defect Q).const_add _)).abs ((deep_modulus W).mono fun V m => Y.congruent m (.near n))

theorem exists_line {c} (l : Y.count P < c) : ∃ (B : G) (s w : Leg) (α : Qbar), (w : ℝ) ≤ s ∧ Y.count ⟨B, s, w, α⟩ < c := by
  have eq {P Q} (n : Near 0 P Q) : Y.count P = Y.count Q := by simpa [sub_eq_zero] using Y.count_near n
  obtain ⟨e, B, s, w, α, rfl⟩ : ∃ e B s w α, .on e B s w α = P := ⟨_, _, _, _, _, P.on_self⟩
  wlog o : (w : ℝ) ≤ s generalizing e B s w α
  · obtain ⟨V, d, m⟩ := (((Y.tendsto_defect (.on e B s w α)).eventually_lt_const (sub_pos.2 l)).and (deep_modulus W)).exists
    exact this (-e) (B * fricke) w s 0 (by rw [eq (.mirrorOn e)]; linarith [Y.flat (B := B) (e := e) (α := α) m (le_of_not_ge o), (Y.defect_mem (.on e B s w 0) m).1]) (le_of_not_ge o)
  wlog n : datum.emb (omegaMat e 0 0) - datum.emb (omegaMat e 1 0) * α ≠ 0 generalizing B α
  · obtain ⟨k, b⟩ := Finite.exists_le fun i => (Sheets.wide (-e) i).toNat
    have u := eq (.upper_on (B := B * (upper (auxAdele (algebraMap _ _ auxMu ^ k)))⁻¹) (α := α) o (algebraMap _ _ auxMu ^ k)
      (Sheets.ideal_wide _ ▸ Sheets.weaken (Sheets.mu_mem k) fun i => Int.toNat_le.1 (b i)))
    rw [inv_mul_cancel_right] at u
    refine this _ _ (u ▸ l) ?_
    have z : datum.emb (algebraMap _ AuxInt auxMu ^ k : AuxInt) ≠ 0 := by simp
    have d := congrArg (datum.emb.comp AuxInt.val.toRingHom) (det_eq (omegaMat e))
    simp at d; clear this; grind
  exact ⟨_, s, w, (datum.emb (omegaMat e 1 1) * α - datum.emb (omegaMat e 0 1)) / (datum.emb (omegaMat e 0 0) - datum.emb (omegaMat e 1 0) * α), o,
    (eq (.sheet o e (by grind))).trans_lt l⟩

theorem exists_ordinary {c B α} {s w : Leg} (o : (w : ℝ) ≤ s) (l : Y.count ⟨B, s, w, α⟩ < c) : ∃ B, Y.count ⟨B, s, w, 0⟩ ≤ c := by
  obtain ⟨h, z, k⟩ := exists_pos_mul_lt (sub_pos.2 l) Y.C
  have d := (Y.tendsto_defect ⟨B, s, w, α⟩).eventually_le_const (sub_pos.2 k)
  rcases eq_or_ne α 0 with rfl | n; · exact ⟨B, l.le⟩
  let K := IntermediateField.adjoin ℚ {α}
  have := IntermediateField.adjoin.finiteDimensional (show IsIntegral ℚ α from (AlgebraicClosure.isAlgebraic ℚ).isIntegral.isIntegral α)
  have := NumberField.of_module_finite ℚ K
  obtain ⟨M, d⟩ := eventually_atTop.1 (eventually_comap.1 (eventually_inf_principal.1 d))
  obtain ⟨V, B', m, g, c⟩ := exists_rational W B (algebraMap K Qbar) (α := IntermediateField.AdjoinSimple.gen ℚ α) (fun e => n congr($(e).1)) o z M
  have c : Congruent W V h ⟨B, s, w, α⟩ ⟨B', s, w, 0⟩ := c
  exact ⟨B', by linarith [(_root_.abs_le.1 (Y.congruent m c)).1, (Y.defect_mem ⟨B', s, w, 0⟩ m).1, d _ g V rfl m]⟩

theorem dist_sq_le {c} (l : ∀ V, Modulus W V → distAt V (Y.val P) (Y.val Q) ^ 2 ≤ c + Y.defect V P + Y.defect V Q) :
    dist (Y.val P) (Y.val Q) ^ 2 ≤ c := by
  have := tendsto_deep (W := W) fun V m => ⟨sub_nonneg.2 (distAt_le_dist m.toPosDiv _ _), distAt_liouville m.nonneg (Y.bdl P) (Y.bdl Q)⟩
  simpa using le_of_tendsto_of_tendsto ((this.const_sub (dist (Y.val P) (Y.val Q))).pow 2) (((Y.tendsto_defect P).const_add c).add
    (Y.tendsto_defect Q)) ((deep_modulus W).mono fun V m => by simpa using l V m)

def least : ℝ := ⨅ P, Y.count P

instance : Nonempty Problem := ⟨1, 1, 1, 0⟩

theorem least_le (P) : Y.least ≤ Y.count P := ciInf_le ⟨-Y.C, Set.forall_mem_range.2 fun P => neg_le_of_abs_le (Y.abs_le P)⟩ P

open Classical in
def rules : Rules W :=
  have C := (abs_nonneg _).trans (Y.abs_le ⟨1, 1, 1, 0⟩)
  have two := mul_le_mul_of_nonneg_left two_le_sizeConst C
  have up {h} (p : 0 ≤ h) : Y.C * h ≤ (Y.C * sizeConst + 1) * h := by nlinarith
  have up' {l} (p : 0 < sizeConst * l) : Y.C * (sizeConst * l) ≤ (Y.C * sizeConst + 1) * l := by linarith [pos_of_mul_pos_right p sizeConst_pos.le]
  { Y with
    ex P := Y.count P - Y.least
    defect V P := if Modulus W V then Y.defect V P else 0
    C := Y.C * sizeConst + 1
    one_le := by linarith
    ex_nonneg P := sub_nonneg.2 (Y.least_le P)
    ex_le P := by
      have : -Y.C ≤ Y.least := le_ciInf fun P => neg_le_of_abs_le (Y.abs_le P)
      linarith [le_of_abs_le (Y.abs_le P)]
    exists_ex_le ε e := by
      obtain ⟨P, l⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right Y.least e)
      obtain ⟨_, s, w, _, o, l⟩ := Y.exists_line l
      obtain ⟨B, l⟩ := Y.exists_ordinary o l
      exact ⟨B, s, w, by linarith⟩
    defect_nonneg V P := by split; exacts [(Y.defect_mem P ‹_›).1, le_rfl]
    defect_le V P := by split; exacts [by linarith [(Y.defect_mem P ‹_›).2], by linarith]
    ex_near n := by simpa using (Y.count_near n).trans (up n.nonneg)
    dist_near n := (Y.dist_sq_le fun _ m => Y.dist_le m (.near n)).trans (up n.nonneg)
    ht_bound s := (Y.ht_le (s.1.tame s.2)).trans (up' s.1.pos)
    sum_bound S V s m d := (Finset.sum_congr rfl fun j k => by rw [ite_eq_left (m j k)]).trans_le ((Y.sums (s.1.tame s.2) S V m d).trans (up' s.1.pos))
    ex_congruent m c := by simp only [ite_eq_left m]; convert (Y.congruent m c).trans (up c.nonneg) using 2; ring
    dist_congruent m c := by simp only [ite_eq_left m]; linarith [Y.dist_le m c, up c.nonneg] }

theorem rules_ex : Y.rules.ex P = Y.count P - Y.least := rfl
theorem rules_defect {V} (m : Modulus W V) : Y.rules.defect V P = Y.defect V P := ite_eq_left m

end Count
end RankTwoForms.Planes.Codes
