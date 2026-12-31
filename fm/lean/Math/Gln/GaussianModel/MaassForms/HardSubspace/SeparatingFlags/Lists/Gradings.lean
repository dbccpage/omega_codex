import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Lists.GradedIdentification
import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Lists.SingleList
import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Flags.GradingByFiniteFlag
import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Flags.PauliOrbitCentre
import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.GradedStar

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Lists
open GaussianFoundations Scales Lin.Sub Real
open Copies (average nearest_average average_le average_repeats)
variable {L : Lin} [World L] {ι : Type} [Fintype ι] {w c ε : ℝ}

theorem close_iff {y z : SubspaceFlag₂ L ι} : Close y z w ↔ y ≤ z.shift w ∧ z ≤ y.shift w := by simp only [Close, Flag.le_def, Flag.shift_apply, forall_and]

theorem whole_le [Nonempty ι] (a : SubspaceFlag₂ L (ι × Unit)) (F : SubspaceFlag₂ L Unit) : whole a ≤ 2 * measureRootMeanSquare (gap a (F.map (repeats ι))) := by
  have : (F.map (repeats ι)).map (spread (.prodComm _ (ι × Unit))) = (F.map (repeats ι)).map (spread (.refl _)) := by
    ext; simp only [Flag.map_apply, mem_spread, Copies.repeats_apply, mem_right]; constructor <;> exact fun h r k => h (k, ()) r.1
  refine (rootMeanSquare_triangle _ ((F.map (repeats ι)).map (spread (.refl _))) _).trans_eq ?_
  rw [gap_spread, ← this, gap_spread, rootMeanSquare_comm _ a, two_mul]

open scoped BigOperators in
theorem le_pauli {B : Type} [Fintype B] [DecidableEq B] (two : ∀ x : L.M, x + x = 0 → x = 0) {T} {y : SubspaceFlag₂ L ((B → Bool) × Unit)} (h : IsFar T c y) :
    c / 2 ≤ (𝔼 g, y.d2 (y.map (Flags.pauli B Unit g)) ^ 2) / Nat.card ((B → Bool) × Unit) := by
  grw [h.far, displacement_eq, pow_le_pow_left₀ (a := whole y) (measureRootMeanSquare_nonneg _) (whole_le y (average y)) 2, ← Flags.Action.delta_sq_le, Flags.delta_pauli two,
    Copies.depth, rootMeanSquare_gap, mul_pow, div_pow, sq_sqrt (by positivity)]
  exact le_of_eq (by ring)

variable [DecidableEq ι] [Nonempty ι]

def single (p : ι × ι) : Mat ι ι := .of fun v k => if k = p.1 then v p.2 else 0

theorem close_average {y : SubspaceFlag₂ L ι} (h : ∀ p, Lowers (single p) y w) :
    Close (y.map (spread (.refl (ι × Unit)))) ((average (y.map (spread (.refl (ι × Unit))))).map (repeats ι)) (w + w) := by
  obtain ⟨F, k⟩ : ∃ F : SubspaceFlag₂ L Unit, Close (y.map (spread (.refl (ι × Unit)))) (F.map (repeats ι)) w := by
    refine ⟨(y.map (spread (.prodComm ι Unit))).map (fibre (Classical.arbitrary ι)), ?_⟩
    have := close_fibre (y := y.map (spread (.prodComm ι Unit))) (l := w) fun r s t v m => by simpa [single] using! fun u => h (r, s) t _ (mem_spread.1 m u)
    convert (this (Classical.arbitrary ι)).map (rename (.prodComm ..)) <;> ext <;> simp
  have a := Flag.le_def.1 (average_le (close_iff.1 k).1); have b := Flag.le_def.1 (average_le (close_iff.1 k).2)
  simp only [average_repeats, Flag.shift_apply] at a b
  exact fun t => sub_sub t w w ▸ ⟨(k t).1.trans ((repeats ι).mono (b _)), ((repeats ι).mono (a t)).trans (k _).2⟩

theorem exists_fits (swaps : (Neutral : Class L).HasSwaps) (r : Tests) {y : SubspaceFlag₂ L (Bits r.n)} (n : ∀ t, Neutral (y t)) (b : Bounded y) (c0 : 0 ≤ c)
    (far : c * √r.n ≤ exchangeDisplacement y .univ) (low : ∀ t, Lowers (r.g t) y (log (2 * (t.1 + 1)))) (units : ∀ p, Lowers (single p) y w) (p : 0 < ε) :
    ∃ z : SubspaceFlag₂ L (Bits r.n), (∀ t, Neutral (z t)) ∧ r.Fits (c / 2) (2 * w + 1) ε z := by
  have close := close_average units
  rw [← whole_eq, ← whole_spread (ρ := Unit)] at far
  obtain ⟨B, top, bot⟩ := b.map (spread (.refl (_ × Unit)))
  set a := y.map (spread (.refl (_ × Unit)))
  have na t : Neutral (a t) := Neutral.reindex (Neutral.left (n t))
  obtain ⟨h, h0, h1, small⟩ : ∃ h > 0, h ≤ 1 ∧ 2 * h * 2 ^ r.n ≤ ε := ⟨min 1 (ε / 2 / 2 ^ r.n), by positivity, min_le_left .., by grw [min_le_right]; field_simp; rfl⟩
  have scores : (average a).LawSupportedIn (.Icc (-B - (w + w)) (B + (w + w))) := by
    refine Flag.lawSupportedIn_Icc_iff.2 ⟨top_unique fun v _ => mem_right.1 (@(close (-B)).1 (v ∘ Prod.snd) (by simp [top])) default, fun t l => bot_unique fun v m => ?_⟩
    simpa [bot, funext_iff] using a.antitone (by linarith : B ≤ _) (@(close t).2 (v ∘ Prod.snd) (mem_right.2 fun _ => m))
  obtain ⟨m, round, k⟩ := Flags.exists_view (I := Unit) (fun _ => nearest_average a) scores (fun _ _ => ⟨_, rfl⟩) h0 fun _ => le_add_of_nonneg_right (by positivity)
  have nm : ∀ t, Neutral (m.M t) := round.isIn .id (Flag.isLat_class Neutral) (Copies.average_mem closed_neutral na)
  obtain ⟨R, nR, i⟩ := (Galois.SubField.Rich.of_hasSwaps (Integers.hasPackings le_rfl) swaps le_rfl).exists_graphIso (F' := (⊥ : L.Sub Unit)) (F := ⊤)
    (Neutral.pi fun _ => nm _) (Neutral.pi fun _ => nm _) Neutral.bot Neutral.top m.sub.lt.le le_top (m.rk_sub.trans (by simp))
  replace i : GraphIso R m.sub.bot m.sub.top ⊥ ⊤ := i
  have e := isEmb_down (ι := Bits r.n) i
  refine ⟨(m.grade a).map (down _ i), fun t => neutral_down i nR (Neutral.reindex (Neutral.pi fun _ => na _)), .map _ ?_, ?_, ?_, (down_surjective i).forall.2 fun Y => ?_,
    fun j t => down_le_comap i (m.grade_le_comap (fun t v k => by simpa [a] using fun u => low j t _ (mem_spread.1 k u)) t)⟩
  · have u := (close_iff.2 round.le).map (repeats (Bits r.n))
    have : Close a (m.M.map (repeats _)) (2 * w + 1) := fun t =>
      ⟨((close t).1.trans (u _).2).trans (Flag.antitone _ (by linarith)), ((u t).1.trans (close _).2).trans (a.antitone (by linarith))⟩
    have hi := Flag.le_def.1 (m.grade_le (close_iff.1 this).1); have lo := Flag.le_def.1 (m.grade_le (close_iff.1 this).2)
    exact Flag.lawSupportedIn_Icc_iff.2 ⟨by simpa [Flag.zero_apply] using lo 0, fun t l => by simpa [Flag.zero_apply, l.not_ge] using hi t⟩
  · have := pow_le_pow_left₀ (by positivity) (far.trans (whole_le a m.M)) 2
    rw [rootMeanSquare_gap, mul_pow, mul_pow, div_pow, ← m.norm_grade, sq_sqrt (by simp), sq_sqrt (by simp)] at this
    rw [e.norm]; simp at this; field_simp at this ⊢; exact this
  · rw [e.mean]; exact le_trans (by simpa) (k ()).1
  · rw [← down_pow, e.meanOn]; exact ((k ()).2 _ (Flags.repeated_part Y)).trans (by simpa)

end Maass.HardSubspace₂.SeparatingFlags₂.Lists
