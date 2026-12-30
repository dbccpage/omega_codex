import Gln.GaussianModel.RankTwo.Leaf.Columns.BlockChangeOfBasis
import Gln.GaussianModel.RankTwo.Congruence.Rows.CellSums
import Gln.GaussianModel.RankTwo.Congruence.Counting.LatticeBlockProduct

noncomputable section
namespace RankTwoForms.Congruence.Count
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology MeasureTheory Leaf Leaf.Column Rows
open Lattices hiding move Lat
variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Leaf.Line τ F} {𝓛 : Leaf 𝒜} {T : Setting K 𝓛} {X V : Marked 𝓛}
  {r v b n C η : ℝ} {s d o ν : G → ℝ}

theorem hasRank_tube (h : T.Sized X r ν) : (sampledSystem₂ ⊤ (T.V.tube X)).HasRank (tubes T.𝒰 (T.S.point T.ρ)) r := by
  rw [Samp.hasRank_iff, ← h.rank, Weight.prod_apply]
  refine Weight.congr _ fun g => ultrafilterLimitMean_eq (((Tendsto.mono_left ?_ (T.generic _)).sub_const r).abs)
  simpa using tendsto_tube T.V X 1 g

theorem hasRank_rebased {I} [HasLim I] (h : T.Rebased I v b) : (sampledSystem₂ ⊤ I).HasRank (tubes T.𝒰 (T.S.point T.ρ)) v := by
  obtain ⟨_, Φ, ⟨X, σ, _, x, -, -, rfl⟩, iso, e, -⟩ := h.exists_iso
  exact (hasRank_tube x).congr ((Samp.iso_sampled_relImage iso I).rank_eq.trans (funext fun z => by simp [e, exc]))

theorem types_diag {M} (h : T.Types X r M s d n C η) : T.Types X r (fun _ => M false) (fun _ => 0) (fun _ => 0) n C η := by
  obtain ⟨⟨n, o, t, x, -, m, l⟩, k, a, b⟩ := h
  exact ⟨⟨n, o, t, x, by simpa, m, l⟩, k, fun g => by simpa using (abs_nonneg _).trans (a g), fun g => by simpa [avg] using (abs_nonneg _).trans (b g)⟩

variable (h : T.Sized V v fun _ => b) (dj : Disjoint X.sites V.sites)
include h

theorem tubeLen_mul {P : Ultrafilter Pt} (l : (P : Filter Pt) ≤ Leaf.generic) (L L' : K.Mod Unit) (x : Lies V.sitesᶜ L := by sites)
    (y : Lies V.sitesᶜ L' := by sites) (w : L ≲ L' := by within) :
    tubeLen P (T.V.tube (X.mul V dj)) L L' = fun g => V.r g * tubeLen P (T.V.tube X) L L' g := funext fun g => by
  have e : rankAt (T.V.tube V) = V.r := by simpa using rankAt_tube T.V V 1
  simpa [e, twist_zero] using h.system.len_mul (S := V.sitesᶜ) (Λ := ball 0) l (fun z => On.compl (T.V.on_tube X z) dj.symm)
    (by simpa only [compl_compl] using T.V.on_tube V) (by simp) (.refl _) L L' g x y w

theorem tubeExp_mul {M : Bool → K.Mod Unit} (m : ∀ j, Lies V.sitesᶜ (M j)) (bd : ∀ j, M j ≲ ball 0) (k : ℝ) :
    (mean T.𝒰 fun g => |tubeExp (T.S.point T.ρ) (T.V.tube (X.mul V dj)) (M true ⊔ ball k) (M false ⊔ ball k) g / (r * v) -
      tubeExp (T.S.point T.ρ) (T.V.tube X) (M true ⊔ ball k) (M false ⊔ ball k) g / r|) = 0 := by
  have := m true; have := m false; have := bd true; have := bd false; have v0 := h.pos
  have b := (bdd_tubeExp (T.S.point T.ρ) (L := M true ⊔ ball k) (L' := M false ⊔ ball k) (T.V.tube X)).div_const (r * v)
  have e (g) : tubeExp (T.S.point T.ρ) (T.V.tube (X.mul V dj)) (M true ⊔ ball k) (M false ⊔ ball k) g =
      V.r g * tubeExp (T.S.point T.ρ) (T.V.tube X) (M true ⊔ ball k) (M false ⊔ ball k) g := by
    rw [tubeExp, tubeLen_mul h dj (T.generic _) _ _, tubeLen_mul h dj (T.generic _) _ _, tubeExp, mul_sub]
  have e' (x y : ℝ) : x * y / (r * v) - y / r = (x - v) * (y / (r * v)) := by field_simp
  simp only [e, e']
  obtain ⟨c, l⟩ := id b
  simpa using (mean T.𝒰).eq_of_tendsto ((tendsto_sub_nhds_zero_iff.2 h.tendsto).zero_mul_isBoundedUnder_le (isBoundedUnder_of ⟨c, l⟩)).abs
    (((tame_r V).bdd.sub (.const v)).mul b).abs

theorem typed_mul {M} (x : T.Sized X r ν) (tν : Tame ν) (t : T.Typed X r o η M) (m : Lies V.sitesᶜ M) : T.Typed (X.mul V dj) (r * v) o η M := by
  obtain ⟨bd, t, Y, n, n0, e, a, k, c⟩ := t
  have v0 := h.pos
  refine ⟨bd, t, Y, n, n0, e, ?_, k, ?_⟩
  · have eq (X : Marked 𝓛) := Setting.orderOf_tube (T := T) X 1 Y n
    have rk (X : Marked 𝓛) := rankAt_tube T.V X 1
    simp only [perm_one] at eq rk
    have b := (eq X ▸ (x.system' tν).tame_order Y n0).bdd
    have y : Lies V.sitesᶜ (lat (T.V.emb Y)) := by rw [e]; sites
    have mul (g) : T.order (X.mul V dj) Y n g = V.r g * T.order X Y n g := by
      have this (t : ℕ) := tubeLen_mul h dj (T.O.over t).generic _ (ball (n * t)) y
      simp only [← eq, Setting.orderOf, rk, this, mul_div_assoc, Weight.const_mul, Marked.mul_r]; ring
    obtain ⟨B, l⟩ := id b
    have := t.bdd; have := (tame_r V).bdd
    simp only [mul]
    refine (Weight.mono _ (g := fun g => v * max 0 (r * o g - T.order X Y n g) + |V.r g - v| * B) fun g => ?_).trans ?_
    · grw [← l g, ← abs_mul]
      exact max_le (by positivity) (by grw [← le_max_right, ← neg_le_abs]; linarith)
    · rw [Weight.map_add, Weight.const_mul, Weight.mul_const, h.rank]; linear_combination v * a
  · rw [Setting.length, tubeLen_mul h dj (T.generic _) _ _, h.mean_mul (bdd_tubeLen _ _)]; linear_combination v * c

theorem types_mul {M} (t : T.Types X r M s d n C η) (m : ∀ j, Lies V.sitesᶜ (M j)) (l : b ≤ 2) : T.Types (X.mul V dj) (r * v) M s d (n + b) (C + 2) η := by
  obtain ⟨⟨ν, o, t, x, m₁, m₂, k⟩, c, a, e⟩ := t
  exact ⟨⟨_, o, t.add (.const b), x.mul h dj, typed_mul h dj x t m₁ (m _), typed_mul h dj x t m₂ (m _), by simp; linarith⟩, by linarith,
    fun g => by linarith [a g], e⟩

end RankTwoForms.Congruence.Count
