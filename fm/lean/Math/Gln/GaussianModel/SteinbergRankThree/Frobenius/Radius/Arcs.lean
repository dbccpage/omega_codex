import Gln.GaussianModel.SteinbergRankThree.Frobenius.Radius.GeneratingSubspaces
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.CellLists.Defs

namespace SteinbergRankThree.Frobenius.Radius
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Gauss
open scoped NNReal

variable {F : Lin} [Tensor F] {k : SubField F} {B : Fibre k} (τ : Shape F) (ζ : B.Pt) {c s e : ℝ} {N A : F.Sub Unit} {U : Sys F}

def through (c : ℝ) (O : Set (B.Test → ℝ)) (E : List B.Rat) : Set (B.Arc × ℝ≥0) :=
  {p | p.1.type ∈ O ∧ p.1.centre.type ∈ O ∧ ∃ y ∈ E, .ofReal (c * p.2) ≤ p.1.ord τ.a τ.A (y.x τ.C)}

noncomputable def arcs (c : ℝ) : Filter (Set (B.Arc × ℝ≥0)) :=
  (𝓝 ζ.type).smallSets.bind fun O => (successive (comap Fibre.Rat.type (𝓝 ζ.type)) τ.r).map (through τ c O)

theorem near_arcs (c O) (o : O ∈ 𝓝 ζ.type) : ∀ᶠ h in arcs τ ζ c, ∀ p ∈ h, p.1.type ∈ O ∧ p.1.centre.type ∈ O :=
  eventually_bind.2 ((eventually_smallSets_subset.2 o).mono fun _ l => eventually_map.2 (.of_forall fun _ _ m => ⟨l m.1, l m.2.1⟩))

variable {τ ζ}

theorem kills_iff (c0 : 0 < c) (s0 : 0 < s) (n : k N) (r : 0 < exc N A) :
    τ.Kills ζ N A τ.a s (e * exc N A) ↔ ∀ᶠ h in arcs τ ζ c, GeneratesAndVanishes ζ h (sys N A) (s * c) e := by
  have key {Y e₀ v} (f : Fits ζ N A Y e₀ v) (w : B.Arc) {θ} (p : 0 < θ) : v w θ ≤ e * θ ↔ excMod θ (w.j Y) (w.x (N ⊓ A)) ≤ e * exc N A := by
    rw [← mul_le_mul_iff_left₀ r, ← f.short, short_eq p.le, mul_comm e, mul_assoc, mul_le_mul_iff_right₀ p]
  have gen {Y e₀ v} (f : Fits ζ N A Y e₀ v) : e₀ ≤ e ↔ exc N A ≤ ζ.type (N ⊓ A, Y) + e * exc N A := by
    rw [Fibre.Pt.type, f.share]; constructor <;> intro <;> nlinarith
  simp only [arcs, eventually_bind, eventually_smallSets, eventually_map]
  refine exists_congr fun O => and_congr_right fun _ => ⟨fun h _ l => h.mono fun E ⟨Y, y, a, b⟩ => ?_, fun h => (h O le_rfl).mono fun E ⟨_, v, has, a, b⟩ => ?_⟩
  · obtain ⟨_, v, f⟩ := exists_fits ζ n r y
    refine ⟨_, v, ⟨_, _, _, rfl, f⟩, (gen f).2 a, fun ⟨w, o⟩ ⟨p, q, y, m, ord⟩ => ?_⟩
    obtain rfl | pos := eq_zero_or_pos o
    · simpa using Has.short_le ⟨_, _, _, rfl, f⟩ w le_rfl
    have pos : 0 < s * c * o := by positivity
    exact (key f w pos).2 (b y m w (l p) (l q) _ pos (by rw [mul_assoc, ENNReal.ofReal_mul s0.le]; gcongr))
  obtain ⟨Y, f⟩ := has.exists_fits
  refine ⟨Y, f.le, (gen f).1 a, fun y m w p q θ pos ord => (key f w pos).1 ?_⟩
  obtain ⟨o, rfl⟩ : ∃ o : ℝ≥0, s * c * o = θ := ⟨⟨θ / (s * c), by positivity⟩, mul_div_cancel₀ _ (by positivity)⟩
  rw [mul_assoc, ENNReal.ofReal_mul s0.le, ENNReal.mul_le_mul_iff_right (by simpa) (by simp)] at ord
  exact b (w, o) ⟨p, q, y, m, ord⟩

theorem packs_iff (c0 : 0 < c) (s0 : 0 < s) (u : U.Over k ⊤) :
    τ.Packs ζ U s ↔ ∀ e > 0, ∀ᶠ n : ℕ in atTop, ∀ᶠ h in arcs τ ζ c, GeneratesAndVanishes ζ h (U ^ n) (n * (c * s)) e := by
  refine forall₂_congr fun e _ => eventually_congr ((eventually_gt_atTop 0).mono fun n p => ?_)
  have key {N A} (q : sys N A = U ^ n) := let ⟨m, _, r⟩ := Sys.over_sys.1 (q ▸ u.pow n)
    (kills_iff c0 (by positivity) m r : τ.Kills ζ N A τ.a (n * s) (e * exc N A) ↔ ∀ᶠ h in arcs τ ζ c, GeneratesAndVanishes ζ h (sys N A) (n * s * c) e)
  rw [mul_comm c, ← mul_assoc]
  obtain ⟨N, A, q⟩ := (U ^ n).exists_rep
  exact ⟨fun ⟨_, _, q, h⟩ => q ▸ (key q).1 h, fun h => ⟨N, A, q, (key q).2 (q ▸ h)⟩⟩

end SteinbergRankThree.Frobenius.Radius
