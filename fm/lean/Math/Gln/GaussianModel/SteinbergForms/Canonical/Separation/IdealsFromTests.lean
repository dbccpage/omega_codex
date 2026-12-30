import Gln.GaussianModel.SteinbergForms.Canonical.Separation.IndependentCopies
import Gln.GaussianModel.SteinbergForms.Canonical.Separation.ToricFrames

noncomputable section
namespace SteinbergForms.Canonical.Labels
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Filling PairedFactors FunctionFieldWithConstants
open SteinbergRankThree (Bop)
open Filling.Divisor (deg std)
open Cover (Framed)
open Cover.Lengths (Reads value)
open Cover.Points (toric above productValuationModule ray std_toric)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι] {𝓐 : FunctionFieldWithConstants K P} {w : Weight P} [w.IsMean] {S : Set P} {r δ : ℝ} {M : K.Mod ι}

theorem exists_ideal {Z A : P → K.Sub ι} [w.IsMeanExchangeable Z] {T} (c : Set.Countable T) (o : ∀ y, On T (Z y)) (a : 𝓐.Mem A) (i : M ≤ ball 0) (h : ∀ y, exc ⊤ (Z y) = r) (l : r ≤ 1) (p : 0 < δ)
    (near : ∀ y, dist (A y) (Z y) ≤ δ) : ∃ I : P → K.Mod Unit, 𝓐.Lat I ∧ (∀ y, I y ≤ ball 0 ∧ rk (lead 1 (I y)) ≤ r) ∧
      (w fun y => |dep 1 (I y) ⊥ - dep 1 M (sub (Z y))|) ≤ 2 * δ := by
  obtain ⟨W, j, -, rank, gen⟩ := exists_general w Z (M := ball 0) one_pos p c Set.countable_empty (by simp) o (by simp) le_rfl (h · |>.le)
  rw [frk_eq_rk_of_within_ball _ j.within] at rank
  obtain ⟨f, X, -, -, e, rfl, all⟩ := Canonical.exists_basis Unit j.within (by simpa using rank.trans l) Set.countable_empty (by simp)
  rw [← e] at rank
  refine ⟨fun y => f.submodulePreimage (ball 1 ⊔ (M ⊔ sub (A y))) ⊓ lat X, (((Lat.const _).sup ((Lat.const _).sup a.lat)).lat_preact f).inf (.const _),
    fun y => ⟨inf_le_right.trans (lat_le_ball _), by beta_reduce; grw [rk_lead_le, inf_le_right, span_lat, rank]⟩,
    (w.mono (g := fun y => dep 1 (ball 0) (f.act (lat X) ⊔ sub (Z y)) + δ) fun y => ?_).trans (by simp; linarith)⟩
  have s := dep_inf (θ := 1) (lat X) (f.submodulePreimage (ball 1 ⊔ (M ⊔ sub (A y)))) ⊥
  rw [inf_eq_right.2 (by simp), dep_sup_ball, ← dep_act (all ▸ j) (lat_le_ball _), (sup_eq_right (a := ball 1) (b := f.submodulePreimage _)).2 (act_le_iff.1 ((act_ball_le (all ▸ j) 1).trans le_sup_left)), inf_comm,
    dep_eq (lat_le_ball _), sup_bot_eq, len_lat_ball _ zero_le_one] at s
  have k (A B : K.Sub ι) : dep 1 (f.act (lat X)) (M ⊔ sub A) ≤ dep 1 (f.act (lat X)) (M ⊔ sub B) + exc B A := by
    have x := len_le_add_lost j (J := ball 1 ⊔ (M ⊔ sub A)) (J' := ball 1 ⊔ (M ⊔ sub (B ⊔ A))) (by gcongr; simp) (torsion le_rfl le_sup_left)
    simp only [← dep_eq j, ← dep_eq le_rfl] at x
    have u (A : K.Sub ι) := (dep_ball zero_le_one A).symm.trans (dep_split i i _)
    unfold exc at *; simp only [top_sup_eq] at u
    linarith [u A, u (B ⊔ A), dep_mono (θ := 1) (le_refl M) (sub.mono (le_sup_right (a := B) (b := A))),
      dep_mono (θ := 1) (le_refl (f.act (lat X))) (sup_le_sup_left (sub.mono (le_sup_left (a := B) (b := A))) M)]
  have u {M : K.Mod ι} (i : M ≤ ball 0) := (dep_ball zero_le_one (Z y)).symm.trans (dep_split i i _)
  rw [h] at u
  have v := (dep_mono (θ := 1) le_rfl (show f.act ⊥ ≤ sub (Z y) by simp)).trans (dep_image_le (all ▸ j) (lat_le_ball X))
  rw [dep_eq (lat_le_ball _), sup_bot_eq, len_lat_ball _ zero_le_one] at v
  have := near y; rw [dist_eq_excess_add_excess] at this
  rw [abs_le]; constructor <;> linarith [k (A y) (Z y), k (Z y) (A y), exc_nonneg (A y) (Z y), exc_nonneg (Z y) (A y), u i, u j, dep_split (θ := 1) j j (M ⊔ sub (Z y)),
    dep_mono (θ := 1) j (le_refl (M ⊔ sub (Z y))), dep_mono (θ := 1) (le_refl (ball 0)) (sup_le_sup_left (le_sup_right (a := M) (b := sub (Z y))) (f.act (lat X)))]

theorem separates_of_ratio (h : ∀ ε > 0, ∃ g ∈ Set.Ioc 0 1, ∀ η > 0, ∃ r ∈ Set.Ioc 0 1, ∃ I : P → K.Mod Unit, 𝓐.Lat I ∧ (∀ y, I y ≤ ball 0 ∧ rk (lead 1 (I y)) ≤ r) ∧
    ∃ (B : _) (e : P → ℝ), w.prob B ≤ ε ∧ 0 ≤ e ∧ Bdd e ∧ w e ≤ η * r ∧ ∀ y ∉ B, (y ∈ S → g * r ≤ dep 1 (I y) ⊥ + e y) ∧ (y ∉ S → dep 1 (I y) ⊥ ≤ e y)) :
    𝓐.Separates w S := separates_of fun ε p => by
  obtain ⟨g, ⟨g₀, g₁⟩, h⟩ := h _ (half_pos p)
  refine ⟨g / 8, by positivity, fun η q => ?_⟩
  obtain ⟨κ, z, s⟩ := IsLaw.spread (𝓐 := 𝓐) q
  obtain ⟨δ, δ₀, a, b⟩ := ((eventually_le_nhds (half_pos g₀)).and (eventually_le_nhds (show 0 < g / 8 * (κ * (g / 4)) by positivity))).exists_gt
  obtain ⟨r, ⟨r₀, r₁⟩, I, i, u, B, e, mass, pos, bdd, small, k⟩ := h (ε / 2 * δ) (by positivity)
  obtain ⟨f, l, s⟩ := s (g / 4 * r) ⟨by positivity, by nlinarith⟩ _ ⟨I, i, (u · |>.1), rfl⟩
  have := (w.prob_gt_le pos (mul_pos δ₀ r₀) bdd).trans ((div_le_iff₀ (c := δ * r) (a := ε / 2) (by positivity)).2 (by linarith))
  refine ⟨f, 1 - g / 4, l, le_trans (w.prob_mono (Set.compl_subset_comm.1 fun y m => ?_)) ((w.prob_union_le ..).trans ((add_le_add mass this).trans_eq (add_halves ε)))⟩
  simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at m
  refine ⟨fun c => (s ..).1 ?_, fun c => (s ..).2 (le_of_mul_le_mul_left ?_ g₀)⟩
  · nlinarith [(k y m.1).1 c, (dep_sub_dep (u y).1 (show 1 - g / 4 ≤ 1 by linarith)).2, dep_le_lead (u y).1 (show 0 ≤ 1 - g / 4 by linarith), (u y).2, rk_nonneg (lead (1 - g / 4) (I y))]
  nlinarith [(k y m.1).2 c, (dep_sub_dep (u y).1 (show 1 - g / 4 + g / 8 ≤ 1 by linarith)).1, dep_nonneg (1 - g / 4 + g / 8) (I y) ⊥]

end SteinbergForms.Canonical.Labels
