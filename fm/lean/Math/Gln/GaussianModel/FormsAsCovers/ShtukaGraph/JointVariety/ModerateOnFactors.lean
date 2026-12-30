import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.AmbientSpace
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.JointVariety.MeasureRestriction
import Gln.GaussianModel.AllRanks.ModeratePlaces.BigUnits

noncomputable section
namespace FormsAsCovers.Graph.JointVariety
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology MeasureTheory Grand Grand.Volume Grand.Toric Grand.Place
open GaussianFoundations.Laurent (Op Products UltraPower OpField)
open QuaternionForms (Pt Entire consts Within)
open Grand.Variety (Consts)
open scoped Pointwise Grand.Volume GaussianFoundations.Laurent

variable {K F I E E₀ : Type} [OpField K] [OpField F] [Consts K F] [AddCommGroup E] [Module ℚ E] [AddCommGroup E₀] [Module ℚ E₀] [Countable I]
  {𝒰 : Ultrafilter I} {𝓒 : Counter K F 𝒰} {𝓜 : Monos E 𝓒} {m d : ℕ} {Y : Numbers E m} {Q : Val E → ℝ} {ε : ℝ}
  {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} {H : Count.Sizes k} {σ : Op Ω →ₒ F}

variable (𝓜 Q H σ) in
structure Holds : Prop where
  const : σ '' {a | k a.graph} = Set.range (Variety.emb K F)
  frac : ∀ ε > 0, ∃ δ > 0, ∀ (a : ℤ) (g : I → Op Ω), (∀ᶠ n in 𝒰, ∑ h ∈ H, tiltHt (2 ^ a) (h.emb (g n).graph) ≤ 2 ^ a * δ) →
    ∃ V, 1 ≤ V ∧ 𝓜.Below V ((2 : ℚ) ^ a • points Q) ∧ ∀ᶠ n in 𝒰, ∃ s ∈ sp K (V n), IsUnit s ∧ ∃ b ∈ sp K (V n), ‖σ (g n) * s - b‖ ≤ ε

variable (R : Room 𝓜 d Y Q)

def Room.lim (g : I → F) : R.L := Function.invFun R.j.hom (UltraPower.mk 𝒰 g)

namespace Holds
variable (hold : Holds 𝓜 Q H σ)
include hold

theorem exists_near (p : 0 < ε) : ∃ δ > 0, ∃ M > 0, ∀ g : I → Op Ω, ∀ s > 0, USize (listed H) 𝒰 (ulim 𝒰 fun n => (g n).graph) s δ →
    ∃ b, ‖UltraPower.map 𝒰 σ (UltraPower.mk 𝒰 g) - R.j.hom b‖ ≤ ε ∧ ∀ ρ > 0, ∀ μ, R.Moderate ρ μ → Place.height μ b ≤ .ofReal (ρ * M * s) := by
  obtain ⟨δ, d0, frac⟩ := hold.frac ε p
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt d0 (4 * H.card)
  refine ⟨η, η0, 2 * (2 / η), by positivity, fun g s s0 w => ?_⟩
  obtain ⟨a, lo, hi⟩ := exists_mem_Ico_zpow (x := 2 / η * s) (by positivity) one_lt_two
  have a0 := zpow_pos (two_pos (α := ℝ)) a
  replace hi : s ≤ 2 ^ a * η := by rw [zpow_add_one₀ two_ne_zero, div_mul_eq_mul_div, div_lt_iff₀ η0] at hi; linarith
  obtain ⟨V, o, below, h⟩ := frac a g <| by
    filter_upwards [eventually_all.2 fun h => w.eventually (fun _ => trivial) h (lt_min s0 η0)] with n w
    refine (Finset.sum_le_card_nsmul _ _ (s + min s η + 2 ^ a * (η + min s η)) fun h m =>
      (show listed H (H.equivFin ⟨h, m⟩) = h by simp [listed]) ▸ (w _).tiltHt_le a0.le).trans ?_
    nth_grw 1 [nsmul_eq_mul, min_le_left]
    grw [min_le_right, hi, ← small]; linarith
  have ex (n) : ∃ s b, s ∈ sp K (V n) ∧ b ∈ sp K (V n) ∧ IsUnit s ∧
      ((∃ s ∈ sp K (V n), IsUnit s ∧ ∃ b ∈ sp K (V n), ‖σ (g n) * s - b‖ ≤ ε) → ‖σ (g n) * s - b‖ ≤ ε) := by
    by_cases h : ∃ s ∈ sp K (V n), IsUnit s ∧ ∃ b ∈ sp K (V n), ‖σ (g n) * s - b‖ ≤ ε
    · exact let ⟨s, m, u, b, i, l⟩ := h; ⟨s, b, m, i, u, fun _ => l⟩
    · exact ⟨1, 0, Submodule.subset_span (Finset.one_subset.1 (o n)), zero_mem _, isUnit_one, (absurd · h)⟩
  choose t b mt mb unit near using ex
  obtain ⟨t', et, st⟩ := R.exists_sec (by positivity) (below.of_mem mt)
  obtain ⟨b', eb, sb⟩ := R.exists_sec (by positivity) (below.of_mem mb)
  have u := (QuaternionForms.SubAux.isUnit_map R.j.hom).1 (et ▸ (Pi.isUnit_iff.2 unit).map _)
  refine ⟨b' * Ring.inverse t', ?_, fun ρ r μ mod => (mod.height_le (by positivity) sb st u).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  · rw [← Laurent.rank_mul_unit (u.map R.j.hom), sub_mul, ← map_mul R.j.hom, Ring.inverse_mul_cancel_right _ _ u, et, eb, UltraPower.map_mk, ← map_mul, ← map_sub]
    exact le_of_tendsto (UltraPower.tendsto_rank ..) (h.mono near)
  push_cast; grw [lo]; linarith

variable [Exact k] [Unbounded (𝒰 : Filter I)] {φ : Count.Scaling k} {u : E₀ → I → InvertibleMatrixClass Ω}

theorem exists_orders (U : IsUnits φ H 𝒰 u) : letI op (a : I → Auto Ω) := fun n => σ (ofMap (a n).1)
    (∀ {ψ a}, U.Agrees ψ a → UltraPower.mk 𝒰 (op a) = R.j.hom (R.lim (op a))) ∧ ∃ M > 0, ∀ ρ > 0, ∀ μ [IsProbabilityMeasure μ], R.Moderate ρ μ →
      (∀ a s, (∀ h ∈ H, h.matrixSizes.Within 𝒰 (fun n => matrixClass (a n)) s) → Place.height μ (R.lim (op a)) ≤ .ofReal (ρ * (M * s))) ∧
      ∃ (S : ModeratePlaces (listed H) 𝒰) (f : _ → S.Index), Tendsto f (ae μ) (ae S.μ) ∧
        ∀ {ψ a}, U.Agrees ψ a → ∀ᵐ y ∂μ, Within (S.order (u ψ) (f y)) (S.order (u ψ) (f y)) (special y (R.lim (op a))) := by
  have r := Exact.rich k
  have sw : k.Swaps ⊤ := fun g R c f _ _ X _ ε p =>
    let ⟨_, m, u, l, e⟩ := Exact.exchanges (k := k) {⟨X⟩} (by simp) (by simp) g R c f
    ⟨_, m, Op.lies_iff.1 l, Op.isPacking_graph.2 u, (dist_eq_zero.2 (e _ rfl)).trans_lt p⟩
  obtain ⟨O⟩ := nonempty_operators (B := bounded (listed H) 𝒰) r sw (le_bounded le_top) bounded_le
  obtain ⟨j, same⟩ := exists_inPower (K := Op k.lin) O r fun _ => (const_iff k).1
  choose! δ d0 M M0 near using fun ε => hold.exists_near (ε := ε) R
  replace near (ε) (p : 0 < ε) (a s) (s0 : 0 < s) (w : USize (listed H) 𝒰 (O.map a).graph s (δ ε)) :
      ∃ b, ‖UltraPower.map 𝒰 σ (j.hom a) - R.j.hom b‖ ≤ ε ∧ ∀ ρ > 0, ∀ μ, R.Moderate ρ μ → Place.height μ b ≤ .ofReal (ρ * M ε * s) :=
    let ⟨g, e⟩ := UltraPower.mk_surjective 𝒰 (j.hom a); e ▸ near ε p g s s0 (same.1 e ▸ w)
  obtain ⟨ι, eq⟩ := exists_lift ((UltraPower.map 𝒰 σ).comp j.hom) R.j.hom fun a =>
    R.j.hom.isometry.isClosedEmbedding.isClosed_range.closure_subset <| Metric.mem_closure_iff.2 fun ε p => by
      obtain ⟨s, w⟩ := O.mem a _ (d0 _ (half_pos p))
      obtain ⟨b, l, -⟩ := near _ (half_pos p) a (max s 1) (by simp) (w.mono (by simp) le_rfl)
      exact ⟨_, ⟨b, rfl⟩, ((dist_eq_norm ..).trans_le l).trans_lt (half_lt_self p)⟩
  replace eq (a) : R.j.hom (ι a) = UltraPower.map 𝒰 σ (j.hom a) := eq a
  have inj := R.j.hom.isometry.injective
  have const : ι '' consts O.L = consts R.L := by
    refine (Set.image_subset_iff.2 fun a m => ?_).antisymm fun c m => ?_
    · obtain ⟨x, e⟩ := j.const m
      choose y h using fun n => hold.const.le ⟨_, (const_iff k).2 ⟨x n, rfl⟩, rfl⟩
      obtain ⟨c, m, q⟩ := R.const y
      exact Set.mem_of_eq_of_mem (x := ι a) (inj (by rw [q, eq, ← e, UltraPower.map_mk]; exact congrArg _ (funext h).symm)) m
    obtain ⟨x, e⟩ := R.j.const m
    choose y m h using fun n => hold.const.ge ⟨x n, rfl⟩
    have g : (ultralimitMap 𝒰 fun n => mapOf (y n)).graph = ulim 𝒰 fun n => (y n).graph := by rw [← ultralimit_graph]; simp only [graph_mapOf]
    have m : k.upow 𝒰 (ultralimitMap 𝒰 fun n => mapOf (y n)).graph := g ▸ SubField.uprod_ultralimit (.of_forall m)
    obtain ⟨a, q⟩ := O.exists_map (le_bounded le_top m)
    exact ⟨a, O.const.2 (q ▸ m), inj (by rw [eq, ← same.2 (q ▸ g.symm), ← e, UltraPower.map_mk]; exact congrArg _ (funext h))⟩
  have lift {a : I → Auto Ω} (m : bounded (listed H) 𝒰 (ultralimitAuto 𝒰 a).graph) : ∃ b, O.map b = ultralimitAuto 𝒰 a ∧
      (UltraPower.mk 𝒰 fun n => σ (ofMap (a n).1)) = R.j.hom (ι b) ∧ (R.lim fun n => σ (ofMap (a n).1)) = ι b := (O.exists_map m).imp fun b e =>
    have : (UltraPower.mk 𝒰 fun n => σ (ofMap (a n).1)) = R.j.hom (ι b) := by
      rw [eq, ← (same (c := fun n => ofMap (a n).1)).2 (by rw [e, graph_ultralimitAuto]; simp only [graph_ofMap]), UltraPower.map_mk]
    ⟨e, this, by rw [Room.lim, this, Function.leftInverse_invFun inj]⟩
  have scalar (ψ) : IsBoundedSelfAgreeing (listed H) 𝒰 (u ψ) := by
    choose s w using fun h => U.bounded (listed_mem h) ψ
    exact ⟨fun _ => InvertibleMatrixClass.over_top, (Finite.exists_le s).imp fun _ l h => (w h).mono (l h), fun h => by simpa using U.agrees_rep ψ _ (listed_mem h)⟩
  have bd {ψ a} (h : U.Agrees ψ a) := lift ((scalar ψ).of_agree (fun _ => InvertibleMatrixClass.over_top) fun j => h _ (listed_mem j)).bounded
  refine ⟨fun h => let ⟨_, _, e, q⟩ := bd h; e.trans (congrArg _ q.symm), 2 * M (1 / 4), mul_pos two_pos (M0 _ (by simp)), fun ρ p μ _ mod => ?_⟩
  obtain ⟨mean, S, f, t, w⟩ := exists_moderate O ι const le_top r.packings sw μ mod.ae_finite (δ := δ) (M := (ρ * M ·))
    (fun ε e => ⟨d0 ε e, mul_pos p (M0 ε e)⟩) fun ε e a s s0 w => (near ε e a s s0 w).imp fun b h =>
      ⟨by rw [← R.j.hom.rank_map, map_sub, eq]; exact h.1, h.2 ρ p μ mod⟩
  refine ⟨fun a s h => ?_, S, f, t, fun {ψ a} h => ?_⟩
  · have z := USize.of_within (h := listed H) (fun _ => trivial) fun j => h _ (listed_mem j)
    obtain ⟨b, e, -, q⟩ := lift z.bounded
    exact q ▸ (mean b s (e ▸ z)).trans_eq (by congr 1; ring)
  obtain ⟨b, e, -, q⟩ := bd h
  exact (t.eventually (S.ae_within (scalar ψ) (fun _ => trivial) fun j => h _ (listed_mem j))).mono fun y h => q ▸ w y b _ (e ▸ h)

end Holds
end FormsAsCovers.Graph.JointVariety
