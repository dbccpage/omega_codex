import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Limit.RationalLineSpaces
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Factors.EdgeIdealBounds

noncomputable section

namespace SteinbergRankThree.Picard

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half Lam Filter Topology Set Function
open scoped NNRat NNReal

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {𝒰 : Ultrafilter ℕ} {Ω : Lin} [Tensor Ω] [Complete Ω] {P ι κ : Type}
  [MulAction 𝔾 P] {S : Surface Ω 𝔾 P} {v : S.Var} [Fintype ι] [Fintype κ] {B : ℕ} {r : ℕ+} {τ : RescaledFrameLimit K 𝒰 v}

abbrev edgeLine (e : κ → Edge ι) (t : κ → ℕ) (w : ι → ℕ) : admissible ι := ∑ j, t j • ⟨_, graph_mem (e j)⟩ + ∑ a, w a • ⟨_, canon_mem a⟩

def Loose (U : Set Gt) : Prop := ∃ V, IsOpen V ∧ closure U ⊆ V ∧ Sparse graphSpread V

theorem eventually_loose (g : Gt) : ∀ᶠ U in (𝓝 g).smallSets, Loose U := by
  obtain ⟨V, m, s⟩ := (eventually_sparse graphSpread).exists_mem_of_smallSets
  have : {u | g⁻¹ * u * 1 ∈ V} ∈ 𝓝 g := Continuous.tendsto' (f := (g⁻¹ * · * 1)) (by fun_prop) g 1 (by simp) m
  obtain ⟨N, n, c, l⟩ := exists_mem_nhds_isClosed_subset (interior_mem_nhds.2 this)
  exact (eventually_smallSets_subset.2 n).mono fun U u => ⟨_, isOpen_interior, (closure_minimal u c).trans l, (s.translate _ _).mono le_rfl interior_subset⟩

variable [DecidableEq ι]

theorem edgeLine_ω (e : κ → Edge ι) (t w g z) :
    (edgeLine e t w).1.ω g z = (∏ a, canon (z a) ^ degree (edgeLine e t w) a) * ∏ j, (e j).gap g z ^ t j := by
  let F (k : ι → ℕ) := ∏ a, canon (z a) ^ k a
  have add (k n : ι → ℕ) : F (k + n) = F k * F n := by simp [F, pow_add, Finset.prod_mul_distrib]
  have one (a : ι) (n) : F (Pi.single a n) = canon (z a) ^ n := by simp [F, Pi.single_apply]
  have sum {α : Type} [Fintype α] (t : α → ℕ) (k : α → ι → ℕ) : F (∑ j, t j • k j) = ∏ j, F (k j) ^ t j := by
    simp only [F, Finset.sum_apply, ← Finset.prod_pow_eq_pow_sum, Pi.smul_apply, smul_eq_mul, pow_mul', ← Finset.prod_pow]; exact Finset.prod_comm
  change _ = F _ * _
  simp only [map_add, map_sum, map_nsmul, degree_graph, degree_canon, add, sum, one]
  simp [Line.twist, mul_pow, Finset.prod_mul_distrib]; ring

theorem Roots.At.sub_congr {R : Roots K ι} (A : R.At) {ρ ρ' : σ → (ι → G) → (ι → Hs) → ℝ≥0} (k : ∀ᶠ i in σ.𝒰, ∀ g z, ρ i g z = ρ' i g z) : A.sub ρ = A.sub ρ' :=
  congrArg A.source.sub ((Forests.T_mono (k.mono fun _ k g z => (k g z).le)).antisymm (Forests.T_mono (k.mono fun _ k g z => (k g z).ge)))

theorem RescaledFrameLimit.Scales.term_edgeLine (𝒮 : τ.Scales ι B) {e : κ → Edge ι} {t w} (h : Inside B (edgeLine e t w) r) (s n) :
    letI A := 𝒮.term (edgeLine e t w) r s n
    A.line (τ.extra s n) (τ.step s r n) (edgeLine e t w) = A.source.sub (A.framings.ideal (Edge.weight e fun j => t j * τ.step s r n)) := by
  suffices k : ∀ᶠ i : σ in σ.𝒰, ∀ g z, spare (τ.extra s n) i g z * (edgeLine e t w).1.weight (τ.step s r n) i g z =
      (𝒮.term (edgeLine e t w) r s n).framings.metric i g z * Edge.weight e (fun j => t j * τ.step s r n) i g z from
    Roots.At.sub_congr _ k
  have p (a : ι) : ∀ᶠ i : σ in σ.𝒰, expo ((𝒮.term (edgeLine e t w) r s n).w a) i = expo (τ.extra s n a) i + degree (edgeLine e t w) a * expo (τ.step s r n) i :=
    ((scaledExponent_add (τ.extra_pos s n a).le (mul_nonneg (Nat.cast_nonneg (degree (edgeLine e t w) a)) (τ.step s r n).2.le)).and (eventually_exponent_nat_mul ..)).mono fun _ k => by
      rw [𝒮.w_eq h, k.1, k.2]
  filter_upwards [eventually_all.2 p, eventually_all.2 fun j => eventually_exponent_nat_mul (t j) (τ.step s r n)] with i a b g z
  rw [Line.weight, edgeLine_ω]
  simp only [DisjointFramings.metric, piWeight, metric, Edge.weight, b, a, pow_add, pow_mul, Finset.prod_mul_distrib, Finset.prod_pow, mul_pow, mul_assoc]

namespace RescaledFrameLimit.Lim

variable {T T' : ℕ → Frame K 𝔾 Lam.Point} {U U' : Frame Ω 𝔾 P}

theorem translate (h : τ.Lim T U) (g) : τ.Lim (fun n => (T n).translate g) (U.translate g) :=
  let ⟨m, _, h, e⟩ := h; ⟨fun n => translate_mem_frames (m n) g, _, h.translate g, e ▸ τ.hom.frame_translate (τ.mem_of_isLim m h) g⟩

theorem D_wide (h : τ.Lim T U) (h' : τ.Lim T' U') (d : Disjoint U.sites U'.sites) {ψ : Profile 𝔾} (w : τ.S₀.bound * ψ.peak ≤ U.width ⊓ U'.width) :
    τ.sub (fun n => (T n).D (T' n) (τ.t n • ψ)) = U.D U' ψ := by
  have n {H : HaarGroup} {V : Set H} (m : V ∈ 𝓝 1) : V ∈ 𝓝ˢ ((⊥ : Level H) : Set H) := (nhdsSet_singleton (x := (1 : H))).le m
  refine Generation.profile_induction (ψ := ψ) (p := fun ψ => τ.sub (fun n => (T n).D (T' n) (τ.t n • ψ)) = U.D U' ψ) (n τ.S₀.nhd_mem)
    (fun _ _ a b => ?_) (fun g φ _ s l => ?_) Level.bot_fixes
  · rw [Frame.D_sup d, ← a, ← b, ← sub_inf]; congr! 2 with n; rw [Divisor.scale_sup, Frame.D_sup (h.disjoint h' d n)]
  replace w := (mul_le_mul_of_nonneg_left (Divisor.peak_mono l) τ.S₀.bound_pos.le).trans w
  rw [Divisor.peak_translate, le_inf_iff] at w
  rw [← Frame.D_translate_right, ← h.D (h'.translate g) d s w.1 w.2]
  exact congrArg τ.sub (funext fun n => by rw [Divisor.scale_translate, Frame.D_translate_right])

end RescaledFrameLimit.Lim
end SteinbergRankThree.Picard
