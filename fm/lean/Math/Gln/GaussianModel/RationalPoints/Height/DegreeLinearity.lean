import Gln.GaussianModel.RationalPoints.Height.NearlyExactPoints
import Gln.GaussianModel.RationalPoints.Elliptic.LineBundles.Defs
import Gln.GaussianModel.Foundations.Slopes.Main

noncomputable section
namespace GaussianFoundations.Points
open Lin.Sub Filter Topology Herm
variable {k : Type} [Field k] [Ground k] {ι σ X : Type} {I : Type*} [Finite ι] [Fintype σ] [Variety k X] {L : Lin} [World L] [Module k L.M] [Scalars k L]

namespace Height

theorem exists_ht_le (E : X → Submodule k (ι → k)) : ∃ C : ℕ, ∀ (P : LPoint X L) [P.Full], P.In Bdl → ∀ c ≥ 0, ∀ B : ℝ,
    (∀ j, c * ht (P.lines j) ≤ B) → c * ht (P E) ≤ C * B := by
  have := Fintype.ofFinite (formula E).β
  refine ⟨Fintype.card (formula E).β, fun P _ h c hc B l => ?_⟩
  have b := h.lines
  have : ht (P E) ≤ ∑ b, ht (P.lines ((formula E).j b)) := by
    rw [P.eq_eval, Formula.eval, P.base_eq_top, ← ht_pi fun _ => b _]
    exact (ht_scalarMap_le _ (by in_class)).trans (by simpa using ht_kcomap_le _ (Bdl.pi fun _ => b _))
  grw [this, Finset.mul_sum]; simpa using Finset.sum_le_sum (s := .univ) fun b _ => l ((formula E).j b)

theorem rk_lines (P : LPoint (σ → M k) L) [P.Full] (j) : rk (P.lines j) = 1 := by
  classical
  obtain ⟨χ, h, a, b⟩ := Vect.exists_adds (X := σ → M k) (fun E => rk (P E)) fun f K E F a b c e e' => by
    rw [P.ker_eq f b a e', P.image f b c e, rk_kexact]
  have := h.map_L (Vect.ind fun A => a A ▸ sub_nonneg.2 (rk_mono (P.mono A.bot_bundle A.top_bundle A.le))) (-(2 • square (Pi.single j 1)))
  rw [← Vect.of_line, show (1 : Vect (σ → M k)) = .of (ι := Unit) fun _ => ⊤ by simp, b (.const _), b (Subbundle.line.comp _)] at this
  simpa [LPoint.lines] using this

theorem diag_eq_zero [DecidableEq σ] {χ : Herm σ → ℝ} (h : Determinantal χ) (z : ∀ t : Finset σ, χ (∑ j ∈ t, -(2 • square (Pi.single j 1))) = 0) (n : ℕ) :
    χ (n • 1) = 0 := by
  suffices ∀ s t : Finset σ, Disjoint s t → χ (∑ j ∈ s, n • square (Pi.single j 1) + ∑ j ∈ t, -(2 • square (Pi.single j 1))) = 0 by
    simpa [one_eq, Finset.smul_sum] using this .univ ∅
  intro s
  induction s using Finset.induction with
  | empty => simpa using z
  | insert j s hj ih =>
    intro t d; rw [Finset.disjoint_insert_left] at d
    have a := ih (insert j t) (by simp [hj, d.2])
    rw [Finset.sum_insert d.1, add_comm (-_), ← add_assoc, ← natCast_zsmul _ 2, ← neg_smul, h.add_zsmul, ih t d.2] at a
    rw [Finset.sum_insert hj, add_rotate, ← natCast_zsmul _ n, h.add_zsmul, ih t d.2]; simp_all

end Height

open GaussianFoundations.Points.Height in
theorem NearExact.exists_linear {P : I → LPoint (σ → M k) L} [∀ i, (P i).Full] {e c : I → ℝ} {𝒰 : Ultrafilter I} {B : ℝ} (h : NearExact P e)
    (ind : ∀ i, Pairwise fun j l => Indep ((P i).lines j) ((P i).lines l)) (hc : ∀ i, 0 ≤ c i) (z : Tendsto (fun i => c i * e i) 𝒰 (𝓝 0))
    (bd : ∀ᶠ i in 𝒰, ∀ j, c i * ht ((P i).lines j) ≤ B) : ∃ d : Herm σ →+ ℝ, ∀ (A : QuotientVectorBundle (σ → M k)) N, A.cls = .L k N →
      Tendsto (fun i => c i * (ht (P i A.bot) - ht (P i A.top))) 𝒰 (𝓝 (d N)) := by
  classical
  have ex (ι : Type) [Finite ι] (E : (σ → M k) → Submodule k (ι → k)) : ∃ x ≥ 0, Tendsto (fun i => c i * ht (P i E)) 𝒰 (𝓝 x) := by
    obtain ⟨C, hC⟩ := exists_ht_le (L := L) E
    obtain ⟨x, m, l⟩ := (isCompact_Icc (a := 0) (b := C * B)).ultrafilter_le_nhds' (𝒰.map fun i => c i * ht (P i E))
      (bd.mono fun i l => ⟨mul_nonneg (hc i) (ht_nonneg ((h.bdl i).mem E)), hC _ (h.bdl i) _ (hc i) B l⟩)
    exact ⟨x, m.1, l⟩
  choose x pos lim using ex
  obtain ⟨χ, adds, cls, of⟩ := Vect.exists_adds (fun E => -x _ E) fun f K E F a b d q q' => by
    have l := ((Asymptotics.isBigO_refl c _).mul (h.isBigO f b d q 𝒰)).trans_tendsto z
    simp only [loss, ← LPoint.ker_eq _ f b a q', ← LPoint.image _ f b d q, mul_sub] at l
    linarith [tendsto_nhds_unique l (((lim _ E).sub (lim _ K)).sub (lim _ F))]
  have cube (t : Finset σ) : ∃ (ι : Type) (_ : Finite ι) (E : (σ → M k) → Submodule k (ι → k)), Subbundle E ∧
      Vect.of E = .L k (∑ j ∈ t, -(2 • square (Pi.single j 1))) ∧
      ∀ i, rk (P i E) = 1 ∧ ht (P i E) = ∑ j ∈ t, ht ((P i).lines j) ∧ ∀ j ∉ t, Indep ((P i).lines j) (P i E) := by
    induction t using Finset.induction with
    | empty => exact ⟨Unit, inferInstance, fun _ => ⊤, by simp⟩
    | insert j t hj ih =>
      obtain ⟨ι, _, E, b, q, r⟩ := ih
      have a := Subbundle.lineOf (X := σ → M k) j
      refine ⟨_, inferInstance, _, a.tensor b, by rw [Vect.of_tensor a b, Finset.sum_insert hj, Vect.L_add, q, ← Vect.of_line]; simp, fun i => ?_⟩
      obtain ⟨r₁, r₂, r₃⟩ := r i
      rw [(P i).tensor_eq a b, rk_tens (r₃ j hj), ht_tens ((h.bdl i).mem _) ((h.bdl i).mem _) (r₃ j hj), r₁, r₂, rk_lines, Finset.sum_insert hj]
      refine ⟨by simp, by ring, fun l hl => ?_⟩
      rw [Finset.mem_insert, not_or] at hl
      exact Indep.symm ((Apart _).tens (ind i hl.1).symm (r₃ l hl.2).symm)
  let lin : Herm σ →+ ℝ := .mk' (fun N => ∑ j, (N j j).re * (x _ fun p => line (p j)) / 2) (by simp [add_mul, add_div, Finset.sum_add_distrib])
  have diag := diag_eq_zero (adds.determinantal.sub (.hom lin)) fun t => by
    obtain ⟨ι, _, E, b, q, r⟩ := cube t
    have l := lim _ E
    simp only [(r _).2.1, Finset.mul_sum] at l
    have v j : lin (square (Pi.single j 1)) = (x _ fun p => line (p j)) / 2 := (Fintype.sum_eq_single j (by simp +contextual)).trans (by simp)
    rw [← q, of b, tendsto_nhds_unique l (tendsto_finsetSum t fun j _ => lim _ _)]; simp [v, mul_div_cancel₀]
  obtain ⟨d, hd⟩ := adds.determinantal.exists_hom (C := lin 1) (fun N hN => by
    obtain ⟨ι, _, E, b, q⟩ := Vect.exists_quot k hN
    have : x ι (fun _ => ⊤) = 0 := tendsto_nhds_unique (lim _ _) (by simp)
    simpa [← q, cls, this] using pos _ E) fun n => by simp [sub_eq_zero.1 (diag n), mul_comm]
  refine ⟨d, fun A N q => ?_⟩
  simpa only [hd, ← q, cls, mul_sub, neg_sub_neg] using (lim _ A.bot).sub (lim _ A.top)

end GaussianFoundations.Points
