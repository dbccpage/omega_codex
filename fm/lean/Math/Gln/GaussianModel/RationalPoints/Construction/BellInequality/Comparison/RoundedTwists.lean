import Gln.GaussianModel.RationalPoints.Construction.BellInequality.Comparison.SumsOfPieces
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Restriction.Mean
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Basic

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Compare
open Lin.Sub Filter Topology Stages Poincare Finset
open scoped Classical
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [Finite ι] [FiniteDimensional ℝ U] {N : Submodule ℝ c.spectrum.N} [IsProbeSpace N]
set_option linter.unusedSectionVars false

theorem le_trace {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (p : ∀ x, 0 ≤ B x x)
    (s : ∀ x y, B x y = B y x) (d : E) : B d d ≤ ‖d‖ ^ 2 * ∑ i, B (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i) := by
  generalize stdOrthonormalBasis ℝ E = b
  have h (t : _ → ℝ) : B (∑ i, t i • b i) (∑ i, t i • b i) ≤ ∑ i, ∑ j, (t i ^ 2 * B (b j) (b j) + B (b i) (b i) * t j ^ 2) / 2 := by
    simp only [map_sum, LinearMap.sum_apply]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    have := p (t j • b i - t i • b j)
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, s (b j) (b i)] at this ⊢; linarith
  have := h fun i => inner ℝ (b i) d
  simp only [b.sum_repr', ← sum_div, sum_add_distrib, ← mul_sum, ← sum_mul, b.sum_sq_inner_right] at this; linarith

def cost (e : N) (τ Δ ε : ℝ) (h : N → ℝ) : ℝ := 4 / τ * (Δ * h e + ε ^ 2 * ∑ i, h (stdOrthonormalBasis ℝ N i))

variable {e : N} {v : U} {τ Δ δ ε φ s : ℝ}

theorem cost_roundingError_mono (p : 0 < τ) (q : 0 ≤ Δ) {h h' : N → ℝ} (l : ∀ θ, h θ ≤ h' θ) : cost e τ Δ ε h ≤ cost e τ Δ ε h' := by unfold cost; gcongr <;> apply l

theorem cost_tendsto_roundingError {l : Filter I} {h : I → N → ℝ} {h' : N → ℝ} (t : ∀ θ, Tendsto (h · θ) l (𝓝 (h' θ))) :
    Tendsto (fun i => cost e τ Δ ε (h i)) l (𝓝 (cost e τ Δ ε h')) := (((t _).const_mul _).add ((tendsto_finsetSum _ fun _ _ => t _).const_mul _)).const_mul _

theorem cost_sum_roundingError (S : Stage c (U × N)) (X : S.J → L.Sub ι) : S.sum (fun j => cost e τ Δ ε fun θ => (S j).ht (0, θ) (X j)) = cost e τ Δ ε fun θ => S.ht (0, θ) X := by
  simp only [cost, Stage.sum_const_mul, Stage.sum_add, Stage.sum_sum, Stage.ht]

section
variable {P : Piece c (U × N)} {X : L.Sub ι} (h : P.Fin X) (d : ∀ u θ, P.defect (u, θ) = P.defect (u, 0))
include h d

theorem twist_nonneg (θ) : 0 ≤ P.ht (0, θ) X := by
  obtain ⟨g, e⟩ := h.ht_isForm
  by_contra! n
  obtain ⟨t, l⟩ := (((tendsto_pow_atTop two_ne_zero).atTop_mul_const_of_neg n).eventually_lt_atBot (-(Nat.card ι * P.defect (0, 0)))).exists
  have := h.le_ht (t • (0, θ))
  rw [← e, ← g.bil_self] at this l
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at this
  rw [Prod.smul_mk, smul_zero, d] at this; linarith

theorem cost_roundingError_nonneg (p : 0 < τ) (q : 0 ≤ Δ) : 0 ≤ cost e τ Δ ε fun θ => P.ht (0, θ) X :=
  le_trans (by simp [cost]) (cost_roundingError_mono (h := 0) p q (twist_nonneg h d))

theorem ht_twist_le {θ θ' : N} {t : ℝ} (p : 0 < τ) (l : τ ≤ 1) (a : t ^ 2 ≤ Δ) (b : ‖θ' - θ - t • e‖ ^ 2 ≤ ε ^ 2) :
    P.ht (v, θ') X ≤ (1 + τ) * P.ht (v, θ) X + τ * (Nat.card ι * P.defect (v, 0)) + cost e τ Δ ε fun θ => P.ht (0, θ) X := by
  obtain ⟨g, k⟩ := h.ht_isForm
  have k p : P.ht p X = g.bil p p := by rw [g.bil_self, k]
  obtain ⟨w, rfl⟩ : ∃ w, θ' = θ + (t • e + w) := ⟨θ' - θ - t • e, by abel⟩
  have n := twist_nonneg h d
  have h₁ : P.ht (0, w) X ≤ ε ^ 2 * ∑ i, P.ht (0, stdOrthonormalBasis ℝ N i) X := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right b (sum_nonneg fun _ _ => n _))
    simp only [k, add_sub_cancel_left]
    exact le_trace (g.bil.compl₁₂ (.inr ℝ U N) (.inr ℝ U N)) (fun x => (n x).trans (k _).le) (fun _ _ => g.bil_comm ..) w
  have par (x y : U × N) (r : ℝ) : r * P.ht (x + y) X + P.ht (r • x - y) X = r * (1 + r) * P.ht x X + (1 + r) * P.ht y X := by
    simp only [k, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; ring
  have sc (x : U × N) (r : ℝ) : P.ht (r • x) X = r ^ 2 * P.ht x X := by simp only [k, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  have h₂ := par (t • (0, e)) (0, w) 1
  rw [sc] at h₂; simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk_sub_mk, smul_zero, add_zero, sub_zero, one_smul] at h₂
  have h₃ := par (v, θ) (0, t • e + w) τ
  rw [show τ • (v, θ) - (0, t • e + w) = τ • (v, θ - τ⁻¹ • (t • e + w)) by simp [smul_sub, smul_smul, p.ne'], sc, Prod.mk_add_mk, add_zero] at h₃
  have h₄ := mul_le_mul_of_nonneg_left (h.le_ht (v, θ - τ⁻¹ • (t • e + w))) (sq_nonneg τ)
  rw [d] at h₄; refine le_of_mul_le_mul_left ?_ p
  rw [cost, mul_add τ, ← mul_assoc τ (4 / τ), mul_div_cancel₀ _ p.ne']
  linarith [n (t • e - w), mul_le_mul_of_nonneg_right a (n e), mul_le_mul_of_nonneg_right l (n (t • e + w))]

end

variable {k : Type} [Field k] [Module k L.M] [Scalars k L] {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {𝒰 : Ultrafilter I}

theorem sum_ht_le {W : Stages c U I} {Λ : W.Limit 𝒰 k K} {F} (g : Λ.Gives F) {α : Type} {t : Finset α} {X : α → W.Family ι} {Y : α → K.Sub ι} {p : α → U}
    (h : ∀ r ∈ t, Λ.To (X r) (Y r)) (f : ∀ r, W.Fin (X r)) {u : I → ℝ} {a} (lim : Tendsto u 𝒰 (𝓝 a)) (l : ∀ᶠ n in 𝒰, ∑ r ∈ t, (W n).ht (p r) (X r n) ≤ u n) :
    (∀ r ∈ t, F.Fin (p r) (Y r)) ∧ ∑ r ∈ t, F.ht (p r) (Y r) ≤ a := by
  have key (b : α → ℝ) (q : ∀ r, F.Fin (p r) (Y r) → b r < F.ht (p r) (Y r)) : ∑ r ∈ t, b r ≤ a := ge_of_tendsto lim <| by
    filter_upwards [l, (eventually_all_finset t).2 fun r m => g.eventually_lt (h r m) (f r) (q r)] with n l e using (sum_le_sum fun r m => (e r m).le).trans l
  refine ⟨fun r m => by_contra fun n => ?_, le_of_forall_pos_le_add fun η q => ?_⟩
  · have := key (fun x => (if x = r then a + t.card + 1 else 0) - 1) fun x y => by rw [ite_eq_right (by rintro rfl; exact n y)]; linarith [F.ht_nonneg y]
    simp [m] at this; linarith
  · obtain ⟨x, q, l⟩ := exists_pos_mul_lt q t.card
    have := key (fun r => F.ht (p r) (Y r) - x) fun _ _ => by linarith
    simp at this; linarith

structure Tuned (S : Stages c (U × N) I) (𝒰 : Ultrafilter I) (e : N) (φ : ℝ) (g : ∀ n, (S n).J → Chern) (θ : ∀ n, (S n).J → N) (f : ∀ n, (S n).J → ℝ) : Prop where
  null : Null S 𝒰 fun n j => (f n j - g n j (0, 1)) ^ 2 + ‖θ n j - (φ + g n j (0, 2) / ‖e.1‖ ^ 2) • e‖ ^ 2
  defect : ∀ᶠ n in 𝒰, ∀ j u θ, (S n j).defect (u, θ) = (S n j).defect (u, 0)

namespace Tuned
variable {S : Stages c (U × N) I} {g θ f} (T : Tuned S 𝒰 e φ g θ f) {ν} (C : Cells ν δ)

def cell (_ : Tuned S 𝒰 e φ g θ f) (C : Cells ν δ) (ε : ℝ) (r : Chern) (n : I) : Set (S n).J :=
  {j ∈ g n ⁻¹' C.cell r | (f n j - g n j (0, 1)) ^ 2 + ‖θ n j - (φ + g n j (0, 2) / ‖e.1‖ ^ 2) • e‖ ^ 2 ≤ ε ^ 2}

theorem near {r n j} (m : r ∈ C.names) (h : j ∈ T.cell C ε r n) (p : 0 < ε) : |f n j - r (0, 1)| ≤ δ + ε ∧
    ∃ t : ℝ, t ^ 2 ≤ δ ^ 2 / ‖e.1‖ ^ 4 ∧ ‖θ n j - (φ + r (0, 2) / ‖e.1‖ ^ 2) • e - t • e‖ ^ 2 ≤ ε ^ 2 := by
  have d i : |g n j i - r i| ≤ δ := (dist_le_pi_dist (g n j) r i).trans ((dist_comm ..).trans_le (C.near r m _ h.1))
  refine ⟨?_, (g n j (0, 2) - r (0, 2)) / ‖e.1‖ ^ 2, ?_, le_trans ?_ ((le_add_of_nonneg_left (sq_nonneg _)).trans h.2)⟩
  · linarith [abs_sub_le (f n j) (g n j (0, 1)) (r (0, 1)), d (0, 1), abs_le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans h.2) p.le]
  · rw [div_pow, ← pow_mul, ← sq_abs]; gcongr; exact d _
  · apply le_of_eq; congr 2; module

theorem sum_cells (X : S.Family ι) (n j) (a : Chern → L.Sub ι → ℝ) (z : ∀ r, a r (S n j).bot = 0) :
    (∃ r ∈ C.names, j ∈ T.cell C ε r n ∧ ∑ r ∈ C.names, a r (keep (T.cell C ε r) X n j) = a r (X n j)) ∨
      (∀ r ∈ C.names, j ∉ T.cell C ε r n) ∧ ∑ r ∈ C.names, a r (keep (T.cell C ε r) X n j) = 0 := by
  by_cases! h : ∃ r ∈ C.names, j ∈ T.cell C ε r n
  · obtain ⟨r, m, h⟩ := h
    refine .inl ⟨r, m, h, (sum_eq_single_of_mem r m fun x k ne => ?_).trans (by rw [keep, ite_eq_left h])⟩
    rw [keep, ite_eq_right fun h' => Set.disjoint_left.1 (C.disjoint k m ne) h'.1 h.1, z]
  · exact .inr ⟨h, sum_eq_zero fun r m => by rw [keep, ite_eq_right (h r m), z]⟩

variable {Λ : S.Limit 𝒰 k K} {F : FlatSheaf k (U × N) K} (G : Λ.Gives F) {l : Galois.Label K Chern} (lab : Λ.Labels g l) (C : Cells l.law δ) (pos : 0 < ε)
include lab pos

theorem to_cell {X : S.Family ι} {Y r} (h : Λ.To X Y) (m : r ∈ C.names) : Λ.To (keep (T.cell C ε r) X) (Y ⊓ (l (C.cell r)).pow ι) :=
  to_keep h (T.null.to_select (lab _ (C.measurable r) (C.frontier r m)) (pow_pos pos 2))

variable (p : 0 < τ) (p' : τ ≤ 1) (d : 0 ≤ δ)
include T G p p' d

theorem exists_upper {Y : K.Sub ι} (y : ∀ θ, F.Fin (v, θ) Y) (le : Y ≤ (l C.restᶜ).pow ι) (s : ℝ) : ∃ X, Λ.To X Y ∧ S.Fin X ∧
    (∀ θ, Tendsto (fun n => (S n).ht (0, θ) (X n)) 𝒰 (𝓝 (∑ r ∈ C.names, F.ht (0, θ) (Y ⊓ (l (C.cell r)).pow ι)))) ∧ ∃ u : I → ℝ,
    Tendsto u 𝒰 (𝓝 (∑ r ∈ C.names, ((1 + τ) * F.ht (v, (φ + r (0, 2) / ‖e.1‖ ^ 2) • e) (Y ⊓ (l (C.cell r)).pow ι) + (s - r (0, 1)) * rk (Y ⊓ (l (C.cell r)).pow ι)) +
      τ * (Nat.card ι * 0) + (δ + ε) * (Nat.card ι * 1))) ∧
    ∀ᶠ n in 𝒰, (S n).sum (fun j => (S n j).ht (v, θ n j) (X n j) + (s - f n j) * (S n j).rk (X n j)) ≤
      u n + cost e τ (δ ^ 2 / ‖e.1‖ ^ 4) ε fun θ => (S n).ht (0, θ) (X n) := by
  obtain ⟨R, t, fin, best⟩ := G.exists_best Y
  have y₀ θ : F.Fin (0, θ) Y := by simpa using F.fin_add (y θ) (F.fin_smul (-1) (y 0))
  let X := keep (fun n => {j | ∃ r ∈ C.names, j ∈ T.cell C ε r n}) R
  have out {n j} (h : ∀ r ∈ C.names, j ∉ T.cell C ε r n) : X n j = (S n j).bot := ite_eq_right fun ⟨r, m, k⟩ => h r m k
  have tX : Λ.To X Y := by
    have a := t.inf (Stages.Limit.To.finsetSup fun r m => T.to_cell lab C pos (Λ.to_top (ι := ι)) m)
    have b (t : Finset Chern) : (l (⋃ r ∈ t, C.cell r)).pow ι = t.sup fun r => ⊤ ⊓ (l (C.cell r)).pow ι := by
      induction t using Finset.induction with
      | empty => simp [rk_eq_zero.1 ((l.rk_eq .empty).trans (by simp))]
      | insert r t _ h => rw [set_biUnion_insert, l.union (C.measurable r) (t.measurableSet_biUnion fun _ _ => C.measurable _), pow_sup, sup_insert, ← h, top_inf_eq]
    rw [Cells.rest, compl_compl, b] at le; rw [inf_eq_left.2 le] at a
    refine a.of_eq fun n j => ?_
    by_cases! h : ∃ r ∈ C.names, j ∈ T.cell C ε r n
    · have ⟨r, m, k⟩ := h
      exact (inf_eq_left.2 (le_sup_of_le_left (le_sup_of_le m ((fin.has n j).le_top.trans (ite_eq_left k).ge)))).trans (ite_eq_left h).symm
    · rw [out h, sup_eq_right.2, inf_eq_right.2 (fin.has n j).bot_le]; exact Finset.sup_le fun r m => (ite_eq_right (h r m)).le
  have fX : S.Fin X := fin_keep fin _
  have lim {r} (m : r ∈ C.names) {q} (h : F.Fin q Y) :=
    G.tendsto_ht (T.to_cell lab C pos tX m) (fin_keep fX _) (best_keep G.neutral fX (best_keep G.neutral fin (best.best h) _) _)
  refine ⟨X, tX, fX, fun θ => (tendsto_finsetSum _ fun r m => lim m (y₀ θ)).congr fun n => ?_, _,
    ((tendsto_finsetSum _ fun r m => ((lim m (y _)).const_mul _).add ((T.to_cell lab C pos tX m).tendsto_rk.const_mul _)).add
      (((G.neutral.tendsto_defect (v, 0)).const_mul _).const_mul _)).add ((G.neutral.size.const_mul _).const_mul _), T.defect.mono fun n D => ?_⟩
  · refine (Stage.sum_sum ..).symm.trans (Stage.sum_congr _ fun j => ?_)
    obtain ⟨_, -, -, h⟩ | ⟨k, h⟩ := T.sum_cells (ε := ε) C X n j (fun _ => (S n j).ht (0, θ)) fun _ => Piece.ht_bot ..
    exacts [h, by rw [h, out k, Piece.ht_bot]]
  rw [← cost_sum_roundingError]
  simp only [Stage.ht, Stage.rk, Stage.size, Stage.defect, ← Stage.sum_const_mul, ← Stage.sum_add, ← Stage.sum_sum]
  refine Stage.sum_le _ fun j => ?_
  have x := fX.piece n j
  obtain ⟨r, m, k, h⟩ | ⟨k, h⟩ := T.sum_cells (ε := ε) C X n j
    (fun r X => (1 + τ) * (S n j).ht (v, (φ + r (0, 2) / ‖e.1‖ ^ 2) • e) X + (s - r (0, 1)) * (S n j).rk X) fun _ => by simp
  · obtain ⟨a, t, b, b'⟩ := T.near C m k pos
    have := ht_twist_le (v := v) x (D j) p p' b b'
    rw [h]; unfold Piece.defect at this
    linarith [mul_le_mul (abs_sub_le_iff.1 a).2 x.rk_le x.rk_nonneg (by positivity)]
  · have a := cost_roundingError_nonneg (e := e) (ε := ε) (Δ := δ ^ 2 / ‖e.1‖ ^ 4) x (D j) p (by positivity)
    have b := (S n j).defect_nonneg (v, 0)
    have := (S n j).size_nonneg
    rw [h]; unfold Piece.defect at b
    exact le_trans (b := 0) (by simp [out k]) (by positivity)

theorem lower {X : S.Family ι} {Y} (t : Λ.To X Y) (fin : S.Fin X) {u : I → ℝ} {a} (lim : Tendsto u 𝒰 (𝓝 a))
    (h : ∀ᶠ n in 𝒰, (1 + τ) * ((S n).sum (fun j => (S n j).ht (v, θ n j) (X n j) + (s - f n j) * (S n j).rk (X n j)) +
      Nat.card ι * (S n).sum fun j => (S n j).size * max (|f n j| - s) 0) + (cost e τ (δ ^ 2 / ‖e.1‖ ^ 4) ε fun θ => (S n).ht (0, θ) (X n)) ≤ u n) :
    (∀ r ∈ C.names, F.Fin (v, (φ + r (0, 2) / ‖e.1‖ ^ 2) • e) (Y ⊓ (l (C.cell r)).pow ι)) ∧
      ∑ r ∈ C.names, F.ht (v, (φ + r (0, 2) / ‖e.1‖ ^ 2) • e) (Y ⊓ (l (C.cell r)).pow ι) ≤
        a + (1 + τ) * (Nat.card ι * 0) + (δ + ε) * (Nat.card ι * 1) - ∑ r ∈ C.names, (s - r (0, 1)) * rk (Y ⊓ (l (C.cell r)).pow ι) := by
  refine sum_ht_le G (fun r m => T.to_cell lab C pos t m) (fun _ => fin_keep fin _) (((lim.add (((G.neutral.tendsto_defect (v, 0)).const_mul _).const_mul _)).add
    ((G.neutral.size.const_mul _).const_mul _)).sub (tendsto_finsetSum _ fun r m => (T.to_cell lab C pos t m).tendsto_rk.const_mul _)) ?_
  filter_upwards [h, T.defect] with n h D
  grw [← h, ← cost_sum_roundingError, le_sub_iff_add_le, ← sum_add_distrib]
  simp only [Stage.ht, Stage.rk, Stage.size, Stage.defect, ← Stage.sum_const_mul, ← Stage.sum_add, ← Stage.sum_sum]
  refine Stage.sum_le _ fun j => ?_
  have x := fin.piece n j
  have b := mul_le_mul ((sub_le_sub_right (le_abs_self (f n j)) s).trans (le_max_left _ 0)) x.rk_le x.rk_nonneg (le_max_right ..)
  have b' := mul_le_mul_of_nonneg_left b p.le
  obtain ⟨r, m, k, h⟩ | ⟨k, h⟩ := T.sum_cells (ε := ε) C X n j
    (fun r X => (S n j).ht (v, (φ + r (0, 2) / ‖e.1‖ ^ 2) • e) X + (s - r (0, 1)) * (S n j).rk X) fun _ => by simp
  · obtain ⟨a, t, q, q'⟩ := T.near C m k pos
    have := ht_twist_le (v := v) (e := e) (θ := θ n j) (θ' := (φ + r (0, 2) / ‖e.1‖ ^ 2) • e) x (D j) p p' ((neg_sq t).trans_le q)
      (le_of_eq_of_le (by rw [← norm_neg]; congr 2; module) q')
    have z := mul_nonneg (Nat.cast_nonneg (Nat.card ι)) ((S n j).defect_nonneg (v, 0))
    rw [h]; unfold Piece.defect at this z
    linarith [mul_le_mul (abs_sub_le_iff.1 a).1 x.rk_le x.rk_nonneg (by positivity), mul_nonneg (le_max_right (|f n j| - s) 0) (x.rk_nonneg.trans x.rk_le)]
  · have a := cost_roundingError_nonneg (e := e) (ε := ε) (Δ := δ ^ 2 / ‖e.1‖ ^ 4) x (D j) p (by positivity)
    have z := mul_le_mul_of_nonneg_left (x.le_ht (v, θ n j)) (by positivity : 0 ≤ 1 + τ)
    have := (S n j).size_nonneg
    rw [h]; rw [D, Piece.defect] at z
    linarith [(by positivity : 0 ≤ (δ + ε) * (Nat.card ι * (S n j).size))]

end Tuned
end GaussianFoundations.Points.Construction.Flat.Compare
