import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RiemannRoch02
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.SingleFactor.MinkowskiSymmetry
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.SingleFactor.FrameModuleSurjection

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology Numbers

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {𝓛 : LeafFamily v}
  {u : ℕ → ℝ} {β : Profile G} {T : ℕ → Frame Ω G P} {w q c k ε : ℝ}

variable (S u β T w q) in
def Exceeds (r : ℕ → ℕ → ℕ → Root Ω G P) : Prop := ∀ ⦃a b : ℕ⦄ ⦃c ρ⦄,
  Tendsto (fun n => (r (a + 1) (b + 1) n).single (T n) (u n) β) (hyperfilter ℕ) (𝓝 c) → 0 ≤ ρ → ρ ^ 2 ≤ square q a b →
    (ρ + 1 + (1 + w) - 14 * S.bound * β.peak) ^ 2 ≤ c

theorem Flat.Rooted.exceeds [IsRich Ω] [v.Pointed] {𝓕 : Family v.variety} {R γ L L'} {s : IsStem 𝓕 R γ} {p : ℕ → ℕ → _}
    (r : ∀ a b, Rooted s (L ^ a * L' ^ b) (p a b)) (f : 𝓕.𝒰 = hyperfilter ℕ) (i : 𝓕.Inverse L L')
    (vol : ∀ (a b : ℕ) c, 0 ≤ c → c ≤ square q a b → c ≤ 𝓕.hull (L ^ a * L' ^ b) c) (cell : IsCell S β) (one : 1 ≤ w) (m : ∀ n, T n ∈ v.frames)
    (t : ∀ n, (T n).width = w * 𝓕.unit n) (d : ∀ a b n, Disjoint ((r a b).root n).sites (T n).sites) :
    Exceeds S 𝓕.unit β T w q fun a b => (r a b).root := fun a b _ _ lim z l => le_of_eq_of_le (by ring) <|
  (r _ _).le_single cell one m (.of_forall t) (d _ _) (f ▸ lim) i (by rw [pow_succ, pow_succ, mul_mul_mul_comm])
    ((i.mild.pow a).mul (i.symm.mild.pow b)) z (vol a b _ (sq_nonneg _) l)

theorem ThinBranchSequence.single_le (B : ThinBranchSequence 𝓛 u) (top : Tendsto u (hyperfilter ℕ) atTop) (cell : IsCell S β) (wide : Wide v u T) (t : ∀ n, (T n).width = w * u n)
    (d : ∀ n, Disjoint (B.b n).sites (T n).sites) (l : ∀ ε > 0, ∀ᶠ n in hyperfilter ℕ, ∑ j, (((B.b n).leaf j).frame (B.k j)).width ≤ (k + ε) * u n) :
    ∀ᶠ n in hyperfilter ℕ, ((B.b n).toRoot B.k).single (T n) (u n) β ≤ (k + (1 + w) + 14 * S.bound * β.peak) ^ 2 := by
  have p := mul_pos S.bound_pos (Divisor.peak_pos.2 cell.ne_zero)
  filter_upwards [B.thin.hangs (k := B.k) top cell wide d, l _ p, B.thin.peaks S.bound, (top.const_mul_atTop p).eventually_ge_atTop 1,
    top.eventually_gt_atTop 0] with n h l ⟨_, thin⟩ big u0
  have := Divisor.area_pos.2 cell.ne_zero; have := (T n).unit_pos; have := (T n).width_pos; have := S.bound_pos
  have _ : 0 < ((B.b n).toRoot B.k).unit := (B.b n).unit_pos
  rw [Root.single, div_le_iff₀' (by positivity)]
  refine h.excess_branchRelations_le.trans (mul_le_mul (le_of_eq (by simp [u0.le]; ring)) (pow_le_pow_left₀ ?_ ?_ 2) (sq_nonneg _) (by positivity))
  · have z (T : Frame Ω G P) (α : Profile G) : 0 ≤ T.width + S.bound * α.peak := add_nonneg T.width_pos.le (mul_nonneg this.le α.peak_nonneg)
    exact div_nonneg (add_nonneg (Frame.width_pos _).le (add_nonneg (z ..) (Finset.sum_nonneg fun _ _ => z ..))) (Frame.width_pos _).le
  rw [B.thin.root, div_le_iff₀ u0, Finset.sum_add_distrib, ← Finset.mul_sum, t, Divisor.peak_smul, max_eq_left u0.le]
  linarith

theorem thin_single (𝓛 : LeafFamily v) (d : ℕ) (q : ℝ) (one : 1 ≤ w) (e : 0 < ε) : ∀ᶠ β in thin G, ∀ {u T Q r X}, Counts 𝓛 u β T Q d q r →
    Exceeds S u β T w q r → NetsExactOnTests u 𝓛 β T X (fun n => β.area * ((T n).unit * u n ^ 2)) → IsCell S β → Tendsto u (hyperfilter ℕ) atTop →
      (∀ n, (T n).width = w * u n) → (∀ n, (X n).space 0 = (T n).space ∧ (X n).rel 0 = ⊥) → (∀ n, Disjoint (Q n) (X n).sites) → ∃ x y,
        Tendsto (fun n => (r (d + 1) d n).single (T n) (u n) β) (hyperfilter ℕ) (𝓝 x) ∧
        Tendsto (fun n => (r d (d + 1) n).single (T n) (u n) β) (hyperfilter ℕ) (𝓝 y) ∧
          |x - y| ≤ ε ∧ max x y ≤ (d + 1 / 2 + (1 + w)) ^ 2 + q + ε := by
  filter_upwards [(mul_zero (14 * S.bound) ▸ tendsto_peak_thin.const_mul (14 * S.bound)).eventually (eventually_pinched d q (1 + w) e)]
    with β h u T Q r X counts low x cell top t whole apart
  have eq (n) (r : Root Ω G P) : (X n).count (u n • β) r / (β.area * ((T n).unit * u n ^ 2)) = r.single (T n) (u n) β := by
    simp only [Test.count, Root.single, whole, x.frame, bot_sup_eq]; ring
  obtain ⟨F, f, lim⟩ := counts.count x apart
  simp only [eq] at lim
  suffices p : IsNearMinkowskiBound d q (1 + w) (14 * S.bound * β.peak) F from
    ⟨_, _, lim _ _ (deep_near d), lim _ _ (deep_near d).symm, (h F p).1, max_le (h F p).2 (h _ p.symm).2⟩
  refine ⟨f, fun k => ?_, fun {a b _} m => low (lim (a + 1) (b + 1) m)⟩
  obtain ⟨B, sub, narrow, same⟩ := counts.branch k
  have same := (lim _ _ (deep_self d k)).sub (same X _ x apart)
  simp only [eq, sub_sub_cancel, sub_zero] at same
  have pos (n) : 0 < u n := (counts.hung 0 0).width n ▸ Frame.width_pos _
  refine le_of_tendsto same (B.single_le top cell ⟨fun n => x.frame n ▸ (X n).mem 0, fun n => t n ▸ le_mul_of_one_le_left (pos n).le one, w, by positivity,
    by simp [t, (pos _).ne']⟩ t (fun n => (apart n).mono (sub n) (x.frame n ▸ (X n).sites_le 0)) narrow)

end SteinbergRankThree.Picard.Modules
