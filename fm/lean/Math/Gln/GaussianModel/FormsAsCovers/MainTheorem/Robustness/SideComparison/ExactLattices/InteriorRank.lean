import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.SideComparison.ExactLattices.SmallTwist
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FineSheaves.TestRayHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.OppositeRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.CoverRanks

set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Fine
open CategoryTheory RamanujanBound Transport Filter Topology Set
open Grand.Limit (Divisors IsConvex)
open Values (Governs)
open InteriorAlongRays (Degs)
variable {P ι : Type} [Divisors P] {d N : ℕ} {X : Summit.Model P d}

theorem areSmall_one {Y : X.Over} {H} {z p : Deg H} {δ : ℝ} (pos : 0 ≤ z.1) (cv : p ∈ (Y.all.rich H).nef) (dom : Dom (Y.all.rich H) (δ • p) z) (N0 : 0 < N) (le : N * δ ≤ 1) :
    AreSmall Y {z.1} ((N : ℝ)⁻¹ • p) := forall_eq.2 ⟨pos, z, rfl, dom.of_le cv (by rwa [← one_div, le_div_iff₀' (by positivity)])⟩

variable (X) in
structure IsFull {H : (convex P).Convex} (t : Test H) (h z : Deg H) (δ b : ℝ) : Prop where
  large : ∃ x > (0 : ℝ), x • H.1 ≤ h.1
  small : Dom (X.self.all.rich H) (δ • h) z
  norm : Diagonal.SheafComparison.HasNorm X t h b

variable (X) [NeZero d] in
set_option maxHeartbeats 800000 in
theorem exists_core : ∃ N > 0, ∀ᶠ r : ℕ in atTop, ∀ᶠ K : ℕ in atTop, ∃ Λ, ∀ {ι : Type} {𝒰 : Ultrafilter ι} (T : ι → Values.TrueCover X.self), letI C i := (T i).cover
    ∀ {δ a x b b' t t'} {h u u' α α₀ β v z : Degs C} {A R A' R' : ∀ i, Sub ((C i).Y.all.deg (C i).H) (C i).φ} (ray : IsAimed 𝒰 C δ x h u α α₀), Inner.IsInner K δ a 𝒰 C →
    8 * (K * x) ≤ a → K * δ ≤ 1 → (∀ i, X.IsBig (C i).H) → Values.IsRooted (𝕋 := (T · |>.𝕋)) 𝒰 v z (fun i => (T i).Γ.sp (T i).Rel) → Values.Under 𝒰 v (T · |>.p) →
    Whole.Data.Feeds 𝒰 C (fun i => {(z i).1}) N K δ x t t' h u u' → (∀ᶠ i in 𝒰, IsFull X (t i) (C i).p (z i) δ b ∧ IsFull X (t' i) (h i) (z i) δ b' ∧ Dom (C i).A (δ • (C i).p) (β i)) →
    (∀ i, (A i).IsFinite) → (∀ i D, IsConvex (D + α i).1 → (A i).row D = (C i).Γ.row (D + α i) ∧ (R i).row D = (C i).Rel.row (D + α i + a • (C i).e)) →
    (∀ i D, (A' i).row D = (C i).Γ.row (D + β i) ∧ (R' i).row D = (C i).Rel.row (D + β i)) → ∃ σ τ σ' τ',
      Governs (𝕋 := (T · |>.𝕋)) r 𝒰 ray.ample (fun i => {(z i).1}) t' (r * (1 + b')) σ τ ∧ Governs (𝕋 := (T · |>.𝕋)) r 𝒰 (T · |>.ample) (fun i => {(z i).1}) t (r * (1 + b)) σ' τ' ∧
      |σ (fun i => (A i).sp (R i)) - σ' fun i => (A' i).sp (R' i)| ≤ Λ * δ := by
  obtain ⟨N, ranks, N0⟩ := ((Values.exists_areRanks d).and (eventually_gt_atTop 0)).exists
  refine ⟨N, N0, ?_⟩
  filter_upwards [eventually_gt_atTop 0, (finite_le_nat N).eventually_all.2 fun n _ => (finite_le_nat N).eventually_all.2 fun k _ => Values.final_governs d n k] with r r0 governs
  filter_upwards [exists_test X N N0, eventually_untwist N X, eventually_ge_atTop r] with K ⟨Λ, _, test⟩ ⟨Λ', untwist⟩ long
  refine ⟨Λ + Λ', fun {ι 𝒰} T δ a x b b' t t' h u u' α α₀ β v z A R A' R' ray inner narrow small big root under feeds full fin rows rows' => ?_⟩
  have _ (i) : Fact (X.IsBig (T i).H) := ⟨big i⟩
  obtain ⟨σ, ranks, n, ln, k, lk, final⟩ := ranks T big root under
  have key {h t b} (am : ∀ i, IsAmple (X.self.all.rich (T i).H) ((h : ∀ i, Deg (T i).H) i)) (s : Suits 𝒰 (T · |>.cover) (fun i => {(z i).1}) N t h)
      (full : ∀ᶠ i in 𝒰, IsFull X (t i) (h i) (z i) δ b) : Governs (𝕋 := (T · |>.𝕋)) r 𝒰 am (fun i => {(z i).1}) t (r * (1 + b)) (σ h t) (σ h (-t)) :=
    have deep : Deep X 𝒰 t (fun i => {(z i).1}) h 1 := s.1 (by simp)
    governs n ln k lk (final h t ⟨am, s.2, deep⟩) (final h (-t) ⟨am, s.2, by
      simpa only [Deep, HasNormBoundUpToThinness, Transport.Bounded, value, Pi.neg_apply, LinearMap.neg_apply, abs_neg] using deep⟩) ((full.and root.choose_spec).mono fun i k =>
        ⟨k.1.1, areSmall_one k.2.2.2.1 (am i).nef k.1.2 r0 ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 long) inner.pos.le).trans small), k.1.3⟩)
  refine ⟨_, _, _, _, key ray.ample feeds.moved (full.mono fun _ k => k.2.1), key (T · |>.ample) feeds.own (full.mono fun _ => And.left),
    (abs_sub_le _ _ _).trans ((add_le_add (test inner ray.pos narrow small ranks ray.flat feeds.near feeds.own feeds.ignores feeds.moved feeds.steady
      (ray.dom.mono fun i => .imp_right (·.of_le (T i).cover.q_nef (by norm_num))) ray.slight fin fun m i => ?_)
    ((abs_sub_comm ..).trans_le (untwist inner.toIsCover inner.small ranks feeds.own (full.mono fun _ k => k.2.2) rows'))).trans_eq (add_mul ..).symm)⟩
  have cv := ray.nef (t := fun _ => m) fun _ => ⟨le_trans (by norm_num) (Nat.one_le_cast.2 (Finset.mem_Icc.1 i).1), le_rfl⟩
  simp only [Nat.cast_smul_eq_nsmul] at cv
  have := ray.pos
  exact ⟨m • h + α, fun i => (m • h + α) i + a • (T i).e, within_of (a := 0) (x := 0) inner.edge cv (.of_nonpos (by simp)),
    within_of (a := a) (x := 0) inner.edge (cv.mono fun i k => (add_mem k ((T i).cover.A.nef.smul_mem inner.nonneg (T i).e_nef) :)) (.of_nonpos (by simp)), cv.mono fun i => rows i _⟩

end FormsAsCovers.Summit.Robustness.Fine
