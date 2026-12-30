import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Modules.Values
import Gln.GaussianModel.SteinbergForms.Definite.WangSpecialCase.Modules.LinkedImages
import Gln.GaussianModel.SteinbergForms.Minors.Modules.BundleCycle

noncomputable section
namespace SteinbergForms.Minors.Modules.TranslatedGraphModules
open SteinbergForms.Minors.Modules.BundleWithWideSections (tupleDiagonals rank)
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass RankTwoForms Filter Topology Finset IsNilpotent MeasureTheory
open SteinbergRankThree (AdicField)
open Cell (simplex)

variable [Datum] {σ : Scale} {K Ω : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P ι κ : Type}
  [MulAction G P] [Fintype ι] [DecidableEq ι] [Fintype κ] {S : Variety Ω G P} {O : Over K S} {R : Roots K ι} {A : R.At} {e : κ → Edge ι}

set_option linter.unusedSectionVars false

theorem Edge.V_eq (e : Edge ι) : e.V = (Homeomorph.mulLeft (e.τ e.b).h⁻¹).trans (.mulRight (e.τ e.a).h) ⁻¹' (LeafGroup.toTranslationGroup '' e.U) :=
  Set.ext fun _ => exists_congr fun _ => and_congr_right' (by simp [Edge.graphTranslate, mul_inv_eq_iff_eq_mul, mul_assoc _⁻¹, eq_inv_mul_iff_mul_eq])

theorem volume_preimage (a b : Gd) (U) : volume ((Homeomorph.mulLeft a).trans (.mulRight b) ⁻¹' U) = volume U :=
  (measure_preimage_mul _ a _).trans (measure_preimage_mul_right _ b U)

theorem Edge.volume_V (e : Edge ι) : volume.real e.V = volume.real e.U := by rw [V_eq, Measure.real, volume_preimage]; exact 𝔾c.incl.volume_image e.U

theorem Edge.null_V (e : Edge ι) (z : volume (frontier e.U) = 0) : volume (frontier e.V) = 0 := by
  rw [V_eq, ← Homeomorph.preimage_frontier, volume_preimage, null_image z]

theorem Chow.eq_zero_of_canons {like} (C : Chow (cox σ ι) like) (τ) {x q} (h : ∀ k ≥ 1, C.φ (exp (C.D (canonicalPowerProduct ι k)) * x) = 0) (mem : q ∈ canonicalLineAlgebra ι) :
    C.φ (exp (C.D (canonicalPowerProduct ι 1)) * (MvPolynomial.aeval (C.D ∘ pull τ) q * x)) = 0 := by
  let M := AddMonoidHom.mrange (C.D.comp (canonicalPowerProduct ι))
  rw [← mul_assoc]
  refine mem_of_exp (V := (C.φ ∘ₗ .mulRight ℝ x).ker) (M := M) (Set.forall_mem_range.2 fun _ => C.nil _) ⟨1, rfl⟩
    (Set.forall_mem_range.2 fun k => by rw [← map_add]; exact h _ le_self_add) (mul_mem ?_ ?_)
  · rw [← one_smul ℝ (C.D _), exp_smul_eq (C.nil _).choose_spec]
    exact sum_mem fun _ _ => Subalgebra.smul_mem _ (pow_mem (Algebra.subset_adjoin (by exact ⟨1, rfl⟩)) _) _
  exact Algebra.adjoin_le (S := (Algebra.adjoin ℝ (M : Set C.A)).comap (MvPolynomial.aeval (C.D ∘ pull τ))) (Set.range_subset_iff.2 fun c => Algebra.subset_adjoin
    ⟨Pi.single c.1 (Pi.single c.2 1), .symm <| (MvPolynomial.aeval_X ..).trans <| congrArg C.D <| Subtype.ext <|
      (line_canon τ ..).trans (by rw [canons_single]; simp [Pi.single_apply, -Fin.sum_univ_two])⟩) mem

namespace HilbertCount
variable (H : BundleWithWideSections ι O) (π : Bool × κ ≃ ι) {V : Tuple Ω G P κ} {c C : ℝ}

def Dense (A : R.At) (e : κ → Edge ι) (c C : ℝ) : Prop := ∀ᶠ s : κ → ℝ in 𝓝 0, (∀ j, 0 < s j) →
  ∀ f : ∀ j, Bump (G := 𝔾) (e j).V, letI ψ (j) := simplex (s j • (f j).1)
  |H.rank (O.tuple A) (O.tuple A).space (univ.sup fun j => O.emb ((A.frame (e j).a).D (A.frame (e j).b) (ψ j))) - c * ∏ j, (ψ j).area| ≤ C * ∏ j, (ψ j).area

variable {H} in
theorem Dense.limit (h : Dense H A e c C) (z : Matching e O.X) : ∀ᶠ t : κ → ℝ in 𝓝 0, (∀ j, 0 < t j) → letI v := ∏ j, (volume.real (e j).U * corner 𝔾)
    |H.rank (O.tuple A) (O.tuple A).space (univ.sup fun j => O.emb (ideal A (e j) (t j))) - c * v * ∏ j, t j ^ (2 * m)| ≤ C * v * ∏ j, t j ^ (2 * m) := by
  filter_upwards [eventually_eventually_nhds.2 h] with t h pos
  let F (j) : Filter (ℝ × Bump (G := 𝔾) (e j).V) := 𝓝[<] t j ×ˢ atTop
  have : ∀ j, (F j).NeBot := fun _ => neBot_bump
  have fst (j) := (tendsto_eval_pi F j).fst.mono_right nhdsWithin_le_nhds
  have area := tendsto_finsetProd univ fun j _ => (((fst j).pow (2 * m)).mul ((tendsto_area (G := 𝔾) (isCompact_closure _) (z.null j)).comp
    (tendsto_eval_pi F j).snd)).congr' (f₂ := fun p => (simplex ((p j).1 • (p j).2.1)).area) <| ((fst j).eventually_const_lt (pos j)).mono fun _ p => by
      dsimp only; rw [simplex_smul p, Cell.area_smul, max_eq_left p.le]; rfl
  rw [prod_mul_distrib, mul_comm (∏ j, t j ^ _)] at area
  simp only [mul_assoc, ← Edge.volume_V]
  refine le_of_tendsto_of_tendsto (.abs (.sub (.comp (Continuous.tendsto (f := H.rank (O.tuple A) (O.tuple A).space) (by unfold rank tupleDiagonals; fun_prop) _)
    (.finset_sup_nhds_apply fun j _ => (O.emb.continuous.tendsto _).comp (tendsto_bump.comp (tendsto_eval_pi F j)))) (area.const_mul c))) (area.const_mul C) ?_
  filter_upwards [(tendsto_pi_nhds.2 fst).eventually h, eventually_all.2 fun j => (fst j).eventually_const_lt (pos j)] with p h q using h q (p · |>.2)

theorem exists_dense (h : Matching e O.X) (wide : room ≤ A.w) : ∃ C, Dense H A e 0 C := by
  refine ⟨(∏ _ : κ, 3 ^ (2 * m)) / (O.tuple A).unit, (eventually_thin O.X).mono fun s thin pos f => ?_⟩
  have u := (O.tuple A).unit_pos.le
  have d {x y : κ ⊕ κ} (n : x ≠ y) := A.framings.disjoint (h.injective.ne n)
  rw [zero_mul, sub_zero, rank, abs_of_nonneg (div_nonneg (exc_nonneg ..) u), div_mul_eq_mul_div, ← prod_mul_distrib]
  refine div_le_div_of_nonneg_right (le_trans (excess_mono₃ (inf_le_of_left_le (Finset.le_inf fun j _ => ?_)) (le_sup_of_le_right le_sup_left)) <|
    (excess_finsetInf (X := fun j => O.emb ((A.frame (e j).a).space ⊓ (A.frame (e j).b).space)) (R := fun j => (A.frame (e j).a).sites ∪ (A.frame (e j).b).sites)
      (fun i j n => .union_left ((d (Sum.inl_injective.ne n)).union_right (d (Sum.inl_ne_inr (b := j))))
        ((d (Sum.inr_ne_inl (a := j))).union_right (d (Sum.inr_injective.ne n))))
      fun j _ => ⟨O.emb.on (Class.inf _ (On.inl (Frame.on_space _)) (On.inr (Frame.on_space _))), O.emb.on (Frame.on_D ..)⟩).trans_le <|
        prod_le_prod₀ (fun _ _ => exc_nonneg ..) fun j _ => ?_) u
  · rw [Hom.map_inf, ← O.frame_space, ← O.frame_space]; exact le_inf (Tuple.space_le ..) (Tuple.space_le ..)
  obtain ⟨g, sub⟩ := h.small j
  let T : Tuple K 𝔾 Lam.Point Bool := ⟨fun b => A.frame (cond b (e j).a (e j).b), A.framings.disjoint.comp_of_injective (Bool.injective_iff.2 (e j).ne.symm)⟩
  rw [O.emb.excess_hom_eq]
  exact (excess_mono₃ (T.le_space.2 (Bool.rec inf_le_right inf_le_left)) le_rfl).trans <| (excess_space_le₂ (S := O.X) (T := T) (a := true) (b := false)
    (fun _ => O.frames_eq.ge (Lam.Framing.frame_mem _)) (fun _ j => (inv_le_iff_one_le_mul₀' rate_pos).1 (wide _ j)) (by simp)
    (supp_simplex (O.X.compact_nhd.isClosed.preimage (continuous_const_mul g)) (((f j).support_smul _).trans (subset_closure.trans (sub.trans interior_subset))))
    ((smul_le_smul_of_nonneg_left (peak_simplex_le ((f j).smul_le (pos j).le)) O.X.bound_pos.le).trans fun _ => thin.bound j)).trans
      (mul_le_of_le_one_right (mul_nonneg (by positivity) (Cell.area_nonneg _)) (rk_le_one _))

variable [S.Smooth] [Tight S] {lift : Gd → G} (onto : ∀ u, O.f (lift u) = u)
include onto

theorem exists_near (off : Disjoint H.sites (⋃ i, R.sites i)) (w : ∀ i, rate • A.w i = base) (v : Fresh S H.sites V fun _ => base + base) (u : κ → Gd) {ε}
    (p : 0 < ε) : ∃ N : κ → Set Gd, (∀ j, N j ∈ 𝓝 (u j)) ∧ ∀ e : κ → Edge ι, (∀ j, (e j).a = π (false, j) ∧ (e j).b = π (true, j)) → (∀ j, (e j).V ⊆ N j) →
      Dense H A e (H.number π V (lift <| u ·)) ε := by
  have one : (1 : Width) ≤ base := fun _ => (inv_le_iff_one_le_mul₀' rate_pos).1 (by norm_num)
  have peak (i : ι) : S.bound • (O.cell H.b i).star.peak ≤ 1 := by simpa using H.slim.peak i
  have lim := (tendsto_pairs π (lift <| u ·) H.countable_sites ⟨off.mono_right (O.sites_subset A), O.tuple_mem A, fun i => (O.width_eq ..).trans (w i)⟩ v
    H.fits_star H.subset (peak · |>.trans one) H.on_source H.on_rels).comp (tendsto_pi.2 fun j => O.tendsto_pull.comp (tendsto_eval_pi (fun _ : κ => 𝔾.thin) j))
  obtain ⟨I, t, mem, near⟩ := mem_pi'.1 (lim.eventually_mem (Metric.closedBall_mem_nhds _ p))
  choose N n δ d thin using fun j => Cell.eventually_thin.1 (mem j)
  choose N' n closed sub using fun j => exists_mem_nhds_isClosed_subset (inter_mem (n j) O.X.nhd_mem)
  refine ⟨fun j => {x | (u j)⁻¹ * x ∈ N' j}, fun j => (continuous_const_mul _).tendsto' _ _ (inv_mul_cancel _) (n j), fun e ends small => ?_⟩
  filter_upwards [pi_Iic_mem_nhds d] with s le pos f
  have supp (j) : ((u j)⁻¹ • simplex (s j • (f j).1)).supp ⊆ N' j := by
    rw [Cell.supp_translate_eq]
    exact fun x h => by simpa using supp_simplex ((closed j).preimage (continuous_const_mul (u j)⁻¹)) (((f j).support_smul _).trans (small j)) h
  have low (j) := peak_simplex_le ((f j).smul_le (pos j).le)
  obtain ⟨ψ, eq⟩ : ∃ ψ : κ → Cell 𝔾, ∀ j, simplex (s j • (f j).1) = ψ j := ⟨_, fun _ => rfl⟩
  simp only [Over.emb_D O fun u => ⟨_, onto u⟩]; simp only [eq, ends] at supp low ⊢
  by_cases! zero : ∃ j, ψ j = 0
  · obtain ⟨j, z⟩ := zero
    rw [prod_eq_zero (mem_univ j) (z ▸ Cell.area_zero), rank, excess_eq_zero₂.2]; · simp
    refine inf_le_of_left_le (le_sup_of_le_right (le_sup_of_le_left (le_sup_of_le (mem_univ j) ?_)))
    rw [z, show O.f.pull 0 = 0 from rfl, Frame.D_zero]; exact le_inf (Tuple.space_le ..) (Tuple.space_le ..)
  have := near (a := fun j => (u j)⁻¹ • ψ j) fun j _ => thin j _ (Cell.peak_pos.1 (by rw [Cell.peak_translate]; exact Cell.peak_pos.2 (zero j)))
    (fun _ h => (sub j (supp j h)).1) fun i => by rw [Cell.peak_translate]; exact (low j i).trans (le j)
  have area (j) : (O.f.pull ((u j)⁻¹ • ψ j)).area = (ψ j).area := by
    rw [← O.f.area_push, O.push_pull fun _ h => (sub j (supp j h)).2, Cell.area_translate]
  have move (j) : lift (u j) • O.f.pull ((u j)⁻¹ • ψ j) = O.f.pull (ψ j) := by simpa only [onto] using smul_pull O.f (lift (u j)) (ψ j)
  have q : 0 < ∏ j, (ψ j).area := prod_pos fun j _ => Cell.area_pos.2 (zero j)
  simp only [Set.mem_ofPred, Function.comp_apply, area, move, hang_star, Metric.mem_closedBall, Real.dist_eq, sup_assoc, sup_comm (hang ..)] at this
  rw [← div_div, div_sub' q.ne', abs_div, abs_of_pos q, div_le_iff₀ q, mul_comm (∏ j, (ψ j).area), inf_comm] at this
  exact this

set_option maxHeartbeats 400000 in
theorem exists_cycle (adic : SteinbergRankThree.Picard.Adic O.emb) (v : Fresh S H.sites V fun _ => base + base) : ∃ χ, IsCycle χ ∧ ∀ τ (π : Bool × κ ≃ ι) p,
    (∀ j, p (j, 0) = π (false, j) ∧ p (j, 1) = π (true, j)) → NearNumbers (push τ χ) p fun u =>
      apex ^ Fintype.card κ * H.number π V fun j => lift ((τ (π (true, j))).h * LeafGroup.toTranslationGroup (u j) * (τ (π (false, j))).h⁻¹) := by
  classical
  have r := rate_pos
  obtain ⟨C, counts⟩ := exists_counts H adic
  obtain ⟨y, eq⟩ : ∃ y : Poly ι, MvPolynomial.aeval C.D y = exp (C.D (canonicalPowerProduct ι 1)) :=
    ⟨∑ k ∈ range (C.nil (canonicalPowerProduct ι 1)).choose, (1 ^ k / k.factorial : ℝ) • .X (canonicalPowerProduct ι 1) ^ k, by simpa using (exp_smul_eq (C.nil (canonicalPowerProduct ι 1)).choose_spec 1).symm⟩
  refine ⟨_, IsCycle.mul_right ⟨Nets.bounded C.top.isLocal, fun {μ ν} h x => by simp [C.same (a := μ) (b := ν) h]⟩ y, fun τ π p ends => ?_⟩
  have div (e) : MvPolynomial.aeval (C.D ∘ pull τ) (divisor e) = Chow.E C ⟨e, τ⟩ := by simp [divisor, Chow.E, pull_twist]; rfl
  choose R A off w using fun k : ι → Fin 2 → ℕ => O.exists_at (w := fun i j => rate⁻¹ + (1 + k i j)) (fun _ _ => by positivity) H.countable_sites
  have key {k e c ε} {α : κ → ℕ} (big : 1 ≤ k) (h : Matching e O.X) (d : Dense H (A k) e c ε) (pos : ∀ j, α j ≠ 0) :=
    map_prod_of_le (C.φ ∘ₗ .mulLeft ℝ (exp (C.D (canonicalPowerProduct ι k)))) (Chow.nil_E C <| e ·) pos <|
      ((d.limit h).and (rank_graphs H (fun u => ⟨_, onto u⟩) (off k) counts big (by simp [w]) h)).mono fun t a q => (a.2 q).subst (motive := (|· - _| ≤ _)) (a.1 q)
  obtain ⟨N, n, small⟩ := eventually_small O.X.nhd_mem τ
  have good {e : κ → Minors.Edge ι} (h : ∀ j, volume (frontier (e j).U) = 0 ∧ (e j).a = π (false, j) ∧ (e j).b = π (true, j)) (s : ∀ j, ∃ u, ∀ g ∈ (e j).U, u⁻¹ * g ∈ N) :
      Matching (⟨e ·, τ⟩) O.X := ⟨by rintro (_ | _) (_ | _) <;> simp [h], fun j => (s j).elim (small _), fun j => Edge.null_V _ (h j).1⟩
  simp only [NearNumbers, ends, push, MvPolynomial.aeval_rename, LinearMap.comp_apply, LinearMap.mulRight_apply, AlgHom.toLinearMap_apply, map_mul, map_prod, map_pow, div, eq, mul_comm _ (exp _)]
  refine ⟨fun u ε pos => ?_, N, n, fun e h s q mem α lo hi => ?_⟩
  · have a := abs_pos.2 (pow_ne_zero (Fintype.card κ) apex_ne_zero)
    obtain ⟨M, k, near⟩ := exists_near H (A := A 1) π onto (off 1) (fun _ => by ext; simp [w, base]) v
      (fun j => (τ (π (true, j))).h * LeafGroup.toTranslationGroup (u j) * (τ (π (false, j))).h⁻¹) (div_pos pos a)
    refine ⟨_, fun j => inter_mem (((LeafGroup.continuous_groupInclusion.const_mul _).mul_const _).tendsto _ (k j))
      ((continuous_const_mul _).tendsto' _ _ (inv_mul_cancel (u j)) n), fun e h s => ?_⟩
    exact abs_sub_apex_le ((key (k := 1) (α := fun _ => 2 * m) le_rfl (good h fun j => ⟨u j, fun _ m => (s j m).2⟩) 
      (near _ (h · |>.2) fun j => Set.image_subset_iff.2 fun _ m => by simpa only [Set.mem_preimage, Edge.graphTranslate, h] using (s j m).1) (by simp [NeZero.ne m])).2 fun _ => rfl)
  refine Chow.eq_zero_of_canons C τ (fun k big => ?_) mem
  exact (exists_dense H (A := A k) (good h s) (w _ ▸ fun _ _ => le_add_of_nonneg_right (by positivity))).elim fun _ d =>
    (key big (good h s) d fun j => Nat.ne_of_gt (lo j).1).1 hi

end HilbertCount
end SteinbergForms.Minors.Modules.TranslatedGraphModules
