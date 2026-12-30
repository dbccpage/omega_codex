import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Degree
import Gln.GaussianModel.MaassForms.RichFields.HallStatement
import Gln.GaussianModel.MaassForms.RichFields.Subfield

noncomputable section

namespace SteinbergRankThree.Hodge.Fixed
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hulls

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {k F : SubField Ω} {k' : SubField Ω'} {N A P D J B : Ω.Sub Unit}
  {R : Set Site} {t Λ L ε : ℝ} {G X : Sys Ω}

theorem raw_mul_le_of_isPetridis (h : IsPetridis k R (t * exc P D) N P J B) (r : k.Rich) (a : On Rᶜ A) (d : On R D) (kp : k P) (kj : k J) (t0 : 0 ≤ t)
    {M : Sys Ω} (km : k M.source) (l : 0 ≤ Λ) :
      (sys B A * M * sys P D).raw k (t * Λ) ≤ t * (exc P D * (sys B A * M).raw k Λ + Λ * (exc J (A ⊔ D) * M.rank)) := by
  obtain ⟨S, c, s, b, a', j⟩ := Site.exists_large ((Site.eventually_subset h.countable).and ((eventually_on B).and ((eventually_on A).and (eventually_on J))))
  obtain ⟨M, E, T, -, dj, m, e, rfl⟩ := M.exists_off c
  replace m := On.compl m dj; replace e := On.compl e dj
  rw [Sys.source_mem_sys] at km
  have p : On Rᶜᶜ P := by simpa using h.on_factor
  have d' : On Rᶜᶜ D := by simpa using d
  have n : On Rᶜ (B ⊓ M) := Class.inf _ h.off (On.mono m (by gcongr))
  have o : On Rᶜ (A ⊔ E) := Class.sup _ a (On.mono e (by gcongr))
  obtain ⟨Y, i, y⟩ : ∃ Y, IsMinimiser k Λ (B ⊓ M) (A ⊔ E) Y ∧ On Rᶜ Y := ⟨_, isMinimiser (k.inf h.mem km) l _, on_minimiser l n o⟩
  rw [sys_mul b a' m e, sys_mul n o p d', Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys, i.eq]
  refine (rawHull_le (K := M ⊓ (J ⊔ Y ⊓ P)) (by positivity) (k.inf km (k.sup kj (k.inf i.mem kp)))).trans ?_
  grw [excess_inf_right_of_le₂ (inf_le_left.trans inf_le_right), h.exc_le_petridis r s b j km m i.mem y,
    ← inf_sup_assoc_of_le J (inf_le_left.trans (i.le.trans inf_le_right)), excess_sup_le₂, excess_inf_sup_of_on_compl₂ y o p d', inf_comm M, sup_right_comm,
    excess_inf_sup_of_on_compl₂ j (Class.sup _ a' (On.mono d s)) m e]
  linarith

variable (σ : PartialFieldEmb F Ω') (le : k ≤ F) (into : ∀ K : Ω.Sub Unit, k K → k' (σ K))
include le into

theorem isPetridis_map (h : IsPetridis k R t N P J B) (kp : k P) (kj : k J) : IsPetridis k' R t (σ B) (σ P) (σ J) (σ B) := by
  have p : On R (σ P) := σ.toPPoint.on (le kp) h.on_factor
  have b : On Rᶜ (σ B) := σ.toPPoint.on (le h.mem) h.off
  refine ⟨h.countable, p, into _ h.mem, le_rfl, b, fun {Y} _ l y => ?_⟩
  obtain c | c := le_total (rk (σ P)) t
  · have := excess_triangle₄ (σ B ⊓ σ P) (Y ⊓ σ P) (σ J)
    rw [excess_of_ge₂ (inf_le_inf_right _ l), (On.indep_compl p b).symm.rk_inf, (On.indep_compl p y).symm.rk_inf] at this
    linarith [mul_le_mul_of_nonneg_right c (sub_nonneg.2 (rk_mono l))]
  have hi := hallRank_le (J := σ J) p b c y l
  have lo : exc (B ⊓ P) J ≤ hallRank R P t B J := by
    rw [hallRank, Lin.Sub.pow_unit]; linarith [h.min (Y := hallSub R P t B J) (hallSub_mem kp h.mem kj) (hallSub_le.trans h.le) (hallSub_off h.off)]
  suffices exc (σ B ⊓ σ P) (σ J) ≤ hallRank R (σ P) t (σ B) (σ J) by rw [Lin.Sub.pow_unit] at hi; linarith
  obtain ⟨B, rfl⟩ := F.exists_incl (le h.mem)
  obtain ⟨P, rfl⟩ := F.exists_incl (le kp)
  obtain ⟨J, rfl⟩ := F.exists_incl (le kj)
  simp only [← σ.after_apply F.incl fun _ _ => F.incl_mem]
  rw [SitedFieldEmbedding.hallRank_eq, ← GaussianFoundations.Hom.map_inf, Emb.excess_hom_eq] at lo ⊢
  exact lo

theorem exists_share (r : k.Rich) (r' : k'.Rich) (g : G.Over k F) (x : X.Over k F) (t0 : 0 ≤ t) (L0 : 0 < L) :
    ∃ s c, t * c ≤ (G * X).hull k L ∧
      (∀ v ≥ 0, G.hull k v ≤ c + v * s ∧ (t - 1) * c + G.hull k v ≤ (G * X).hull k L + v * ((G * X).hull k L / L)) ∧
      ∀ (M : Sys Ω') (v Λ : ℝ), M.Over k' ⊤ → 0 ≤ v → v ≤ Λ → s * ((X.map σ.toPPoint * M).hull k' (t * Λ) - t * v) ≤
        t * ((G.map σ.toPPoint * M).hull k' Λ - (G.map σ.toPPoint * M).hull k' v + Λ * ((G * X).hull k L / L)) := by
  have g' := g.map (F' := ⊤) σ le into (by simp)
  have x' := x.map (F' := ⊤) σ le into (by simp)
  have eu := (g.mul x).raw_eq_rank_mul_hull L
  generalize (G * X).hull k L = u at *
  obtain ⟨P, D, N, A, R, c, p, d, n, a, rfl, rfl⟩ := X.exists_pair G
  obtain ⟨kn, fa, g0⟩ := Sys.over_sys.1 g
  obtain ⟨kp, fd, x0⟩ := Sys.over_sys.1 x
  have mul {N} (n : On Rᶜ N) := sys_mul_of_disjoint disjoint_compl_left n a p d
  obtain ⟨J, j⟩ : ∃ J, IsMinimiser k L (N ⊓ P) (A ⊔ D) J := ⟨_, isMinimiser (k.inf kn kp) L0.le _⟩
  rw [Sys.rank_mul, mul n, Sys.raw_sys_eq_unnormalisedHull, j.eq, Sys.rank_sys, Sys.rank_sys] at eu
  obtain ⟨B, h, -⟩ := exists_isPetridis k (mul_nonneg t0 x0.le) c p N J
  have small : exc J (A ⊔ D) ≤ exc N A * exc P D * (u / L) := by rw [← mul_div_assoc, le_div_iff₀ L0]; linarith [exc_nonneg (N ⊓ P) J]
  obtain ⟨s, es⟩ : ∃ s, exc B A = s * exc N A := ⟨_, (div_mul_cancel₀ _ g0.ne').symm⟩
  obtain ⟨c, ec⟩ : ∃ c, exc N B = c * exc N A := ⟨_, (div_mul_cancel₀ _ g0.ne').symm⟩
  have cost : t * exc P D * (c * exc N A) + exc (B ⊓ P) J ≤ exc N A * exc P D * u := by
    rw [← ec, excess_of_ge₂ h.le]; linarith [h.min kn le_rfl n, mul_nonneg L0.le (exc_nonneg J (A ⊔ D))]
  refine ⟨s, c, le_of_mul_le_mul_left (by linarith [exc_nonneg (B ⊓ P) J]) (mul_pos g0 x0), fun v v0 => ?_, fun M v Λ m v0 l => ?_⟩
  · have e := g.raw_eq_rank_mul_hull v
    have h₁ := rawHull_le (N := N) (A := A) v0 h.mem
    have h₂ := mul_le_mul_of_nonneg_right (rawHull_le_add_excess (k := k) v0 N B A) x0.le
    have h₃ := Sys.unnormalizedHull_le_mul (X := sys B A) r (by simpa using h.mem) x.source v0
    have h₄ := rawHull_le (N := B ⊓ P) (A := A ⊔ D) v0 j.mem
    simp only [mul h.off, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys] at e h₃
    simp only [e, es, ec] at h₁ h₂
    grw [small] at h₄
    exact ⟨le_of_mul_le_mul_left (by linarith) g0, le_of_mul_le_mul_left (by linarith) (mul_pos g0 x0)⟩
  have l0 := v0.trans l
  rw [Sys.map_sys _ (le kn) fa] at g' ⊢; rw [Sys.map_sys _ (le kp) fd] at x' ⊢
  change (sys (σ N) (σ A)).Over k' ⊤ at g'; change (sys (σ P) (σ D)).Over k' ⊤ at x'
  change s * ((sys (σ P) (σ D) * M).hull k' _ - _) ≤ t * ((sys (σ N) (σ A) * M).hull k' _ - (sys (σ N) (σ A) * M).hull k' _ + _)
  have h' := isPetridis_map σ le into h kp j.mem
  rw [← σ.exc_apply_apply (le kp) fd] at h'
  have sub := (Sys.isSub_sys h'.mem (show σ B ≤ σ N from σ.toPPoint.mono (le h.mem) (le kn) h.le) (σ A)).mul_right m.source
  have h₁ := raw_mul_le_of_isPetridis (A := σ A) h' r' (σ.toPPoint.on fa a) (σ.toPPoint.on fd d) (into _ kp) (into _ j.mem) t0 m.source l0
  have h₂ := sub_le_iff_le_add.1 (sub.unnormalisedHull_sub_le (g'.mul m).source v0 l)
  have m0 := m.pos
  have := exc_nonneg (σ P) (σ D)
  rw [mul_assoc, mul_comm M, mul_comm (sys (σ B) _)] at h₁
  grw [← Sys.unnormalizedHull_le_mul r' (x'.mul m).source (by simpa using h'.mem) (by positivity), h₂, Sys.raw_le_mul_rank sub.source v0, ← σ.map_sup fa fd,
    σ.exc_apply_apply (le j.mem) (Class.sup _ fa fd), small] at h₁
  simp only [(x'.mul m).raw_eq_rank_mul_hull, (g'.mul m).raw_eq_rank_mul_hull, Sys.rank_mul, Sys.rank_sys, σ.exc_apply_apply (le kp) fd, σ.exc_apply_apply (le kn) fa, σ.exc_apply_apply (le h.mem) fa, es] at h₁
  exact le_of_mul_le_mul_left (by linarith) (mul_pos (mul_pos g0 x0) m0)

theorem hull_map_le (r : k.Rich) (r' : k'.Rich) (g : G.Over k F) (x : X.Over k F) {M : Sys Ω'} (m : M.Over k' ⊤) {κ κ' v w : ℝ} (t0 : 0 < t) (L0 : 0 < L)
    (p : 0 < κ) (p' : 0 < κ') (v0 : 0 < v) (w0 : 0 ≤ w) (l : w ≤ Λ) (a : 0 ≤ (M * X.map σ.toPPoint).hull k' (κ' * (t * Λ)) / κ' - t * w) :
      (G.hull k (κ * v) / κ - (G * X).hull k (κ * L) / κ / t) * ((M * X.map σ.toPPoint).hull k' (κ' * (t * Λ)) / κ' - t * w) ≤
        v * (t * ((M * G.map σ.toPPoint).hull k' (κ' * Λ) / κ' - (M * G.map σ.toPPoint).hull k' (κ' * w) / κ' + Λ * ((G * X).hull k (κ * L) / κ / L))) := by
  obtain ⟨s, c, h₁, h₂, h₃⟩ := exists_share σ le into r r' g x t0.le (mul_pos p L0)
  replace h₃ := h₃ M (κ' * w) (κ' * Λ) m (by positivity) (by gcongr)
  rw [mul_comm _ M, mul_comm _ M, mul_left_comm t κ'] at h₃
  have : G.hull k (κ * v) / κ - (G * X).hull k (κ * L) / κ / t ≤ v * s := by grw [(h₂ _ (mul_pos p v0).le).1, ← h₁]; field_simp; simp
  grw [this, mul_assoc]; gcongr v * ?_
  generalize (G * X).hull k (κ * L) = u, (M * X.map σ.toPPoint).hull k' (κ' * (t * Λ)) = b at *
  refine le_of_mul_le_mul_left ((h₃.trans_eq' ?_).trans_eq ?_) p' <;> field_simp

omit le into

theorem exists_covers_map (V : Polarised Ω) (σ : PartialFieldEmb V.field Ω') (into : ∀ K : Ω.Sub Unit, V.const K → k' (σ K)) (r : k'.Rich) (e : 0 < ε) :
    ∃ δ > 0, ∃ C > 0, ∀ X, ∀ w > 0, V.Narrow X w δ → ∃ G, V.Width G (C * w) ∧ Sys.Covers k' ε (G.map σ.toPPoint) (X.map σ.toPPoint) := by
  obtain ⟨θ, t0, t1, te⟩ : ∃ θ > 0, θ ≤ 1 ∧ θ ≤ ε / 26 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨C, c⟩ := V.pad_width
  refine ⟨θ ^ 4, by positivity, max C 1 / θ ^ 6, by positivity, fun X w w0 ⟨x, Z, z, cov⟩ => ?_⟩
  obtain ⟨η, n, rfl⟩ : ∃ η > 0, η * θ ^ 6 = w := ⟨w / θ ^ 6, by positivity, by field_simp⟩
  have := V.pads_neBot n
  obtain ⟨_, b⟩ := (V.bound (σ := θ ^ 4) (Λ := η ^ 2 / θ ^ 2) 0 z n n (by positivity) (pow_le_one₀ t0.le t1) (by positivity)).exists
  obtain ⟨⟨G, κ⟩, b, f, g, k⟩ := (b.and ((V.full (δ := η ^ 2 * θ ^ 2) n (by positivity)).and (c η n))).exists
  dsimp only at b f g k
  refine ⟨G, V.width_mono g (by field_simp; exact le_max_left ..), fun M m Λ l => ?_⟩
  replace g := V.width_over g
  have t2 : θ ^ 2 ≤ θ := by nlinarith
  have t4 : θ ^ 4 ≤ θ ^ 2 := pow_le_pow_of_le_one t0.le t1 (by simp)
  obtain ⟨v, v0, f, b⟩ : ∃ v > 0, v * (1 - θ ^ 2) ≤ G.hull V.const v ∧ (G * X).hull V.const (v / θ ^ 2) ≤ v * (1 + 5 * θ ^ 2) := by
    refine ⟨κ * η ^ 2, by positivity, by linarith, ?_⟩
    rw [pow_zero, mul_one] at b
    grw [(cov.mul_left g).hull_le (by positivity), mul_div_assoc, b]
    simp only [Nat.cast_zero, zero_mul, add_zero]; field_simp; linarith
  obtain ⟨s, c, -, h, k⟩ := exists_share (t := 1 + θ) (L := v / θ ^ 2) σ V.le into V.polarised_const_rich r g x (by positivity) (by positivity)
  obtain ⟨h₁, h₂⟩ := h v v0.le
  replace k := k M 0 Λ m le_rfl l
  have d : (G * X).hull V.const (v / θ ^ 2) / (v / θ ^ 2) ≤ 6 * θ ^ 2 := by grw [b]; field_simp; linarith
  grw [d] at k h₂
  have c1 : c ≤ 12 * θ * v := le_of_mul_le_mul_left (by linarith) t0
  have s1 : 1 - 13 * θ ≤ s := le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left t2 v0.le]) v0
  have x1 := ((x.map (F' := ⊤) σ V.le into (by simp)).mul m).hull_le l
  have g1 := ((g.map (F' := ⊤) σ V.le into (by simp)).mul m).hull_le l
  have g0 := Sys.hull_nonneg (X := G.map σ.toPPoint * M) (k := k') l
  replace te := mul_le_mul_of_nonneg_left te l
  obtain s0 | s0 := le_total s 0
  · linarith [mul_le_mul_of_nonneg_left (s1.trans s0) l]
  simp only [mul_zero, Sys.hull_zero, sub_zero] at k
  grw [← Sys.hull_mono l (le_mul_of_one_le_left l (le_add_of_nonneg_right t0.le)), ← mul_le_mul_of_nonneg_right s1 (Sys.hull_nonneg l), t2] at k
  linarith [mul_le_mul_of_nonneg_left x1 t0.le, mul_le_mul_of_nonneg_left g1 t0.le, mul_le_mul_of_nonneg_left t2 l]

end SteinbergRankThree.Hodge.Fixed
