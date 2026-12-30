import Gln.GaussianModel.SteinbergRankThree.Frobenius.Defs
import Gln.GaussianModel.SteinbergRankThree.Frobenius.LightCone
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.VarietyTheory

namespace SteinbergRankThree.Frobenius
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Hodge Hodge.Variety

section
variable {F : Lin} [Tensor F] {k : SubField F} {Q : F.Sub Unit} {X Y Z : Sys F} {c c' δ δ' : ℝ}

def HasNearIdentification (k : SubField F) (c δ : ℝ) (X Y : Sys F) : Prop :=
  ∃ (N A D N' A' : _) (f : F.Map Unit Unit), sys N A = X ∧ sys N' A' = Y ∧ k D ∧ k f.graph ∧ D ≤ N ∧ exc N D ≤ c * X.rank ∧ exc D A = X.rank ∧
    Y.rank = X.rank ∧ f.image D ≤ N' ∧ dist (D ⊓ A) (D ⊓ f.preimage A') ≤ δ * X.rank

theorem HasNearIdentification.mono (h : HasNearIdentification k c δ X Y) (l : c ≤ c') (l' : δ ≤ δ') : HasNearIdentification k c' δ' X Y := by
  obtain ⟨N, A, D, N', A', f, x, y, d, g, le, a, r, r', i, b⟩ := h
  have := X.rank_nonneg
  exact ⟨N, A, D, N', A', f, x, y, d, g, le, by grw [a, l], r, r', i, by grw [b, l']⟩

theorem exists_hasNearIdentification (q : k Q) (z : Q ≠ ⊥) (s : Y.IsSub k (X * sys Q ⊥)) (r : Y.rank = (X * sys Q ⊥).rank)
    (l : (X * sys Q ⊥).size - Y.size ≤ c * Y.rank) (h : MapsInto k δ Y Z) :
    ∃ Q Q', k Q ∧ k Q' ∧ Q ≠ ⊥ ∧ Q' ≠ ⊥ ∧ HasNearIdentification k c δ (X * sys Q ⊥) (Z * sys Q' ⊥) := by
  obtain ⟨Q₁, Q', C, A, N', A', f, q₁, q', z₁, z', e, e', m, i, r', d⟩ := h
  obtain ⟨Q₂, q₂, z₂, p⟩ := Sys.exists_const_mul q z q₁ z₁
  obtain ⟨C₀, N, A₀, kC, le, a, b⟩ := s.mul_right (M := sys Q₁ ⊥) (by simpa)
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 (a.trans e.symm)
  have rank : (X * sys Q ⊥ * sys Q₁ ⊥).rank = exc (perm g C₀) (perm g A₀) := by rw [← Sys.rank_sys, e, Sys.rank_mul, ← r, Sys.rank_mul]
  refine ⟨Q₂, Q', q₂, q', z₂, z', ?_⟩
  rw [← p, ← mul_assoc]
  refine ⟨perm g N, perm g A₀, _, N', A', f, by simpa, e', k.perm_mem g kC, m, (perm g).mono le, ?_, rank.symm,
    by rw [rank, r', ← e', Sys.rank_sys], i, rank ▸ d⟩
  rw [(perm g).excess_hom_eq, excess_of_ge₂ le, ← Sys.size_sys N A₀, ← Sys.size_sys C₀ A₀, a, b, Sys.size_mul, Sys.size_mul Y, Sys.rank_mul, ← r, ← sub_mul]
  grw [l]; exacts [by simp [mul_assoc], by simp]

end

theorem finite_mul_const {F : Lin} [Tensor F] [Complete F] {V : Hodge.Variety F} {P : Sys F} {Q} (p : V.Finite P) (q : V.const Q) (z : Q ≠ ⊥) :
    V.Finite (P * sys Q ⊥) ∧ V.cls (P * sys Q ⊥) = V.cls P ∧ ∀ Λ ≥ 0, (P * sys Q ⊥).hull V.const Λ = P.hull V.const Λ := by
  have o : (sys Q ⊥).Over V.const V.const := Sys.over_const q z
  exact ⟨p.mul (.const o), by rw [cls_mul p (.const o), cls_const o, add_zero], fun _ => Sys.hull_mul_const V.polarised_const_rich p.over.source o⟩

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes}

variable (𝒞) in
theorem exists_good_big : ∃ F, 𝒞.Good F ∧ 0 < 𝒞.V.cls F ⬝ 𝒞.V.cls F := by
  obtain ⟨_, h, F, g, t, -, rfl⟩ := mem_closure_iff_nhds.1 𝒞.nef _ (eventually_timelike 𝒞.timelike)
  exact ⟨F, g, pos_of_mul_pos_right (by simpa [mul_assoc] using h.1) (mul_self_nonneg t)⟩

theorem exists_pad {ι : Type} [Finite ι] {X Y : Sys 𝓕.Fn} {N : ι → Sys 𝓕.Fn} (x : 𝒞.Good X) (y : 𝒞.Good Y) (n : ∀ i, 𝒞.Good (N i))
    (l : InForwardCone (𝒞.V.cls Y - 𝒞.V.cls X)) {ε : ℝ} (e : 0 < ε) : ∃ level ≠ 0, ∃ C > 0, ∀ δ > 0, ∃ᶠ m : ℕ in atTop, ∃ P P', ∃ κ > 0,
      𝒞.Good P ∧ 𝓕.AtLevel level P ∧ 𝒞.Good P' ∧ InForwardCone ((ε * m) • 𝒞.H - 𝒞.V.cls P') ∧ (1 - δ) * κ < P.hull 𝓕.const.range κ ∧
        (∀ i, (P * N i ^ m).hull 𝓕.const.range (C * κ / δ) < C * κ) ∧ HasNearIdentification 𝓕.const.range (δ * κ) δ (P * X ^ m) (P' * Y ^ m) := by
  obtain ⟨F, f, v0⟩ := exists_good_big 𝒞
  obtain ⟨V, j, const, dot, fin, level, level0, stage⟩ := 𝒞.stage (X := Sum.elim ![X, Y, F] N) (by simp [Fin.forall_fin_succ, x, y, f, n])
  replace ⟨x, y, f, n⟩ : V.Finite X ∧ V.Finite Y ∧ V.Finite F ∧ ∀ i, V.Finite (N i) := ⟨fin (.inl 0), fin (.inl 1), fin (.inl 2), (fin <| .inr ·)⟩
  have cls {G} (h : V.Finite G) := (stage G h).2.2.1.symm
  rw [inForwardCone_iff ((nef_cls F).timelike v0), cls x, cls y, cls f, ← map_sub, dot, dot] at l
  rw [cls f, dot] at v0
  have t := (nef_cls F).timelike v0
  rw [← inForwardCone_iff t] at l
  have vol := hasVolume f
  generalize V.cls F ⬝ V.cls F = v at v0 vol
  obtain ⟨a, norm⟩ := V.exists_norm_cls_le
  obtain ⟨b, width⟩ := V.pad_width
  obtain ⟨r, r0, ball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (eventually_timelike 𝒞.timelike)
  obtain ⟨q, large⟩ := exists_nat_gt (‖j‖ * (|a * b| + 2 * ‖V.cls F‖) / (ε * r))
  have q0 : 0 < q := Nat.cast_pos.1 (large.trans_le' (by positivity))
  rw [div_lt_iff₀ (by positivity)] at large
  obtain ⟨B, B0, bound⟩ := ((eventually_gt_atTop 0).and
    (eventually_all.2 fun i => eventually_gt_atTop (V.cls (N i ^ q * F) ⬝ V.cls (N i ^ q * F) + 1))).exists
  refine ⟨level, level0, B / v, by positivity, fun δ d => ?_⟩
  have cx : V.cls (X ^ q * F) = (q : ℝ) • V.cls X + V.cls F := by rw [cls_mul (x.pow q) f, Variety.cls_pow x]
  have maps := frequently_mapsInto ((x.pow q).mul f) ((y.pow q).mul (f.pow 2))
    (cx ▸ (((inForwardCone_iff t).2 ⟨cls_dot_nonneg X X, cls_dot_nonneg F X⟩).smul q.cast_nonneg |>.timelike_add t).1) (by
      convert (l.smul q.cast_nonneg).timelike_add t using 1
      rw [cx, cls_mul (y.pow q) (f.pow 2), Variety.cls_pow y, Variety.cls_pow f]; module) (lt_min d (mul_pos d v0))
  have high i := hasVolume (((n i).pow q).mul f) (B / δ) (by positivity) 1 one_pos
  obtain ⟨η, maps, low, high, η0, η1⟩ := (maps.and ((vol v v0.le (δ * v / 2) (by positivity)).and
    ((eventually_all.2 high).and (Ioc_mem_nhdsGT one_pos)))).exists
  refine (tendsto_id.const_mul_atTop' q0).frequently (maps.mp ?_)
  filter_upwards [low, eventually_all.2 high, eventually_gt_atTop 0] with m low high m0 maps
  have w0 : 0 < η * m := by positivity
  have := V.pads_neBot w0
  obtain ⟨⟨p, κ⟩, ⟨w, κ0 : 0 < κ⟩, low, high, _, _, k, z, sub, rank, size, into⟩ :=
    ((width _ w0).and (low.and ((eventually_all.2 high).and maps))).exists
  obtain ⟨Q, Q', k, k', z, z', roof⟩ := exists_hasNearIdentification k z sub rank size into
  have g {G} (h : V.Finite G) : V.Finite (p * G ^ m) := .mul (.of_width w) (h.pow m)
  obtain ⟨gP, -, hP⟩ := finite_mul_const (g f) k z
  obtain ⟨gP', cP', -⟩ := finite_mul_const (g (f.pow 2)) k' z'
  have u : 0 < κ * m ^ 2 := by positivity
  rw [← 𝒞.const_eq, ← const]
  dsimp only [id] at w low high roof ⊢
  refine ⟨_, _, κ * m ^ 2 * v, by positivity, (stage _ gP).1, (stage _ gP).2.2.2, (stage _ gP').1, ?_, ?_, fun i => ?_, ?_⟩
  · have s : 0 < ε * (q * m : ℕ) := by positivity
    rw [cls gP', cP', ← smul_inv_smul₀ s.ne' (j _), ← smul_sub]
    refine (inForwardCone_of_timelike (ball ?_)).smul s.le
    have small : ‖V.cls p‖ ≤ |a * b| * m := by grw [norm _ _ w, ← mul_assoc, le_abs_self (a * b), η1, one_mul]
    rw [Metric.mem_closedBall, dist_self_sub_left, norm_smul_of_nonneg (by positivity), inv_mul_le_iff₀ s, ← pow_mul,
      cls_mul (.of_width w) (f.pow _), Variety.cls_pow f]
    grw [j.le_opNorm, norm_add_le, small, norm_smul_of_nonneg (Nat.cast_nonneg _)]
    push_cast; linarith [mul_le_mul_of_nonneg_right large.le m.cast_nonneg]
  · rw [hP _ (by positivity)]
    have := (le_div_iff₀ u).1 (le_sub_iff_add_le.1 (abs_le.1 low).1)
    rw [min_self] at this
    linarith [mul_pos u (mul_pos d v0)]
  · rw [show p * F ^ m * sys Q ⊥ * N i ^ (q * m) = p * (N i ^ q * F) ^ m * sys Q ⊥ by rw [mul_pow, pow_mul]; ac_rfl,
      show B / v * (κ * m ^ 2 * v) = κ * m ^ 2 * B by field_simp, mul_div_assoc,
      (finite_mul_const (g (((n i).pow q).mul f)) k z).2.2 _ (by positivity), ← div_lt_iff₀' u]
    have := (abs_le.1 (high i)).2
    grw [min_le_left] at this
    linarith [bound i]
  · convert roof.mono (c' := δ * (κ * m ^ 2 * v)) (by grw [min_le_right]; exact le_of_eq (by ring)) (min_le_left ..) using 1 <;>
      rw [mul_pow, pow_mul] <;> ac_rfl

end SteinbergRankThree.Frobenius
