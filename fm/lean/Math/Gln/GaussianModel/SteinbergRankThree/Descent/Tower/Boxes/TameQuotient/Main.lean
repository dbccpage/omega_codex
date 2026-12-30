import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.TameQuotient.KernelSlopeBound
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.Main

noncomputable section
namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Hodge.Variety
open RankTwoForms (Fun)
variable {G : HaarGroup} {B : Base G} (R : B.Ruling) {L : RankTwoForms.Ground} {u : ℕ → ℕ} {X : Sys B.Ω} {C K : B.Ω.Sub Unit} {T : Frame B.Ω G B.P} {α : Profile G} {ε : ℝ}
namespace Ruling

theorem rational_lift (x : B.V.Finite X) (f : R.ground.Hom L) (top : Tendsto u (hyperfilter ℕ) atTop) : (L.scaled u).Rational (R.lift f u X) :=
  ⟨R.over_lift x.over f u, fun i => by simpa only [R.tilt_lift x.over f top i (Nat.cast_nonneg _)] using (R.rational_emb x).1.bdd i⟩

theorem deg_lift (x : B.V.Finite X) (f : R.ground.Hom L) (top : Tendsto u (hyperfilter ℕ) atTop) (i) :
    (L.scaled u).deg (R.lift f u X) i = R.N (1 - i) ⬝ B.V.cls X := (R.deg_lift_eq x.over f top i).trans ((R.rational_emb x).2 i)

theorem exists_le_tilt (x : B.V.Finite (sys C K)) (e : 0 < ε) : ∃ τ ≥ 0, ∃ c > 0, ∀ A, K ≤ A → B.V.Finite (sys C A) → exc C K ≤ exc C A + c →
    ∀ (L : RankTwoForms.Ground) (f : R.ground.Hom L) u, Tendsto u (hyperfilter ℕ) atTop → ∀ i,
      R.N (1 - i) ⬝ B.V.cls (sys C K) ≤ (L.scaled u).tilt (R.lift f u (sys C A)) i τ + ε := by
  have ⟨r, d⟩ := R.rational_emb x
  obtain ⟨τ, t, near⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => (r.tendsto_deg i).eventually_const_le (sub_lt_self _ (half_pos e)))).exists
  obtain ⟨c, k : B.v.field K, p⟩ := Sys.over_sys.1 x.over
  refine ⟨τ, t.le, ε / (4 * τ) * exc C K, by positivity, fun A l y small L f u top i => ?_⟩
  obtain ⟨-, a : B.v.field A, q⟩ := Sys.over_sys.1 y.over
  have k' : B.v.field (C ⊓ K) := Class.inf _ (B.V.le c) k
  have a' : B.v.field (C ⊓ A) := Class.inf _ (B.V.le c) a
  have gap : dist (C ⊓ K) (C ⊓ A) ≤ ε / (4 * τ) * exc C K := by
    rw [dist_eq_excess_add_excess, excess_eq_zero₂.2 (inf_le_inf_left C l), excess_of_ge₂ (inf_le_inf_left C l)]
    linarith [excess_eq_rank_sub_rank_inf₂ C K, excess_eq_rank_sub_rank_inf₂ C A]
  have move := Norms.skewHt_le_add t.le t.le ((R.surf.V.height i).emb (R.emb (C ⊓ K))) ((R.surf.V.height i).emb (R.emb (C ⊓ A)))
  grw [Norms.skewHt_self, Norms.skewHt_self, (R.surf.V.height i).emb.dist_eq (R.field_emb k') (R.field_emb a'), R.emb.dist_eq k' a', gap] at move
  grw [R.tilt_lift y.over f top i t.le, ← d, sub_le_iff_le_add.1 (near i), Varieties.Sheaf.tilt_family, Varieties.Sheaf.tilt_family, R.tilt_emb c k, R.tilt_emb c a,
    move, ← div_le_div_of_nonneg_left (tiltHt_nonneg t.le _) q (show exc C A ≤ exc C K by gcongr)]
  field_simp; linarith

theorem fixed_iff (x : X.Over B.V.const B.V.field) : R.surf.Fixed (X.map R.emb.toPPoint) ↔ B.V.Finite X := by
  let σ := same (B := B.self) R B.self.id (.refl R.surf)
  have e {A : B.Ω.Sub Unit} (a : B.v.field A) : σ.emb A = R.emb A := by
    have := same_fn (B := B.self) R B.self.id (.refl R.surf) a
    rw [Over.Hom.fn_id (B := B.self) a] at this
    obtain ⟨Y, -, e⟩ := exists_ultralimit_eq (R.emb A)
    exact this.trans (by rw [← e]; simp)
  obtain ⟨M, A, rfl⟩ := X.exists_rep
  obtain ⟨m, a, -⟩ := Sys.over_sys.1 x
  refine (iff_of_eq (congrArg _ ?_)).trans (σ.fixed x)
  exact (Sys.map_sys _ (B.V.le m) a).trans ((Sys.map_sys _ (B.V.le m) a).trans (congrArg₂ sys (e (B.V.le m)) (e a))).symm

theorem upperLe_lift {b} (x : X.Over B.V.const B.V.field) (h : R.surf.V.family.UpperLe (fun _ => X.map R.emb.toPPoint) b) (f : R.ground.Hom L)
    (top : Tendsto u (hyperfilter ℕ) atTop) : (L.scaled u).UpperLe (R.lift f u X) b := by
  refine ⟨R.rational_lift ((R.fixed_iff x).1 h.rational) f top, h.nonneg, fun r p => (congrArg _ (intervalIntegral.integral_congr fun t m => ?_)).trans_le (h.le r p)⟩
  simp only [← Varieties.sideTail_true, R.sideTail_lift x f top _ _ (Set.uIcc_of_le p ▸ m).1]

theorem exists_tame (m : T ∈ B.v.frames) (fits : B.S.Fits T α) (_small : B.S.nhd ∈ 𝓝ˢ (tsupport α)) (_wide : B.S.bound * α.peak < T.width) (ne : α ≠ 0)
    (e : 0 < ε) : letI K := T.K B.v.pt α
    ∃ (A : _) (b : ℝ), K ≤ A ∧ A ≤ T.space ∧ B.V.Finite (sys T.space A) ∧ 1 ≤ b ∧ exc A K * b ^ 2 ≤ ε ∧
      (∀ i, R.N i ⬝ B.V.chern (sys T.space A) ≤ R.N i ⬝ B.V.chern (sys T.space K) + ε) ∧
      ∀ C ≤ T.space, B.v.const C → exc T.space K ≤ 4 * exc C A → ∀ (L : RankTwoForms.Ground) (f : R.ground.Hom L) u, Tendsto u (hyperfilter ℕ) atTop →
        (L.scaled u).UpperLe (R.lift f u (sys C A)) b := by
  have h : B.v.tower.Fits T α := ⟨m, fits, by simp, ne⟩
  obtain ⟨c, k : B.v.field (T.K B.v.pt α), p⟩ := Sys.over_sys.1 h.over
  have n : B.v.field T.space := B.V.le c
  have le := T.K_le B.v.pt α
  obtain ⟨A, ⟨l, l'⟩, b, one, s, small, low, upper⟩ := Tame.exists_tame (R.subsheaf_emb h.finite le) (R.const_emb c) (R.emb.mono k n le)
    (fun _ => R.ht_kernel_le h) (div_pos p four_pos) (lt_min e (half_pos p))
  obtain ⟨field, bdl⟩ := Varieties.subsheaf_family_iff.1 s
  obtain ⟨A, a, rfl⟩ := R.field_iff.1 field
  have above := excess_eq_zero₂.1 ((R.emb.exc_apply_apply k a).symm.trans (excess_eq_zero₂.2 l))
  have below := excess_eq_zero₂.1 ((R.emb.exc_apply_apply a n).symm.trans (excess_eq_zero₂.2 l'))
  rw [R.emb.exc_apply_apply a k, le_min_iff] at small
  have map {C} (c : B.v.const C) : (sys C A).map R.emb.toPPoint = sys (R.emb C) (R.emb A) := Sys.map_sys _ (B.V.le c) a
  have o : (sys T.space A).Over B.V.const B.V.field := Sys.over_sys.2 ⟨c, a, by
    linarith [excess_triangle₄ T.space A (T.K B.v.pt α), le_mul_of_one_le_right (exc_nonneg A (T.K B.v.pt α)) (one_le_pow₀ (n := 2) one)]⟩
  have x := (R.fixed_iff o).1 (map c ▸ (Varieties.Sheaf.rational_fixed (map c ▸ R.over_emb o) l' bdl).1)
  refine ⟨A, b, above, below, x, one, small.1, fun i => ?_, fun C _ c big L f u => R.upperLe_lift (Sys.over_sys.2 ⟨c, a, by linarith⟩) ?_ f⟩
  · grw [← sub_sub_cancel 1 i, ← R.ht _ x, ← R.ht _ h.finite, inf_eq_right.2 below, inf_eq_right.2 le, low, min_le_left]
  · rw [map c]
    exact upper _ (R.const_emb c) (by rw [R.emb.exc_apply_apply (B.V.le c) a]; linarith)

end SteinbergRankThree.Descent.Base.Ruling
