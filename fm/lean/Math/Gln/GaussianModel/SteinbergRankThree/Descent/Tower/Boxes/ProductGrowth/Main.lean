import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.Defs
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.ProductGrowth.PetridisInequality
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.ProductGrowth.LineBundle
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.HullsOverExtensions
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.Classes
import Gln.GaussianModel.SteinbergRankThree.Descent.RuledSurface.Comparison.Hulls
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Growth.FixedSystems

noncomputable section
namespace SteinbergRankThree.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Hodge Hodge.Variety Compare
open RankTwoForms (Fun)
variable {G : HaarGroup} {B : Base G} (R : B.Ruling) {δ : ℝ}

namespace Count
variable {L : RankTwoForms.Ground} (f : R.ground.Hom L) {u : ℕ → ℕ} {X Y : Sys B.Ω} {Λ : ℝ}

theorem exists_link : ∃ σ : Link B R.surf, σ.N = R.N ∧ ∀ X : Sys B.Ω, X.Over B.V.const B.V.field → σ.sys X = X.map R.emb.toPPoint := by
  refine ⟨Base.Ruling.link (B := B.self) R B.self.id (.refl _), funext fun _ => Base.Over.Hom.cl_id _, fun X x => ?_⟩
  have e {A : B.Ω.Sub Unit} (a : B.v.field A) := change_fn (B := B.self) R B.self.id (.refl _) a
  simp +contextual only [Base.Over.Hom.fn_id (B := B.self)] at e
  exact congrArg₂ sys ((e (B.V.le x.source)).trans (by simp)) ((e x.kernel).trans (by simp))

def up (X : Sys B.Ω) : Sys (Fun L.k) := (Fun.map f.emb).sysMap (X.map R.emb.toPPoint)

theorem up_pow (x : X.Over B.V.const B.V.field) (m : ℕ) : up R f (X ^ m) = up R f X ^ m := by
  erw [up, Sys.map_pow _ B.V.le x, map_pow]; rfl

theorem up_mul (x : X.Over B.V.const B.V.field) (y : Y.Over B.V.const B.V.field) : up R f (X * Y) = up R f X * up R f Y := by
  erw [up, Sys.map_mul _ B.V.le x y, map_mul]; rfl

theorem fixed_up (x : B.V.Finite X) : L.S.Fixed (up R f X) ∧ ∀ i, (L.S.cls (up R f X)).1 i = R.N (1 - i) ⬝ B.V.cls X := by
  obtain ⟨σ, n, e⟩ := exists_link R
  rw [up, ← e X x.over, ← n]
  exact ⟨RankTwoForms.Balls.fixed_map f (σ.fixed x), fun i => by rw [RankTwoForms.Balls.cls_map f (σ.fixed x), f.change.cl_fst, σ.cls_fst x]⟩

theorem hull_up (top : Tendsto u (hyperfilter ℕ) atTop) {X : ℕ → Sys B.Ω} (x : ∀ n, (X n).Over B.V.const B.V.field) (l : 0 ≤ Λ) :
    (L.scaled u).hull (fun n => up R f (X n)) Λ = (scaled B top).hull X (2 * Λ) / 2 := by
  obtain ⟨σ, -, e⟩ := exists_link R
  obtain ⟨c, h⟩ := RankTwoForms.Nagata.exists_changes f u
  rw [← σ.hull_eq top (.of_forall x) l, ← c.hull (.of_forall fun n => σ.over (x n)) l, h]
  simp only [e _ (x _)]; rfl

theorem lift_pow (x : X.Over B.V.const B.V.field) (m : ℕ) : R.lift f u (X ^ m) = R.lift f u X ^ m :=
  funext fun _ => (congrArg (up R f) (R.flow.sys_pow x m)).trans (up_pow R f (R.flow.over_sys x _) m)

theorem rank_lift (x : X.Over B.V.const B.V.field) (n) : (R.lift f u X n).rank = X.rank := by
  simpa [Base.Ruling.lift, RankTwoForms.Nagata.up_apply] using (Sys.rank_map R.emb B.V.le (R.flow.over_sys x _)).trans (Sys.rank_map _ B.V.le x)

theorem size_lift (x : X.Over B.V.const B.V.field) (n) : (R.lift f u X n).size = X.size := by
  simpa [Base.Ruling.lift, RankTwoForms.Nagata.up_apply] using (Sys.size_map R.emb.toPPoint B.V.le (R.flow.over_sys x _)).trans (Sys.size_map _ B.V.le x)

theorem isSub_lift (s : X.IsSub B.V.const Y) (y : Y.Over B.V.const B.V.field) (n) : (R.lift f u X n).IsSub L.S.V.const (R.lift f u Y n) := by
  obtain ⟨C, N, A, c, l, a, b⟩ := (RankTwoForms.Hybrid.Transfer.isSub_map R.emb B.v.const_le (fun _ => (iso (B := B.self) R).const)
    (RankTwoForms.Hybrid.Transfer.isSub_map _ B.v.const_le (fun _ => (R.flow.fn (Real.log (u n))).const) s y).1 (R.flow.over_sys y _)).1
  exact ⟨_, Fun.map f.emb N, Fun.map f.emb A, RankTwoForms.Nagata.const_map f c, by simpa, .trans (by simp) congr((Fun.map f.emb).sysMap $a),
    .trans (by simp) congr((Fun.map f.emb).sysMap $b)⟩

theorem tilt_le {X} (x : L.S.Fixed X) (i) (l : 0 ≤ Λ) : (L.S.V.height i).tilt X Λ ≤ (L.S.cls X).1 i := by
  have : L.S.V.family.lim (fun _ => (L.S.V.height i).tilt X (Λ * 1) / 1) ≤ _ := x.over.tilt_le_of_nat (Varieties.Rational.tilt_le x i) l
  simpa [x.cls_fst]

theorem modest_lift (top : Tendsto u (hyperfilter ℕ) atTop) (x : B.V.Finite X) : (L.scaled u).Modest (R.lift f u X) := by
  have fixed (n) := fixed_up R f (R.flow.finite_sys x (Real.log (u n)))
  have o : (L.scaled u).Over (R.lift f u X) := .of_forall fun n => (fixed n).1.isOver
  have r := o.rational (a := fun i => R.N (1 - i) ⬝ B.V.cls X) fun i Λ => o.tilt_le Λ.cast_nonneg <| by
    filter_upwards [RankTwoForms.Nagata.unit_eq top L, top.eventually_gt_atTop 0] with n unit p
    refine (tilt_le (fixed n).1 i (Varieties.mul_unit_nonneg_for_price _ Λ.cast_nonneg n)).trans ?_
    rw [(fixed n).2, dot_flow R x, Real.exp_log (mod_cast p), unit, mul_comm]
  exact ⟨o, ⟨X.size / X.rank, .of_forall fun n => by rw [rank_lift R f x.over, size_lift R f x.over, div_mul_cancel₀ _ x.over.pos.ne']⟩, r.1.exists_tilt_lt⟩

theorem eventually_count (d : 0 < δ) (a) : ∀ᶠ γ in 𝓝 (0 : ℝ), ∀ m > 0, ∀ᶠ M : ℝ in atTop, ∀ X Y : Sys B.Ω, Thin B Y 2 (B.S.bound * γ) → X.IsSub B.V.const Y →
    Y.rank ≤ 2 * X.rank → R.N a ⬝ B.V.cls Y ≤ γ →
      ∀ (L : RankTwoForms.Ground) (f : R.ground.Hom L) u, Tendsto u (hyperfilter ℕ) atTop → ∀ F y, (L.scaled u).Box F y → (∀ i, δ * (m : ℕ) ≤ y i) → M ≤ y a →
        ∀ᶠ P : (L.scaled u).Pad in (L.scaled u).late .univ, ∀ Λ, 0 ≤ Λ → (L.scaled u).hullIn (P.sys * F * R.lift f u X ^ m) P.κ Λ ≤ (1 + δ) * (y 0 * y 1) := by
  obtain ⟨ε, e, small⟩ := (ContinuousAt.eventually_lt (x₀ := (0 : ℝ)) (f := fun ε => 2 * (1 + 2 * (ε * δ)) * (1 + ε) ^ 3) (g := fun _ => 2 + δ)
    (by fun_prop) (by fun_prop) (by simpa)).exists_gt
  obtain ⟨Z, z, v, skew, γ, g, line⟩ := exists_line R a (mul_pos e d)
  have near (c : ℝ) : ∀ᶠ x in 𝓝 0, c * x ≤ γ := (tendsto_id.const_mul c).eventually_le_const (by simpa)
  filter_upwards [near 5, near (5 * B.S.bound)] with γ' g₁ g₂ m m0
  filter_upwards [(tendsto_id.const_mul_atTop e).eventually_ge_atTop (R.N (1 - a) ⬝ B.V.cls (Z ^ m))] with M big X Y thin sub half low L f u top F y box wide long
  have fin := thin.finite
  have zm := z.pow m
  have vm : 0 < B.V.cls (Z ^ m) ⬝ B.V.cls (Z ^ m) := by simp only [cls_pow z, dot_smul, smul_dot]; positivity
  have y0 (i) : 0 < y i := (wide i).trans_lt' (by positivity)
  obtain ⟨fixed, deg⟩ := fixed_up R f zm
  have le (i) : (L.S.cls (up R f (Z ^ m))).1 i ≤ ε * y i := by
    obtain rfl | rfl : i = a ∨ i = 1 - a := by omega
    · grw [deg, big, ← long]; rfl
    · grw [deg, sub_sub_cancel, cls_pow z, dot_smul, skew, ← wide]; linarith
  have even := RankTwoForms.Hybrid.Growth.even_pow fixed top (k := u) (t := 1) (tendsto_const_nhds.congr' ((top.eventually_gt_atTop 0).mono fun n p => by field))
  refine (eventually_hullIn_le_sub_prod (X := R.lift f u X) (Y := R.lift f u Y) (m := m) (c := 1 + ε * δ) (t := 1 + 2 * (ε * δ)) (w := (1 + ε) ^ 3 * (y 0 * y 1)) even (half_pos vm) ?_
    (by linarith [mul_pos e d]) ?_ (modest_lift R f top fin).over (lift_pow R f fin.over _ ▸ modest_lift R f top (fin.pow _)) (fun Λ l => ?_)
    (.of_forall fun n => ⟨isSub_lift R f sub fin.over n, ?_⟩) box).mono fun P h Λ l => (h Λ l).trans ?_
  · simp only [← up_pow R f zm.over]
    rw [hull_up R f top (fun _ => (zm.pow _).over) (by positivity), hull_powers top zm (by positivity), min_eq_left (by linarith)]
  · have := y0 0; have := y0 1
    refine (Finset.prod_le_prod₀ (g := fun i => ε * y i + y i) (fun i _ => (even.mul box.even).nonneg i) fun i _ => by simpa [fixed.cls_fst] using le i).trans_lt ?_
    rw [Fin.prod_univ_two]
    linarith [show 0 < ε * (1 + ε) ^ 2 * (y 0 * y 1) by positivity]
  · have o (s) := R.flow.over_sys ((fin.pow 5).pow m).over s
    have eq := hull_up R f top (fun n => (zm.pow (u n)).over.mul (o (Real.log (u n)))) l
    simp only [up_mul R f (zm.pow _).over (o _), up_pow R f zm.over] at eq
    rw [← lift_pow R f fin.over, pow_mul]
    refine eq.trans_le ?_
    linarith [line _ ((thin.pow 5).mono (by norm_num) (by push_cast; linarith)) (by rw [cls_pow fin, dot_smul]; push_cast; linarith) top m m0 (2 * Λ) (by positivity)]
  · rwa [rank_lift R f fin.over, rank_lift R f (sub.over fin.over (by linarith [fin.over.pos]))]
  · rw [Fin.prod_univ_two]; linarith [mul_lt_mul_of_pos_right small (mul_pos (y0 0) (y0 1))]

end Count

theorem Base.Ruling.count (d : 0 < δ) : ∃ γ > 0, ∀ m > 0, ∃ M : ℝ, ∀ (a : Fin 2) (T α C), B.v.tower.Fits T α → T.width ≤ 2 → α.peak ≤ γ → C ≤ T.space →
    B.v.const C → exc T.space (T.K B.v.pt α) ≤ 2 * exc C (T.K B.v.pt α) → R.N a ⬝ B.V.cls (sys C (T.K B.v.pt α)) ≤ γ →
      ∀ (L : RankTwoForms.Ground) (f : R.ground.Hom L) u, Tendsto u (hyperfilter ℕ) atTop → ∀ F y, (L.scaled u).Box F y → (∀ i, δ * (m : ℕ) ≤ y i) → M ≤ y a →
        ∀ᶠ P : (L.scaled u).Pad in (L.scaled u).late .univ, ∀ Λ, 0 ≤ Λ →
          (L.scaled u).hullIn (P.sys * F * R.lift f u (sys C (T.K B.v.pt α)) ^ m) P.κ Λ ≤ (1 + δ) * (y 0 * y 1) := by
  obtain ⟨γ, g, h⟩ := (eventually_all.2 (Count.eventually_count R d)).exists_gt
  refine ⟨γ, g, fun m p => (eventually_all.2 (h · m p)).exists.imp fun M h a T α C f w peak le c half low => ?_⟩
  obtain ⟨Y, y, sub, rank, -, deg⟩ := Count.exists_thin R f le c half
  exact h a _ Y (y.mono w (mul_le_mul_of_nonneg_left peak B.S.bound_pos.le)) sub rank ((deg a).trans low)

end SteinbergRankThree.Descent
