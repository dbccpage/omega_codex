import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Conclusion.LevelInequality
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Rounding.GroundFieldTest
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.SemistableSolutions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.WeakModules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.SubquotientBrackets

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Filter Finset Tests.Filtration
open GaussianFoundations.Laurent (Op OpField)
open QuaternionForms (Rk)
open Grand.Limit (Divisors)
open FormsAsCovers.Summit.Generic (kind reach)
open FormsAsCovers.Summit.Diagonal.PartialClassEmbedding (groundMap ground_mem isProper_ground)

local notation "Cvx" => Grand.Limit.IsConvex

variable {B : Ground} {P ρ : Type} [Divisors P] {d K N : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} [Fintype ρ] [DecidableEq ρ]
  {deg : ρ → Deg H} {R : Inner Y H A} {split : B.SplitsAt tripleUltrafilter} {F : R.Folding deg} {p : R.Poles split} {z W Φ g a h v₀ : Deg H}

section

variable {G C C' S S' K : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring C] [Ring C'] [SetLike S C] [AddSubgroupClass S C] [SetLike S' C'] [AddSubgroupClass S' C'] {𝒜 : G → S}
  {𝒜' : G → S'} [GradedRing 𝒜] [GradedRing 𝒜'] [Ring K] [BigLength K]

theorem koszul_top (𝔸 : Axes 𝒜 d) {V : GrMod 𝒜 (ModuleCat.{0} K)} (U : Generic.Part V) (a) : Generic.koszul 𝔸 ((⊤ : Generic.Part V).mod U) a ≤ Generic.koszul 𝔸 U.quot a := sum_le_sum fun k _ => by
  let u : Generic.Shadow U.quot ((⊤ : Generic.Part V).mod U) .univ := ⟨fun _ => ModuleCat.ofHom (LinearMap.id.codRestrict _ fun v => (Submodule.mkQ_surjective _ v).imp fun _ => .intro trivial),
    fun a b s m => by rw [Generic.Part.act_mod m]; exact ModuleCat.hom_ext (Submodule.linearMap_qext _ (LinearMap.ext fun v => Subtype.ext congr($(U.proj.comm a b s) v).symm))⟩
  have zero {M : ModuleCat.{0} K} {X Y : Submodule K M} (k : X ≤ Y) : Grand.ParametrisedFamilies.gauge _ X Y ≤ 0 := (QuaternionForms.Gauge.mono _ k le_rfl).trans (by simp)
  exact (u.homol_le (𝔸 := 𝔸) (δ := 0) k trivial trivial trivial (zero fun _ k => congrArg Subtype.val k) (zero fun v _ => ⟨v.1, rfl⟩)).trans (by simp)

theorem koszul_res (𝔹 : Axes 𝒜 d) (𝔸 : Axes 𝒜' d) (f : C →+* C') (mem) (deg : 𝔸.h = 𝔹.h) (eq : ∀ i, 𝔸.x i = f (𝔹.x i)) (V : GrMod 𝒜' (ModuleCat.{0} K)) (a) :
    Generic.koszul 𝔸 V a = Generic.koszul 𝔹 (V.restrict (.id G) f mem) a := sum_congr rfl fun k _ => by
  have key (i j) {a b : G} (e : b - a = 𝔹.h) : Robustness.Hodge.delta 𝔸 V i j a b = Robustness.Hodge.delta 𝔹 (V.restrict (.id G) f mem) i j a b := by
    rw [Robustness.Hodge.delta, Robustness.Hodge.delta, block_eq, block_eq]
    refine congrArg LinearMap.pi (funext fun S => sum_congr rfl fun T _ => congrArg (ModuleCat.Hom.hom · ∘ₗ _) (.trans (congrArg _ ?_)
      (GrMod.restrict_act _ _ mem V (a := a) (b := b) (e ▸ Robustness.Hodge.coef_mem (𝔸 := 𝔹) S.1 T.1)).symm))
    simp [Koszul.coef, apply_ite Subtype.val, apply_ite f, eq]
  rw [Robustness.Hodge.homol, Robustness.Hodge.cycles, Robustness.Hodge.bounds, deg]
  exact congr(Grand.ParametrisedFamilies.gauge _ $(key k (k + 1) (add_sub_cancel_left (a + k • 𝔹.h) _)).ker $(key (k - 1) k (sub_sub_cancel (a + k • 𝔹.h) _)).range)

end

set_option maxHeartbeats 800000 in
theorem exists_scalars (s : Ends.Scalars X.self h) (am : IsAmple (Y.all.rich H) h) : ∃ t : Ends.Scalars Y h, ∀ {K : Type} [OpField K] {V : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}
    (U : Generic.Part V) (a), Generic.koszul t.𝔸 ((⊤ : Generic.Part V).mod U) a ≤ Generic.koszul s.𝔸 ((groundMap Y H).res U.quot) a := by
  obtain @⟨𝔹, same, x, rfl, mem, cen⟩ := s
  have eq (i) : 𝔹.x i = X.self.all.of 𝔹.h (x i) := congrArg Subtype.val (congrFun cen i)
  let f := (Root.ground Y H).axes
  let 𝔸 := am.axesOf (f.ring <| 𝔹.x ·) (fun i => f.mem _ _ (𝔹.mem i)) fun i => eq i ▸ (isProper_ground Y H).commute (mem i)
  have : Same (Y.all.axes H) 𝔸 := IsAmple.same (𝔸' := 𝔸) am fun i => FormsAsCovers.Hall.Angles.Ordinary.pow_mem_of_noZero
    (𝔸 := (IsAmple.polar (A := Y.all.rich H)).axesOf (f.ring <| (X.self.all.axes H).x ·) (fun i => f.mem _ _ ((X.self.all.axes H).mem i)) (isProper_ground Y H).commute_x)
    ((Y.all.axes H).central i) (f.noZero i) fun j => (same.left j).imp fun _ k => by
      have := Ideal.mem_map_of_mem f.ring k
      rwa [map_pow, Ideal.map_span, ← Set.range_comp] at this
  refine ⟨⟨𝔸, fun i => ⟨_, (isProper_ground Y H).central (x i)⟩, rfl, fun i => ground_mem Y (mem i), funext fun i => Subtype.ext ((congrArg f.ring (eq i)).trans ((groundMap Y H).alg_of (mem i)))⟩,
    fun U a => (koszul_top 𝔸 U a).trans_eq (koszul_res 𝔹 𝔸 f.ring (groundMap Y H).alg_mem rfl (fun _ => rfl) U.quot a)⟩

set_option maxHeartbeats 400000 in
theorem Extends.le_whole {c m Z U e} (k : Extends (c := c) (m := m) F p Z U) (r : e.range = Z) (kept : F.IsKept p c m e) :
    (∀ i, U.row (deg i) = (F.whole p e).row (deg i)) ∧ ∀ a : Deg H, Cvx a.1 → U.row a ≤ (F.whole p e).row a := by
  have one (U : Generic.Part (R.module split c m)) (i v) : (∀ j, Pi.single (M := fun i => (R.cone split c m).Row (deg i)) i v j ∈ U.row (deg j)) ↔ v ∈ U.row (deg i) :=
    ⟨fun k => by simpa using k i, fun k j => by obtain rfl | n := eq_or_ne j i; exacts [by simpa, by rw [Pi.single_eq_of_ne n]; exact zero_mem _]⟩
  have eq (i) : U.row (deg i) = (F.whole p e).row (deg i) := Submodule.ext fun v => (one ..).symm.trans ((k.rows _ r).symm.trans (kept.mem_iff.trans (one ..)))
  refine ⟨eq, fun a cv v n => (Inner.Folding.mem_whole cv).2 ?_⟩
  simp only [Inner.Folding.hull, Submodule.mem_iInf]
  intro i u y pole s sec
  have up := (Inner.Poles.joins pole (F.isConvex i)).2
  obtain ⟨w, q⟩ := (Inner.Poles.bijective c m pole (deg i)).2 ((R.cone split c m).step sec v)
  have late := U.keeps (of_mem (deg i + u - a) s) n
  rw [Submodule.mem_comap, show (R.module split c m).act a (deg i + u) (Y.all.of (deg i + u - a) s) = _ from (R.cone split c m).mul_eq sec] at late
  replace late := (Inner.Folding.mem_whole up).1 ((Inner.Folding.step_iff pole (F.isConvex i)).2 ((eq i).le ((k.steady pole w (F.isConvex i)).1 (Set.mem_of_eq_of_mem q late))))
  simp only [Inner.Folding.hull, Submodule.mem_iInf, q] at late
  replace late := late i u y pole 1 (Y.all.one_mem_sub _)
  rw [Submodule.mem_comap] at late ⊢
  refine Set.mem_of_eq_of_mem (((R.cone split c m).val_step cv up sec v).symm.trans ?_) late
  generalize (R.cone split c m).step sec v = x
  exact (Weak.Cone.val_eq ..).symm.trans ((R.cone split c m).val_step up up (Y.all.one_mem_sub _) x)

theorem _root_.FormsAsCovers.Summit.Generic.IsBounded.unit {t L} (le : Generic.IsBounded Y z W t L) (natural : ∀ (b : ℕ) ⦃h⦄, IsAmple (Y.all.rich H) h → Generic.IsNatural (Y.all.rich H) (kind Y z (b • W)) h t)
    (am : IsAmple (Y.all.rich H) h) : ∀ᶠ L : ℝ in atTop, ∀ (b : ℕ) g, g - h ∈ (Y.all.rich H).nef → IsUnitTest (Y.all.rich H) (kind Y z (b • W)) g fun _ _ _ _ E => t E / L := by
  obtain ⟨K, dom, K0⟩ := ((am.eventually (Y.all.axes H).h).and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop (|L| * cost d K)] with C pos big b g more
  have ample := Split.ample_of am more
  refine ⟨by simpa only [div_eq_inv_mul] using (natural b ample).smul (inv_pos.2 pos), fun {R} _ _ _ E has => ?_⟩
  have := size_nonneg g E
  grw [abs_div, abs_of_pos pos, div_le_iff₀' pos, ← big, mul_assoc, le b ample R E has, ← size_polar]
  exact mul_le_mul (le_abs_self _) (size_le ample.nef (dom.mono (Split.nef_of ((Y.all.rich H).nef.smul_mem K0 more))) E) (size_nonneg ..) (abs_nonneg _)

def IsGround (𝔸 : Axes (Y.all.deg H) d) : Prop := ∃ s : Ends.Scalars X.self 𝔸.h, ∀ {K : Type} [OpField K] {V : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (U : Generic.Part V) (a),
  Generic.koszul 𝔸 ((⊤ : Generic.Part V).mod U) a ≤ Generic.koszul s.𝔸 ((groundMap Y H).res U.quot) a

theorem exists_ground (s : Ends.Scalars X.self h) (am : IsAmple (Y.all.rich H) h) : ∃ t : Ends.Scalars Y h, IsGround t.𝔸 :=
  (exists_scalars s am).imp fun t k => by rw [IsGround, t.deg]; exact ⟨s, k⟩

namespace Setting.Lifted

variable [Algebra ℚ (Op A.L)] [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {S : Setting p z W Φ g N} {t : Generic.Test (X.self.all.axes H)} {ε C δ : ℝ} {o T q : ℕ} {c c' : B.Cell tripleUltrafilter}
  {Z : CountableRowsSections (Deg H) (X.self.all.Alg H) → Bool → c'.Sub} (L : S.Lifted F t ε o T q K C c c' Z)

local notation "late" => hyperfilter ℕ

theorem koszul_le {𝔸} (ground : IsGround (Y := Y) (H := H) 𝔸) {i Ξ} (pos : 0 < δ) (centre : IsCentre (S.R i) S.corner v₀ o T q K S.x g h a Ξ δ) (rows : ∀ k ≤ d + 2, k • 𝔸.h ∈ Ξ) :
    ∀ᶠ n in atTop, ∀ᶠ m : ℕ in late, Generic.koszul 𝔸 ((⊤ : Generic.Part _).mod (L.U n m i)) a ≤ .ofReal (C * δ) := by
  obtain ⟨s, le⟩ := ground
  have := s.same
  exact CountableRowsSections.swap ((L.reads i pos centre).mono fun m k => (k.flaw s.𝔸 (x := 0) (by simpa [s.deg] using rows)).mono fun _ k => (le ..).trans (by rwa [zero_add] at k))

theorem map_act_row_le_four_mul (n) (i) (cv : Cvx a.1) {σ} (mem : σ ∈ Y.all.sec a) (pos : 0 < δ)
    (k : ∀ s, NearlyAnnihilatesKer (steps d s • g + deg i) (steps d s • g + (deg i + a)) σ S.π δ) : ∀ᶠ m : ℕ in late,
      Rk (((L.U n m true).row (deg i)).map ((R.module split c' m).act (deg i) (deg i + a) (Y.all.of a σ)).hom)
        ((L.U n m false).row _) ≤ .ofReal (4 * δ) := by
  have j : Joins (Y := Y) (deg i) (deg i + a) fun _ => σ := ⟨F.isConvex i, (F.isConvex i).add cv, fun _ => Model.Over.mem_step mem _⟩
  refine (L.dies n i j pos k).mono fun m k => ?_
  have eq : (R.module split c' m).act (deg i) (deg i + a) (Y.all.of (deg i + a - deg i) σ) = _ := (R.cone split c' m).mul_eq (j.3 0)
  conv_lhs at eq => rw [add_sub_cancel_left]
  rw [eq]; exact k

end Setting.Lifted

end FormsAsCovers.Summit.Prime.Lift
