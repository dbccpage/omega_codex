import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RayComparison.NarrowTwist
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RayComparison.LongArcDefects
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ImageApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.RankPullback

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Rays
open CategoryTheory QuaternionForms RamanujanBound Ram Filter Topology Robustness Robustness.Link Robustness.Values Finset
open Grand.Limit (Divisors IsConvex)
open Products.Rough (HasLengths convex_of convex_add convex_smul shift)
open Transport (IsAmple AreSmall)
open Transport.Frame (rowModuleFunctor)
open Summit.Near (EvenSiteBaseChange)
open Ranks (IsRank)
open Prime.StrongRankDescent hiding exists_true

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {N : ℕ} {ε : ℝ}

section
open Diagonal.PartialClassEmbedding (groundMap)
open Summit.Model.Over (mul)
variable {H : (convex P).Convex} {H' : (convex (P × ℝ)).Convex} (T : PolarisedCircleProduct Y H H') {M : Y.Mod H} {g : Deg H'} {t : ℚ} {L L' : ℕ+} {w : ℝ × ℝ}

theorem reach_eq_zero_of_mul_eq_zero {F : Y.Mod H} (s : Products.Rough.IsSheaf F) [HasLengths F] (π : F ⟶ M) (onto : ∀ a, Function.Surjective (π.app a)) {a b W : Deg H} (am : IsAmple (Y.all.rich H) a)
    (later : IsAmple (Y.all.rich H) (b - a)) (zero : mul M a (a + W) 1 = 0) : Summit.Model.reach M b (b + W) 1 = 0 := by
  change (Rk (mul M b (b + W) 1).hom.range ⊥).toReal = 0
  rw [mul, add_sub_cancel_left] at zero ⊢
  let f := π ≫ (GrMod.homMk (fun c => M.act c (c + W) (Y.all.of W 1)) (fun c e x m => (M.act_comp m _ _).trans ((congrArg _ (Subring.mem_center_iff.1 (Y.all.cen W 1).2 x).symm).trans
    (M.act_comp ((add_sub_cancel_left c W).symm ▸ Tests.Filtration.of_mem ..) _ _).symm)) : M ⟶ M.twist W)
  have null := s.generates ⟨fun a => (f.app a).hom.ker, fun _ _ x v (z : _ = _) => (Products.Rough.hom_act f x v).trans ((congrArg _ z).trans (map_zero _))⟩ am later
    fun v _ => congr($zero (π.app a v))
  replace null := (Rk.map_le (f.app b).hom _ _).trans_eq (((ENNReal.toReal_eq_zero_iff _).1 (null.antisymm ENNReal.toReal_nonneg)).resolve_right (Rk.ne_top _ _))
  refine congrArg ENNReal.toReal (nonpos_iff_eq_zero.1 ((Rk.mono_left ?_).trans ((Rk.anti_right (Submodule.map_comap_le _ ⊥)).trans null)))
  rintro _ ⟨v, rfl⟩; obtain ⟨u, rfl⟩ := onto b v; exact ⟨u, trivial, rfl⟩

set_option maxHeartbeats 800000 in
theorem lined_null [HasLengths M] {a b W : Deg H'} (pos : 0 ≤ W.1) (e : a + W = b) (zero : Summit.Model.reach M (T.mid a) (T.mid b) 1 = 0) :
    ((rowModuleFunctor _ _).obj (spaces ((lined T).obj M))).act a b (X.line.self.all.of W 1) = 0 := by
  obtain rfl := eq_sub_of_add_eq' e
  have eq : ((lined T).obj M).act a b (X.line.self.all.of (b - a) 1) = mul (turn (T.long M)) a b _ := (groundMap Y.line H').res_act _ (X.line.self.all.one pos)
  refine gradedPoints_act_eq_zero (rank_eq_zero_iff.1 ((FormsAsCovers.Language.Thick.rank_eq_erank _ (((lined T).obj M).act a b (X.line.self.all.of (b - a) 1)) (.refl _)).trans ?_))
  rw [eq]
  refine (Products.Rough.length_top_subtype _).trans ((reach_turn (M := T.long M)).trans (le_antisymm (zero.le.trans' (ENNReal.toReal_mono (Rk.ne_top _ _) ?_)) ENNReal.toReal_nonneg))
  rw [← Rk.map_eq (T.incl_injective (M := M)), Submodule.map_bot]
  refine Rk.mono_left ?_
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  exact ⟨_, (T.incl_mul (Diagonal.PartialClassEmbedding.ground_mem Y.line (X.line.self.all.one pos)) (Y.all.one fun _ => pos _) (by simp only [map_one]) v).symm⟩

set_option maxHeartbeats 1600000 in
theorem onto_ends (p : 0 ≤ (t : ℝ)) (e : ∀ x, g.1 x = t * |x.2|) (h : ∀ a, tame M a = ⊤) {a : Deg H'} (cv : IsConvex a.1) (high : breadth (a + g + g) ≤ T.L) :
    letI F := (lined T).obj M; ∃ x y, ∀ v, ∃ u u', F.act (a + g) (a + g + g) x u + F.act (a + g) (a + g + g) y u' = v := by
  have same (a) : T.mid (a + g) = T.mid a := Subtype.ext (funext fun p => by simp [e])
  have up (a) : slopes (a + g) = slopes a + ((t : ℝ), (t : ℝ)) := by rw [map_add, (HasSlopes.of_eq (w := (t, t)) 0 fun _ _ z => by simp [e, abs_of_pos z, mul_comm] : HasSlopes g.1 _).eq]
  have act {q : ℚ} (l : |(q : ℝ)| = t) (v) : T.incl M (a + g + g) (((lined T).obj M).act (a + g) (a + g + g) (X.line.self.all.of (a + g + g - (a + g)) (X.line.self.coord q)) v) =
      mul M _ _ (Y.const (oddConst Y (T.op q))) (T.incl M (a + g) v) := by
    have le (x : P × ℝ) : q * x.2 ≤ (a + g + g - (a + g)).1 x := by rw [add_sub_cancel_left, e, ← l, ← abs_mul]; exact le_abs_self _
    have eq : Diagonal.PartialClassEmbedding.ground Y.line (X.line.self.coord q) = Y.line.coord q := funext fun _ => GaussianFoundations.Laurent.UltraPower.map_mk ..
    rw [← T.incl_coord le, ← eq]
    exact congrArg (T.incl M _) congr($((groundMap Y.line H').res_act (turn (T.long M)) (X.line.self.sec_le le (X.line.self.coord_mem q))) v)
  have key {b c} (y : c = b) : letI m t := mul M b c (Y.const (oddConst Y (T.op t))); letI On a w v := onRow M a (T.cut (arc T.L (slopes w))) v = v
      ∀ v, On c (a + g + g) v → ∃ u u', On b (a + g) u ∧ On b (a + g) u' ∧ m (-t) u' + m t u = v := by
    subst y; simp only [up]
    exact (T.exact (onRow M _) p (breadth_nonneg cv) (high.trans_eq' (by change (slopes _).1 + (slopes _).2 = _; rw [up, up]; dsimp; ring))).2
  refine ⟨X.line.self.all.of (a + g + g - (a + g)) (X.line.self.coord (-t : ℚ)), X.line.self.all.of (a + g + g - (a + g)) (X.line.self.coord t), fun v => ?_⟩
  obtain ⟨u, u', m, m', k⟩ := key (same (a + g)) _ ((T.mem_row (h _)).1 v.2)
  exact ⟨⟨u', (T.mem_row (h _)).2 m'⟩, ⟨u, (T.mem_row (h _)).2 m⟩, T.incl_injective ((congrArg₂ (· + ·) (act (by simpa using p) _) (act (abs_of_nonneg p) _)).trans k)⟩

theorem ex_le_twice {K : Type} [GaussianFoundations.Laurent.OpField K] [Algebra ℚ K] {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] {a b x y}
    (onto : ∀ v, ∃ u u', M.act a b x u + M.act a b y u' = v) (I : Products.GradedSubmodules ((rowModuleFunctor _ _).obj (spaces M))) : Products.Rough.ex ⊤ (I.1 b) ≤ 2 * Products.Rough.ex ⊤ (I.1 a) := by
  obtain ⟨f, null⟩ := exists_null M
  have each (x) := (Rk.anti_right (Submodule.map_le_iff_le_comap.2 fun _ m => I.2 a b x m)).trans (Rk.map_le (((rowModuleFunctor _ _).obj (spaces M)).act a b x).hom ⊤ (I.1 a))
  refine (ENNReal.toReal_le_add ((Rk.triangle _ (f.app b).hom.range _).trans ?_) (Rk.ne_top ⊤ (I.1 a)) (Rk.ne_top ⊤ (I.1 a))).trans (two_mul _).ge
  rw [(null b).2, zero_add]
  refine (Rk.mono_left ?_).trans ((Rk.sup_le_add _ _ _).trans (add_le_add (each x) (each y)))
  rintro _ ⟨v, rfl⟩
  obtain ⟨u, u', rfl⟩ := onto v
  rw [map_add]; exact Submodule.add_mem_sup ⟨_, trivial, (Products.Rough.hom_act f x u).symm⟩ ⟨_, trivial, (Products.Rough.hom_act f y u').symm⟩

set_option maxHeartbeats 800000 in
theorem ex_ends [HasLengths M] (p : 0 ≤ (t : ℝ)) (e : ∀ x, g.1 x = t * |x.2|) (h : ∀ a, tame M a = ⊤) {a b : Deg H'} (cg : IsConvex g.1) (c : IsConvex (a - g).1)
    (I : Products.GradedSubmodules ((rowModuleFunctor _ _).obj (spaces ((lined T).obj M)))) (n : ℕ) (eq : a + n • g = b) (high : breadth b ≤ T.L) :
    Products.Rough.ex ⊤ (I.1 b) ≤ 2 ^ n * Products.Rough.ex ⊤ (I.1 a) := by
  suffices key : ∀ f : Deg H' → ℝ, (∀ a : Deg H', IsConvex a.1 → breadth (a + g + g) ≤ T.L → f (a + g + g) ≤ 2 * f (a + g)) → f b ≤ 2 ^ n * f a from
    key (Products.Rough.ex ⊤ <| I.1 ·) fun _ cv l => by
      obtain ⟨x, y, onto⟩ := onto_ends T p e h cv l
      exact ex_le_twice (M := (lined T).obj M) (x := x) (y := y) onto I
  intro f step
  clear I; subst eq
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, ← add_assoc] at high ⊢
    specialize step (a + n • g - g) (convex_add c (convex_nsmul cg n) (by module))
    rw [sub_add_cancel] at step
    grw [pow_succ', mul_assoc, ← ih (high.trans' (by rw [map_add _ _ g]; exact le_add_of_nonneg_right (breadth_nonneg cg))), step high]

theorem arc_double (e : (L' : ℕ) = 2 * L) (j : ℤ) : (· - (j * L : ℚ)) ⁻¹' arc L' w ⊆ arc L w := fun q ⟨n, m⟩ => ⟨2 * n - j, by convert m using 1; rw [e]; push_cast; ring⟩

theorem arc_apart (e : (L' : ℕ) = 2 * L) (short : w.1 + w.2 ≤ L) {j : ℤ} (odd : Odd j) : arc L' w ∩ (· - (j * L : ℚ)) ⁻¹' arc L' w = ∅ := Set.eq_empty_of_forall_notMem <| by
  rintro q ⟨⟨n, a, b⟩, m, x, y⟩
  obtain ⟨k, rfl⟩ := odd
  have pos : (0 : ℝ) < L := by simp
  rw [e] at a b x y; push_cast at a b x y
  obtain l | l : m ≤ n + k ∨ n + k + 1 ≤ m := by omega
  all_goals rify at l; nlinarith

set_option maxHeartbeats 1600000 in
theorem exists_turned (e : (L' : ℕ) = 2 * T.L) (h : ∀ a, tame M a = ⊤) (j : ℤ) : letI S := { T with L := L' }
    ∃ f : (lined S).obj M ⟶ (lined T).obj M, ∀ a v, T.incl M a (f.app a v) = onRow M (T.mid a) (T.op (j * T.L)) (S.incl M a v) := by
  let S := { T with L := L' }
  have maps (a) : ∀ v ∈ S.row M a, onRow M (T.mid a) (T.op (j * T.L)) v ∈ T.row M a := fun v m => (T.mem_row (h _)).2 <| by
    have fix : onRow M (T.mid a) (T.cut (arc L' (slopes a))) v = v := (S.mem_row (h _)).1 m
    rw [← fix]; simp only [← Module.End.mul_apply, ← map_mul]
    rw [T.op_cut, ← mul_assoc, T.cut_mul, Set.inter_eq_right.2 (arc_double e j)]
  have const (a : Deg H) := Summit.Model.Over.const_mem_sub (Y := Y) (oddConst Y (T.op (j * T.L))) a
  let f : S.long M ⟶ T.long M := GrMod.homMk (fun a => ModuleCat.ofHom (LinearMap.restrict _ (maps a))) fun a b x m => by
    rw [GrMod.mk'_act m, GrMod.mk'_act m]
    have mem := T.mem (Tests.Filtration.value_mem m)
    refine ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext ((((apply_fn (const _) ((h _).ge trivial)).symm.trans (apply_apply mem ⟨_, const _, rfl⟩ v.2.1)).trans ?_).trans
      ((apply_apply ⟨_, const _, rfl⟩ mem v.2.1).symm.trans (congrArg (Link.apply M _ _ _) (apply_fn (const _) v.2.1)))))
    refine congrArg (Link.apply M _ _ · v.1) (show Y.fn _ * _ = _ * Y.fn _ from ?_)
    rw [T.fn_coord]; exact ((Y.line.commute_coord _ _).map Y.line.fn).map T.fn
  let u : S.times M ⟶ T.times M := (GrMod.mapCoefficientsFunctor _ (ModuleCat.restrictScalars _)).map f
  exact ⟨⟨u.app, fun _ _ _ => u.comm ..⟩, fun _ _ => rfl⟩

open Limits in
theorem exists_split {K : Type} [GaussianFoundations.Laurent.OpField K] [Algebra ℚ K] {A B : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths A] [HasLengths B] (f g : A ⟶ B) :
    ∃ u : spaces A ⊞ spaces A ⟶ spaces B, ∀ a, len ((spaces A ⊞ spaces A).obj a) = 2 * len ((spaces A).obj a) ∧
      ((∃ r s, (f.app a ≫ r = 𝟙 _ ∧ g.app a ≫ r = 0) ∧ g.app a ≫ s = 𝟙 _ ∧ f.app a ≫ s = 0) → Mono (u.app a)) := by
  let up (f : A ⟶ B) : spaces A ⟶ spaces B := Rate.Fast.toSpaces.map (ObjectProperty.homMk f)
  refine ⟨biprod.desc (up f) (up g), fun a => ⟨(Ranks.len_sum ..).trans (two_mul _).symm, fun ⟨r, s, x, y⟩ => ?_⟩⟩
  let Φ := GrMod.eval (Y.all.deg H) (GenericFibreTheory.Rational.Spaces Kᵐᵒᵖ) a ⋙ ObjectProperty.ι _
  have eq (f) : Φ.map (up f) = (GenericFibreTheory.Rational.toQuot _).map (f.app a) := rfl
  refine (ObjectProperty.ι _).mono_of_mono_map (mono_of_mono_fac (g := Φ.map (biprod.desc (up f) (up g))) (h := Φ.map (𝟙 (spaces A ⊞ spaces A)))
    (f := (GenericFibreTheory.Rational.toQuot _).map r ≫ Φ.map (biprod.inl : spaces A ⟶ _ ⊞ spaces A) + (GenericFibreTheory.Rational.toQuot _).map s ≫ Φ.map (biprod.inr : spaces A ⟶ spaces A ⊞ _)) ?_)
  rw [biprod.desc_eq, ← biprod.total]
  simp only [Functor.map_add, Φ.map_comp, eq, Preadditive.add_comp, Preadditive.comp_add, Category.assoc, ← (GenericFibreTheory.Rational.toQuot _).map_comp_assoc, x, y, CategoryTheory.Functor.map_id,
    Functor.map_zero, zero_comp, comp_zero, add_zero, zero_add, Category.id_comp]

set_option maxHeartbeats 1600000 in
theorem exists_halves [HasLengths M] (e : (L' : ℕ) = 2 * T.L) (plain : ∀ a, Summit.Model.Over.IsOver M a ∧ tame M a = ⊤) : letI F := spaces ((lined { T with L := L' }).obj M)
    ∃ u : F ⊞ F ⟶ spaces ((lined T).obj M), ∀ a, breadth a ∈ Set.Icc (0 : ℝ) T.L → len ((F ⊞ F).obj a) = len ((spaces ((lined T).obj M)).obj a) ∧ isoError (u.app a) = 0 := by
  let S := { T with L := L' }
  choose f eq using exists_turned T e (plain · |>.2)
  refine (exists_split (f 0) (f 1)).imp fun u k a short => ?_
  have size (T : PolarisedCircleProduct Y H H') : len ((spaces ((lined T).obj M)).obj a) = max 0 (min 1 (breadth a / T.L)) * _ :=
    (Rate.Fast.len_toSpaces ..).trans (dim_turn.trans (PolarisedCircleProduct.dim_long T (a := a) (plain _).1 (plain _).2))
  have same := (k a).1.trans (show 2 * len ((spaces ((lined S).obj M)).obj a) = len ((spaces ((lined T).obj M)).obj a) by
    have pos := div_nonneg short.1 (Nat.cast_nonneg T.L); have le := div_le_one_of_le₀ short.2 (Nat.cast_nonneg T.L)
    rw [size, size, ← mul_assoc]; congr 1; rw [show (S.L : ℕ) = _ from e, Nat.cast_mul, div_mul_eq_div_div_swap]; clear * - pos le; grind)
  have back (j : ℤ) : ∃ r : ((lined T).obj M).obj a ⟶ ((lined S).obj M).obj a, (f j).app a ≫ r = 𝟙 _ ∧ ∀ i, Odd (i - j) → (f i).app a ≫ r = 0 := by
    let r : T.row M a →ₗ[Y.Cᵐᵒᵖ] S.row M a := (onRow M (T.mid a) (T.cut (arc L' (slopes a)) * T.op (-(j * T.L)))).restrict fun v _ => (S.mem_row (plain _).2).2 <| by
      change onRow M (T.mid a) (T.cut (arc L' _)) _ = _
      rw [← Module.End.mul_apply, ← map_mul, ← mul_assoc, T.cut_mul, Set.inter_self]
    have key (i : ℤ) (v : S.row M a) : (r ((f i).app a v)).1 = onRow M (T.mid a) (T.cut (arc L' (slopes a)) * (T.op ((i - j : ℤ) * T.L) * T.cut (arc L' (slopes a)))) v.1 := by
      rw [show ((i - j : ℤ) * T.L : ℚ) = -(j * T.L) + i * T.L by push_cast; ring, T.op.map_add_eq_mul, ← mul_assoc, ← mul_assoc, map_mul, map_mul]
      exact congrArg (onRow M (T.mid a) _) ((eq i a v).trans (congrArg (onRow M (T.mid a) _) ((S.mem_row (plain _).2).1 v.2).symm))
    refine ⟨(ModuleCat.restrictScalars _).map (ModuleCat.ofHom r), ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext ((key j v).trans ?_)),
      fun i odd => ModuleCat.hom_ext (LinearMap.ext fun v => Subtype.ext ((key i v).trans ?_))⟩
    · rw [sub_self, Int.cast_zero, zero_mul, T.op.map_zero_eq_one, one_mul, T.cut_mul, Set.inter_self]; exact (S.mem_row (plain _).2).1 v.2
    rw [T.op_cut, ← mul_assoc, T.cut_mul, arc_apart e short.2 odd, ShiftRepresentation.cut, Set.indicator_empty', map_zero, zero_mul, map_zero]; rfl
  obtain ⟨⟨r, x⟩, s, y⟩ := And.intro (back 0) (back 1)
  have _ := (k a).2 ⟨r, s, ⟨x.1, x.2 1 (by decide)⟩, y.1, y.2 0 (by decide)⟩
  exact ⟨same, by rw [isoError_eq, rank_of_mono, same]; ring⟩

end

open GaussianFoundations.Laurent (UltraPower) in
open Diagonal.PartialClassEmbedding (ground groundMap) in
set_option maxHeartbeats 1600000 in
theorem exists_long_axes (d : ℕ) : ∃ n : ℕ, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H H'} {h : Deg H} {p : Deg H'} {N K J : ℕ} {ε η m} (s : SmallSlopeLinePolarisation h p N ε) (T : ShiftRepresentation Y)
    {M : Y.Mod H} [HasLengths M], J + n ≤ K → K ≤ N → 0 ≤ η → 0 ≤ ε * m → IsAmple (X.line.self.all.rich H') p → (∀ a, Summit.Model.Over.IsOver M a ∧ tame M a = ⊤) →
    (∃ y : Fin (d + 1) → Subring.center Y.Ring, (∀ i, (y i).1 ∈ Y.all.sec h) ∧ ∀ i ∈ Icc 1 K, Link.rowKoszulLength M y h (i • h) ≤ .ofReal η ∧ Summit.Model.dim M (i • h) ≤ m) →
    ∃ 𝔸 : Axes (X.line.self.all.deg H') (d + 1), 𝔸.h = p ∧ ∀ i ∈ Set.Icc 1 J, ∀ a : Deg H', IsConvex a.1 → (s.toCircleProduct T).mid a = i • h → breadth a ≤ J * breadth p →
      Ranks.koszulHomologyLength₃ 𝔸 (Values.spaces ((lined (s.toCircleProduct T)).obj M)) a ≤ n * (η + ε * m) := by
  refine (exists_flaws_long (d + 1) (d + 1)).imp fun n reg P _ X Y H H' h p N K J ε η m s T M _ low high η0 ε0 am plain rows => ?_
  obtain ⟨y, chart, old⟩ := Diagonal.PartialClassEmbedding.exists_ground Y.line s.nef
  choose _ z mem e using old
  obtain ⟨x, deg, good⟩ := rows
  let w i : Subring.center X.line.self.Ring := ⟨z i, Subring.mem_center_iff.2 fun t => (UltraPower.map _ Y.line.change.hom).injective.comp_left (by
    change ground Y.line _ = ground Y.line _; rw [map_mul, map_mul, e, Subring.mem_center_iff.1 (y i).2])⟩
  refine ⟨Values.axesOf am w, rfl, fun i ⟨a, b⟩ c cv mid short => (Values.flaw_spaces_le_flaw_top ..).trans ((ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ?_)⟩
  rw [← Prime.StrongRankDescent.kos_eq, ENNReal.ofReal_mul n.cast_nonneg, ENNReal.ofReal_natCast, ENNReal.ofReal_add η0 ε0]
  refine le_of_eq_of_le ?_ (reg s T high plain deg (Products.Spans.divides_of_isChart _ chart) good i a J b low c cv mid short)
  refine congrArg (fun D : Module.End _ _ => Rk D.ker D.range) (LinearMap.ext fun v => funext fun U =>
    (Products.Whole.diff_apply ..).trans (.trans (sum_congr rfl fun j o => congrArg _ ?_) (Products.Whole.diff_apply (M := (s.toCircleProduct T).times M) ..).symm))
  have key {a b} (k : b - a = p) : ((lined (s.toCircleProduct T)).obj M).act a b (X.line.self.all.of p (z j)) = ((s.toCircleProduct T).times M).act a b (Y.line.all.of p (y j)) := by
    have := (groundMap Y.line H').res_act (a := a) (b := b) ((s.toCircleProduct T).times M) (k.symm ▸ mem j)
    rw [← map_sub, k] at this; rwa [← e]
  exact congr($(key (a := c + #(U.erase j) • p) (b := c + #U • p) (by rw [← card_erase_add_one o]; module)) (v (U.erase j)))

end FormsAsCovers.Summit.Prime.Rays
