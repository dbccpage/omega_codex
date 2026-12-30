import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.OddLift
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.KoszulExact

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Near.Second

open CategoryTheory QuaternionForms Grand Grand.Limit RamanujanBound Matrix Finset Model Model.Over Tests.Filtration
open GaussianFoundations.Laurent (OpField Lies)
open Products (Shifted)

variable {P L : Type} [Divisors P] [OpField L] {d m C : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H h : (convex P).Convex} {e : Deg h = Deg H} {M : Y.Mod H} {a b g v : Deg H}
  {ν : PolyFun (Deg H) →ₗ[ℝ] ℝ} {ρ : Hall.Angles.RankFn (Y.Cx H)} {s : Y.Ring}

theorem large (a : Deg H) : ∃ n : ℕ, n • (Y.all.axes H).h + a ∈ {g : Deg H | IsConvex g.1} := (Tests.Space.eventually_convex a).exists

theorem isThick_sheaf_cx (E : Y.Sheaf H) : Transport.IsThick E.cx := (Transport.isFine_sheaf (D := ∅) (v := 0) (h := 0) E nofun (by rw [sub_self]; exact (convex P).Convex.zero_mem)).thick.iso (Shear.twZero rfl _)

theorem IsHeart.dim_shift (k : IsHeart C v ν ρ) (c : IsConvex v.1) (E : Y.Sheaf H) (j) (z : j ≠ (0 : ℤ)) : ρ.dim (E.cx⟦j⟧) = 0 := by
  have := k.outside (g := 0) (isThick_sheaf_cx E) ⟨by rwa [add_zero], by rwa [sub_zero]⟩ {j} (by simpa using z.symm)
  rw [sum_singleton, ρ.dim_iso ((shiftFunctor _ j).mapIso (Shear.twZero rfl E.cx)), defect, sum_eq_zero fun n _ => ?_, mul_zero] at this
  · exact this.antisymm (ρ.dim_nonneg _)
  exact congrArg ENNReal.toReal (ENNReal.tsum_eq_zero.2 fun j : {j : ℤ // j ≠ 0} =>
    (Axes.Large.cohomologyLength_of_good₂ (E.regular ((n + 1) • v) ((convex P).Convex.nsmul_mem c _)) j).trans (ite_eq_right j.2))

theorem IsHeart.rankOf_id (k : IsHeart C v ν ρ) (c : IsConvex v.1) (E : Y.Sheaf H) : rankOf ρ (𝟙 E.M) = ν E.hilbert := by
  rw [rankOf_eq ρ _ E.cx.2 E.cx.2, CategoryTheory.Functor.map_id, Over.Sheaf.hilbert,
    (k.euler (isThick_sheaf_cx E)).unique (hasSum_single 0 fun j z => mul_eq_zero_of_right _ (k.dim_shift c E j z)), ρ.dim_iso (shiftZero ℤ E.cx)]
  simp only [Int.negOnePow_zero, Units.val_one, Int.cast_one, one_mul]; rfl

local notation "𝐟" => oddAxes Y e

variable (e M) in
def evenSlant (s : Y.Ring) (n : s ∈ Y.all.sec g) : Slant 𝐟 M g := ⟨fun a b => (Over.mul M a b (Y.toEven s)).hom, by
  rintro a b _ _ t x rfl rfl m k v
  obtain ⟨r, o, rfl⟩ := exists_of m
  have l : Y.oddCopy r ∈ Y.all.sec ↑(b - a) := k ▸ oddCopy_mem o
  have step (a : Deg H) : Y.toEven s ∈ Y.all.sec ↑(a + g - a) := toEven_mem (by rwa [add_sub_cancel_left])
  have := mul_mul (M := M) (c := b + g) (t := Y.oddCopy r) (step a) (by rwa [add_sub_add_right_eq_sub]) v
  rw [Over.mul.eq_def M (a + g), add_sub_add_right_eq_sub, show Y.oddCopy r * Y.toEven s = Y.toEven s * Y.oddCopy r from funext fun _ => (Variety.evenEmbedding_apart_oddEmbedding ..).commute.symm] at this
  rw [oddAxes_of e o, k]
  exact (mul_mul l (step b) v).trans this.symm⟩

theorem Tidy.cover (t : Tidy M) (e : Deg h = Deg H) (m) : Tidy (cover (oddAxes Y e) M m) := t.twists fun _ => nsmul_mem h.2 _

variable {A : Shown M} {T : Y.C →+* L} (Z : Second.Kernels (oddAxes Y e) m A.frame {g | IsConvex g.1} (T.comp (regroupRingHom Y)) (rankOf ρ)) (B : Shown (cover (oddAxes Y e) M m)) (tidy : Tidy M)

theorem spread_act {N : Y.Mod H} (B : Shown N) (t) (n : s ∈ Y.all.sec ↑(b - a)) :
    ((B.spread t).R.map T.toNonUnitalRingHom).act a b s = (B.frame a).copy (B.frame b) (T.comp (regroupRingHom Y)) (Over.mul N a b (Y.toEven s)).hom := by
  rw [Frame.copy_eq, B.mat_mul (toEven_mem n)]; rfl

theorem koszulOf_spread {N : Y.Mod H} (B : Shown N) (t g) : koszulOf (coordinates ((B.spread t).R.map T.toNonUnitalRingHom)) g =
    blockCopy (fun U : Finset (Fin (d + 1)) => B.frame (g + #U • (Y.all.axes H).h)) (T.comp (regroupRingHom Y)) (koszul (Y.all.axes H) N (g + #· • (Y.all.axes H).h)) := by
  refine LinearMap.ext fun c => funext fun U => (koszulOf_apply ..).trans (.trans (sum_congr rfl fun i k => congrArg _ (congrArg (· *ᵥ c _) ?_))
    (blockCopy_koszul (Y.all.axes H) B.frame (T.comp (regroupRingHom Y)) (g + #· • (Y.all.axes H).h) c U).symm)
  have deg : g + #U • (Y.all.axes H).h - (g + #(U.erase i) • (Y.all.axes H).h) = (Y.all.axes H).h := by rw [← card_erase_add_one k, succ_nsmul, ← add_assoc, add_sub_cancel_left]
  refine (spread_act (a := g + #(U.erase i) • (Y.all.axes H).h) (b := g + #U • (Y.all.axes H).h) B t (by rw [deg]; exact value_mem ((Y.all.axes H).mem i))).trans ?_
  rw [toEven_central ⟨Y.all.value ((Y.all.axes H).x i), Subring.mem_center_iff.2 fun s => ((frame Y H).central i s).symm⟩, Over.mul, deg, of_value ((Y.all.axes H).mem i)]

set_option maxHeartbeats 800000 in
theorem Kernels.isPiece (heart : IsHeart C (polar e) ν ρ) (bounded : ∀ E : Y.Cx H, ∀ᶠ j : ℤ in .cofinite, ρ.dim (E⟦j⟧) = 0) {W : ∀ a, Submodule Lᵐᵒᵖ (Fin (B.n a) → L)}
    (eq : ∀ a c, W a = Mx.img (Z.single B.frame a c)) : IsPiece ((B.spread (tidy.cover e m)).R.map T.toNonUnitalRingHom) W := by
  refine ⟨⟨fun {a v} c k => ?_, fun {a b s v} p q n k => ?_⟩, fun g c v k z => ?_⟩
  · rw [spread_act B _ (Y.all.one_mem_sub a), Y.toEven.map_one, Over.mul, sub_self, of_one, GrMod.act_one]; exact Z.fix B.frame ((eq a c).le k)
  · rw [spread_act B _ n, eq b q, show (Over.mul (cover 𝐟 M m) a b (Y.toEven s)).hom = (evenSlant e M s n).cover m a b from
      congrArg LinearMap.piMap (funext fun _ => congrArg ModuleCat.Hom.hom (Over.Sheaf.mul_twist M _))]
    exact Z.keeps B.frame p q _ ((eq a p).le k)
  have p (U : Finset (Fin (d + 1))) : IsConvex (g + #U • (Y.all.axes H).h).1 := ray_convex c _
  have := tidy.plain.space
  rw [koszulOf_spread] at z ⊢
  exact (Z.exact B.frame large (fun n => nsmul_mem H.2 n) bounded (g := g) rfl p (tidy.twists p).regular (tidy.twists p).sheaf.cx.2 (heart.dim_shift h.2 (tidy.twists p).sheaf)
    (fun b q => isExactAt_of_good (g := b + g) H.2 tidy.regular (Divisors.add_mem q c)) (isExactAt_of_good H.2 (tidy.cover e m).regular c)
    (v := v) (fun U => (eq _ (p U)).le (k U)) z).imp fun w => .imp_left fun k U => (eq _ (p U)).ge (k U)

theorem Kernels.exists_columns (odd : ∀ {x}, Lies (.range GaussianFoundations.TestsBoundedBy.odd) x → Lies (.range GaussianFoundations.TestsBoundedBy.odd) (T x)) (a) :
    ∃ (n : _) (W : Matrix (Fin (B.n a)) (Fin n) L), (∀ i j, Lies (.range GaussianFoundations.TestsBoundedBy.odd) (W i j)) ∧ ∀ c, Mx.img W = Mx.img (Z.single B.frame a c) := by
  by_cases c : IsConvex a.1; swap; exact ⟨0, 0, nofun, (absurd · c)⟩
  refine ⟨_, (Z.single B.frame a c).submatrix id (Fintype.equivFin _).symm, fun i j => Z.lies_single B.frame
    (fun k i j => odd (A.lies_mat B (fun x v => by simp only [Over.mul, sub_self]; exact k ..) i j)) a c i _, fun _ => ?_⟩
  rw [Mx.img_eq_span, Mx.img_eq_span]
  exact congrArg _ ((Fintype.equivFin _).symm.surjective.range_comp fun j i => Z.single B.frame a c i j)

end FormsAsCovers.Summit.Near.Second
