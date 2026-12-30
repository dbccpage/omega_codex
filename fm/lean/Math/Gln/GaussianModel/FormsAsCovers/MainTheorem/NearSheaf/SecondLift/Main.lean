import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.RegularKernel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.CommutingMapsLimit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.MatrixSheafQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ConstantExtension.Main

set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Near.Second

open CategoryTheory QuaternionForms Grand Grand.Limit RamanujanBound Matrix Finset Model Model.Over
open GaussianFoundations.Laurent (OpField Lies)
open Products (Shifted)
open Transport (mapRank)

variable {P L : Type} [Divisors P] [OpField L] {d m C : ℕ} [NeZero d] {X : Summit.Model P d} {Y Y' : X.Over} {H h : (convex P).Convex} {e : Deg h = Deg H} {M : Y.Mod H}
  {ν : PolyFun (Deg H) →ₗ[ℝ] ℝ} {ρ : Hall.Angles.RankFn (Y.Cx H)} {A : Shown M}

theorem Shadow.exists_iso {Θ : Y.C →+* Y'.C} {t : Fin m → Deg H} {B : Shown (twists M t)} {S : Shadow Θ A} {T : Shadow Θ B} (h : T.Maps S) :
    ∃ i : T.R.module ≅ twists S.R.module t, ∀ a b (u : ∀ k, M.obj (a + t k) →ₗ[Y.Cᵐᵒᵖ] M.obj (b + t k)) v,
      T.lim T (a := a) (b := b) (.piMap u) (i.inv.app a v) = i.inv.app b fun k => S.lim S (u k) (v k) := by
  let p (a k) : (twists M t).obj a →ₗ[Y.Cᵐᵒᵖ] M.obj (a + t k) := .proj k
  let q (a k) : M.obj (a + t k) →ₗ[Y.Cᵐᵒᵖ] (twists M t).obj a := .single _ (fun k => M.obj (a + t k)) k
  let i (a) : T.R.module.obj a ≃ₗ[Y'.Cᵐᵒᵖ] ∀ k, S.R.module.obj (a + t k) := ⟨.pi fun k => T.lim S (p a k), fun v => ∑ k, S.lim T (q a k) (v k),
    fun v => (sum_congr rfl fun k _ => T.lim_lim S T (p a k) (q a k) v).trans (by
      rw [← LinearMap.sum_apply, ← map_sum, show ∑ k, q a k ∘ₗ p a k = .id from LinearMap.ext fun v => (LinearMap.sum_apply ..).trans (univ_sum_single v), T.lim_id]),
    fun v => funext fun k => (map_sum (T.lim S (p a k)) ..).trans (by
      rw [Fintype.sum_eq_single k fun l n => by rw [S.lim_lim, show p a k ∘ₗ q a l = 0 from LinearMap.proj_comp_single_ne _ _ _ _ n.symm, map_zero]; rfl, S.lim_lim,
        show p a k ∘ₗ q a k = .id from LinearMap.proj_comp_single_same .., S.lim_id])⟩
  refine ⟨GrMod.isoMk (i · |>.toModuleIso) fun a b x => ModuleCat.hom_ext (LinearMap.ext fun v => funext fun k => ?_), fun a b u v => ?_⟩
  · have := h (t := t k) (u := fun a b => (M.act (a + t k) b 1).hom ∘ₗ p a k) (by rintro a b _ _ rfl rfl x v; simp only [M.act_one]; rfl) (a := a) (b := b) rfl rfl x v
    simp only [M.act_one] at this; exact this
  change T.lim T (a := a) (b := b) (.piMap u) (∑ k, S.lim T (q a k) (v k)) = ∑ k, S.lim T (q b k) (S.lim S (u k) (v k))
  refine (map_sum ..).trans (sum_congr rfl fun k _ => ?_)
  rw [S.lim_lim, S.lim_lim]
  exact congrArg (S.lim T · (v k)) (LinearMap.ext fun x => funext (Pi.apply_single (u · ·) (fun _ => map_zero _) k x))

theorem mapRank_id {K : Type} [OpField K] (V : ModuleCat.{0} Kᵐᵒᵖ) : (mapRank fun _ _ : Unit => 𝟙 V) = (elen V).toReal :=
  congrArg ENNReal.toReal ((Rk_congr (g := .id) (B := ⊥) (.proj ()) (Function.surjective_eval _) (by simp [funext_iff, Unique.forall_iff])).trans (by rw [LinearMap.range_id]; rfl))

def onTwists {α : Type} {N : Y.Mod H} (f : N ⟶ M) (t : α → Deg H) : twists N t ⟶ twists M t :=
  ⟨fun _ => ModuleCat.ofHom (.piMap fun _ => (f.app _).hom), fun _ _ x => ModuleCat.hom_ext (LinearMap.ext fun v => funext fun i => app_act f _ _ x (v i))⟩

theorem rankOf_matrix {α β : Type} [Fintype α] {N : Y.Mod H} (f : N ⟶ M) (iso : ∀ a : Deg H, IsConvex a.1 → IsIso (f.app a)) {a : α → Deg H} {b : β → Deg H}
    (p : ∀ i, IsConvex (a i).1) (q : ∀ j, IsConvex (b j).1) {u : ∀ j i, Shifted N (b j - a i)} {w : ∀ j i, Shifted M (b j - a i)}
    (e : ∀ j i {x y}, x + (b j - a i) = y → ∀ v, f.app y ((u j i).app x y v) = (w j i).app x y (f.app x v)) (x y) :
    rankOf ρ (matrix w) = ρ.r (A := ⟨_, x⟩) (B := ⟨_, y⟩) (ObjectProperty.homMk (((Y.all.axes H).of _).map (matrix u))) :=
  have k {α : Type} {a : α → Deg H} (p : ∀ i, IsConvex (a i).1) (g : Deg H) (c : IsConvex g.1) : IsIso ((onTwists f a).app g) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (Function.Bijective.piMap (f := fun i => f.app (g + a i)) fun i =>
      (ConcreteCategory.isIso_iff_bijective _).1 (iso (g + a i) (Divisors.add_mem c (p i))) :)
  rankOf_congr ρ large (onTwists f a) (onTwists f b) (k p) (k q) (GrMod.hom_ext fun g => ModuleCat.hom_ext <| LinearMap.ext fun v => funext fun j =>
    (congrArg (f.app (g + b j)) (LinearMap.sum_apply ..)).trans ((map_sum ..).trans (.trans (sum_congr rfl fun i _ => e j i (by simp) (v i))
      (LinearMap.sum_apply univ (fun i => (w j i).app _ (g + b j) ∘ₗ .proj (φ := fun i => M.obj (g + a i)) i) fun i => f.app _ (v i)).symm))) x y

theorem img_map {K α β γ : Type} [OpField K] [Fintype β] [Fintype γ] {x : Matrix α β L} {y : Matrix α γ L} (ψ : L →+* K) (h : Mx.img x ≤ Mx.img y) : Mx.img (x.map ψ) ≤ Mx.img (y.map ψ) :=
  let ⟨c, e⟩ := img_le_iff.1 h; img_le_iff.2 ⟨c.map ψ, by rw [← Matrix.map_mul, e]⟩

set_option maxHeartbeats 800000 in
theorem Shadow.exists_quotient {Θ : Y.C →+* Y'.C} {B : Shown (cover (oddAxes Y e) M m)} {T : Shadow Θ B} (maps : T.Maps T)
    (Z : Second.Kernels (oddAxes Y e) m A.frame {g | IsConvex g.1} Θ (rankOf ρ)) (tidy : Tidy M) {W} (piece : IsPiece T.R W) (eq : ∀ a c, W a = Mx.img (Z.single B.frame a c))
    (fg : ∀ a, (W a).FG) (F : Y'.Sheaf H) (same : F.M = T.R.module) : ∃ (Φ : Y'.Sheaf H) (π : T.R.module ⟶ Φ.M) (hom : ∀ {t}, Shifted M t → Shifted Φ.M t),
      (∀ a, Function.Surjective (π.app a)) ∧ (∀ {t a b} (u : Shifted M t), a + t = b → ∀ v, (hom u).app a b (π.app a v) = π.app b (T.lim T ((Slant.of u).cover m a b) v)) ∧
      ∀ {α β : Type} [Fintype α] [Fintype β] {a : α → Deg H} {b : β → Deg H} (u : ∀ j i, Shifted M (b j - a i)), (∀ i, IsConvex (a i).1) → (∀ j, IsConvex (b j).1) →
        (mapRank fun j i => ModuleCat.ofHom ((hom (u j i)).app (a i) (b j))) = rankOf ρ (matrix u) := by
  choose hom natural using fun t (u : Shifted M t) => piece.exists_shifted fg (same ▸ F.plain) (same ▸ F.regular)
    (same ▸ fun ε p => (eventually_mem_nhdsWithin.and (F.eventually_kernels (a := (convex P).polar H) (v := (convex P).polar H) H.2 H.2 p)).exists)
    ⟨_, maps (t := t) (u := (Slant.of (f := oddAxes Y e) u).cover m) fun _ _ _ _ p q x v => funext fun k => u.comm (by rw [add_right_comm, p]) (by rw [add_right_comm, q]) x (v k)⟩
    fun {a b _} p q k mem => (eq b q).ge (Z.keeps B.frame p q (.of (u.cast (eq_sub_of_add_eq' k))) ((eq a p).le mem))
  refine ⟨_, toQuotient (incl T.R W), hom _, fun _ => Submodule.mkQ_surjective _, fun u => natural _ u, fun {_ _ _ _ a b} u p q => ?_⟩
  rw [← Z.rank_any B.frame p q u (tidy.twists p).sheaf.cx.2 (tidy.twists q).sheaf.cx.2, ← funext fun j => eq (b j) (q j)]
  exact piece.mapRank_eq q (fun _ _ => by rw [T.one, Frame.copy_mul]; rfl) fun j i v => ⟨_, natural _ (u j i) (add_sub_cancel ..) v, T.val_lim T _ v⟩

set_option maxHeartbeats 1600000 in
theorem nonempty_lift {T : Y.C →+* L} (c : Conversion H T) (odd : ∀ {x}, Lies (.range GaussianFoundations.TestsBoundedBy.odd) x → Lies (.range GaussianFoundations.TestsBoundedBy.odd) (T x)) (tidy : Tidy M) {n₀} {E : Y.Sheaf H}
    {f : E.M ⟶ M} (t : E.IsTidy f) (ext : Products.Extends f) {first : Products.Copy n₀ E.M M} (same : ∀ (a b : Deg H) u, IsConvex a.1 → f.app a ≫ first.map a b u = u ≫ f.app b)
    (Z : Second.Kernels (oddAxes Y e) m A.frame {g | IsConvex g.1} (T.comp (regroupRingHom Y)) (rankOf ρ)) (heart : IsHeart C (polar e) ν ρ)
    (bounded : ∀ E : Y.Cx H, ∀ᶠ j : ℤ in .cofinite, ρ.dim (E⟦j⟧) = 0) : Nonempty ((double c A tidy odd t first).Lift m C (polar e) ν) := by
  obtain ⟨B⟩ := (tidy.cover e m).shown
  choose n W lies img using Z.exists_columns B odd
  have single (a p) : (Z.single B.frame a p).map c.κ = (Z.map c.κ c.odd).single B.frame a p := Matrix.map_mul
  obtain ⟨Φ, π, hom, onto, natural, rank⟩ := Shadow.exists_quotient (shadow_maps c B B (tidy.cover e m) (tidy.cover e m) odd) (Z.map c.κ c.odd) tidy
    (c.piece (B.spread (tidy.cover e m)) lies (Z.isPiece B tidy heart bounded img)) (fun a p => single a p ▸ (img_map _ (img a p).le).antisymm (img_map _ (img a p).ge))
    (fun _ => Mx.fg_img _) (shadowSheaf c B (tidy.cover e m)) rfl
  obtain ⟨i, parts⟩ := Shadow.exists_iso (shadow_maps c B A (tidy.cover e m) tidy odd)
  have all (s) (u : Shifted E.M s) : ∃ w : Shifted M s, ∀ {a b}, a + s = b → ∀ v, f.app b (u.app a b v) = w.app a b (f.app a v) :=
    let ⟨g, k⟩ := ext u.toHom; ⟨.ofHom g, by rintro a _ rfl v; rw [Shifted.ofHom_app, M.act_one]; exact congr(($k).app a v).symm⟩
  choose up comm using all
  refine ⟨Φ, i.inv ≫ π, fun a => (onto a).comp fun v => ⟨_, congr(($(i.hom_inv_id)).app a v)⟩, fun {g} p => ?_, fun u => hom (up _ u), fun {_ a b} u p k v => ?_, ρ, heart,
    fun u x y p q => (rank _ p q).trans (rankOf_matrix f t.iso p q (fun j i => comm _ (u j i)) x y)⟩
  · have := rank (scalars M (fun _ : Unit => g) (1 : Matrix Unit Unit _)) (fun _ => p) fun _ => p
    rw [matrix_one, show rankOf ρ (𝟙 (twists M fun _ : Unit => g)) = _ from heart.rankOf_id h.2 (tidy.twists fun _ : Unit => p).sheaf] at this
    refine (mapRank_id _).symm.trans (.trans (congrArg mapRank (funext₂ fun _ _ => ModuleCat.hom_ext (LinearMap.ext ((onto g).forall.2 fun v => ?_)))) (this.trans (congrArg ν ?_)))
    · refine ((natural (.central M (g - g) 1) (add_sub_cancel g g) v).trans ?_).symm
      rw [show (Slant.of (f := oddAxes Y e) (.central M (g - g) 1)).cover m g g = .id from LinearMap.ext fun x => funext fun k => congr($(M.act_one _) (x k)), Shadow.lim_id]; rfl
    exact polyFun_ext fun a q => (Over.Sheaf.hilbert_eq _ q).trans ((dim_twists tidy.finite a).trans ((Fintype.sum_unique _).trans
      ((dim_of_iso f (t.iso (a + g) (Divisors.add_mem q p))).trans (E.hilbert_eq (g := a + g) (Divisors.add_mem q p)).symm)))
  refine (natural _ k _).trans (congrArg (π.app b) ((parts a b _ v).trans (congrArg (i.inv.app b) (funext fun j => congrArg ((shadow c A tidy).lim (shadow c A tidy) · (v j)) ?_))))
  have q : IsConvex (a + (j.1 + 1) • polar e).1 := Divisors.add_mem p (nsmul_mem h.2 _)
  exact LinearMap.ext (((ConcreteCategory.isIso_iff_bijective _).1 (t.iso _ q)).2.forall.2 fun x =>
    (comm _ u ((add_right_comm ..).trans (congrArg (· + (j.1 + 1) • polar e) k)) x).symm.trans congr($(same _ (b + (j.1 + 1) • polar e) (ModuleCat.ofHom (u.app _ _)) q) x).symm)

variable (d) in
def bound : ℕ := width d ⊔ ⌈Copy.share (scale d) * price (scale d) * (2 * (scale d).C ^ 2)⌉₊

variable (d) in
theorem hasLifts : HasLifts d (Copy.share (scale d)) (width d) (bound d) := fun P _ X Y H h e γ ℓ big pos small n₀ E => by
  obtain ⟨M, f, ext, t⟩ := Products.exists_tidy E
  have tidy : Tidy M := ⟨t.steady, t.thick, E.regular.of_iso f t.iso⟩
  obtain ⟨⟨A⟩, first, same⟩ := And.intro tidy.shown (Products.Extends.exists_copy (n₀ := n₀) ext t.iso)
  obtain ⟨U, ρ, a, b, ⟨Z⟩⟩ := exists_kernels e (small true) pos tidy A (.id _) id (C := bound d) le_sup_left (Nat.ceil_le.1 le_sup_right)
  let : Algebra ℚ U.L := 
    have := ((U.T.comp (algebraMap ℚ Y.C)).charZero_iff (RingHom.injective _)).1 inferInstance
    have := (algebraMap (GaussianFoundations.Laurent.Scalar U.L) U.L).charZero
    .compHom _ (Rat.castHom (GaussianFoundations.Laurent.Scalar U.L))
  obtain ⟨V, ρ', a', b', ⟨Z'⟩⟩ := exists_kernels e (small false) pos tidy A U.T U.lies_odd (C := bound d) le_sup_left (Nat.ceil_le.1 le_sup_right)
  obtain ⟨c⟩ := nonempty_conversion big (V.j.comp U.j) (V.T.comp U.T) (fun c => (congrArg V.T (U.const c)).trans (V.const _)) (V.lies <| U.lies ·)
  exact ⟨double c A tidy (V.lies_odd <| U.lies_odd ·) t first, Bool.rec (nonempty_lift c _ tidy t ext same Z' a' b') (nonempty_lift c _ tidy t ext same (Z.map V.T V.lies_odd) a b)⟩

end FormsAsCovers.Summit.Near.Second
