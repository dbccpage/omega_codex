import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.DirectImage

noncomputable section
namespace FormsAsCovers.Summit.Near
open CategoryTheory QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Finset Model Model.Over

section
variable {G B S R : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [Ring R] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {M N : GrMod 𝒜 (ModuleCat.{0} R)} (f : N ⟶ M)

theorem app_act (a b x v) : f.app b (N.act a b x v) = M.act a b x (f.app a v) := congr($(f.2 a b x) v)

abbrev quotient : GrMod 𝒜 (ModuleCat.{0} R) :=
  .mk' (fun a => .of R (M.obj a ⧸ (f.app a).hom.range))
    (fun a b x _ => ModuleCat.ofHom (Submodule.mapQ _ _ (M.act a b x).hom (by rintro _ ⟨v, rfl⟩; exact ⟨_, app_act f a b x v⟩)))
    (fun _ _ _ _ _ _ => by ext; simp) (fun _ _ => by ext; simp) fun _ _ _ _ _ p _ _ => by ext; simp [M.act_mul _ _ p (sub_add_cancel ..)]

def toQuotient : M ⟶ quotient f := GrMod.homMk (fun _ => ModuleCat.ofHom (Submodule.mkQ _)) fun _ _ _ m => by rw [GrMod.mk'_act m]; rfl

theorem koszul_app (a : _ → G) (v) : koszul 𝔸 M a (fun T => f.app _ (v T)) = fun T => f.app _ (koszul 𝔸 N a v T) := by
  ext; simp only [block_apply, map_sum, app_act]

theorem isExactAt_quotient {g} (p : IsExactAt 𝔸 M g) (q : IsExactAt 𝔸 N g) (inj : ∀ n : ℕ, Function.Injective (f.app (g + n • 𝔸.h))) :
    IsExactAt 𝔸 (quotient f) g := fun c => ⟨fun z => by
  choose v e using fun T => Submodule.mkQ_surjective _ (c T)
  obtain rfl : (fun T => (toQuotient f).app _ (v T)) = c := funext e
  rw [koszul_app] at z
  choose w e using fun T => (Submodule.Quotient.mk_eq_zero _).1 (congrFun z T)
  replace e : (fun T => f.app _ (w T)) = koszul 𝔸 M (g + #· • 𝔸.h) v := funext e
  obtain ⟨w, rfl⟩ := (q w).1 (funext fun T => inj #T ((congrFun (koszul_app f _ w) T).symm.trans (by rw [e, koszul_koszul]; simp)))
  obtain ⟨b, k⟩ := (p (v - fun T => f.app _ (w T))).1 (by rw [map_sub, koszul_app, e, sub_self])
  refine ⟨fun T => (toQuotient f).app _ (b T), ?_⟩
  rw [koszul_app, k]
  exact funext fun T => (Submodule.Quotient.eq _).2 ⟨-w T, by simp⟩, by rintro ⟨v, rfl⟩; exact koszul_koszul v⟩

end

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M N : Y.Mod H} {a v : Deg H} {r : ℝ}

def IsTorsionFree (M : Y.Mod H) : Prop := ∀ ⦃a b : Deg H⦄ ⦃s⦄, s ∈ Y.all.sec ↑(b - a) → IsUnit s → Function.Injective (mul M a b s)

theorem Rk_range_eq {C : Type} [GaussianFoundations.Laurent.OpField C] {A B : ModuleCat.{0} Cᵐᵒᵖ} {f : A ⟶ B} (i : Function.Injective f) : Rk f.hom.range ⊥ = elen A := by
  rw [Rk.range_left, Submodule.comap_bot, LinearMap.ker_eq_bot.2 i]; rfl

theorem IsTorsionFree.kernels (h : IsTorsionFree M) (a v) : Kernels M a v 0 := fun s m u => by
  rw [Model.reach, Rk_range_eq (h (by rwa [add_sub_cancel_left]) u), add_zero]; rfl

theorem dim_quotient (f : N ⟶ M) (fin : elen (M.obj a) ≠ ⊤) : dim (quotient f) a = dim M a - (Rk (f.app a).hom.range ⊥).toReal := by
  rw [eq_sub_iff_add_eq, dim, show elen ((quotient f).obj a) = _ from Rk.top_bot_quotient (f.app a).hom.range,
    ← ENNReal.toReal_add (Rk_row_ne_top fin _ _) (Rk_row_ne_top fin _ _), Rk.add_of_le le_top bot_le]; rfl

variable {E F : Y.Sheaf H} (f : F.M ⟶ E.M) (inj : ∀ a, Function.Injective (f.app a))
include inj

theorem kernels_quotient (h : Kernels E.M a v r) : Kernels (quotient f) a v (r + (F.size (a + v) - F.size a)) := fun s m u => by
  have e : (mul (quotient f) a (a + v) s).hom.range = (mul E.M a (a + v) s).hom.range.map (f.app (a + v)).hom.range.mkQ :=
    (LinearMap.range_comp_of_range_eq_top _ (f.app a).hom.range.range_mkQ).symm.trans
      (congr(($((toQuotient f).2 a (a + v) (Y.all.of (a + v - a) s))).hom.range).symm.trans (LinearMap.range_comp ..))
  have l := ENNReal.toReal_le_add (Rk.triangle (mul E.M a (a + v) s).hom.range (f.app (a + v)).hom.range ⊥) (Rk_row_ne_top (E.finite _) _ _)
    (Rk_row_ne_top (E.finite _) _ _)
  have k : Model.reach (quotient f) a (a + v) s = _ := congrArg ENNReal.toReal ((congrArg (Rk · ⊥) e).trans (Rk.map_bot ..))
  rw [Rk_range_eq (inj _)] at l
  rw [dim_quotient f (E.finite a), Rk_range_eq (inj a), k, Submodule.ker_mkQ, Sheaf.size, Sheaf.size]
  linarith [show dim E.M a ≤ (Rk (mul E.M a (a + v) s).hom.range ⊥).toReal + r from h s m u]

def quot : Y.Sheaf H :=
  have reg : Over.IsRegular (quotient f) := fun g c => by
    simpa using good_iff_exact.2 (fun n => isExactAt_quotient f (good_iff_exact.1 (E.regular.ray c) n) (good_iff_exact.1 (F.regular.ray c) n) fun _ => inj _) 0
  have o a := (E.plain.isOver a).quot (toQuotient f) ((congrArg _ (Submodule.range_mkQ _)).trans (Rk.top_right _))
  ⟨quotient f, ⟨fun a => have := E.plain.space a; have := F.plain.space a
    (saturated_iff_fg.2 (Submodule.fg_range (f.app a).hom)).isLat, o⟩, reg, reg.thick (fun a => (o a).finite) fun ε p => by
    obtain ⟨θ, pos, k, l⟩ := (eventually_mem_nhdsWithin.and ((E.eventually_kernels (a := (convex P).polar H) (v := (convex P).polar H) H.2 H.2 (half_pos p)).and
      (F.thick.eventually_le_const (half_pos p)))).exists
    obtain ⟨z, m, u⟩ := Y.exists_central (Divisors.smul_mem (le_of_lt pos) H.2)
    replace l := (loss_le_thin (v := θ • (convex P).polar H) (F.finite _) (F.finite _) m u).trans l
    grw [loss_eq (F.finite _) (F.finite _), reach_le_left (F.finite _)] at l
    exact ⟨θ, pos, (kernels_quotient f inj k).mono (by unfold Sheaf.size; unfold dim at l; linarith)⟩⟩

theorem size_quot (a) : (quot f inj).size a = E.size a - F.size a := (dim_quotient f (E.finite a)).trans (by rw [Rk_range_eq (inj a)]; rfl)

theorem hilbert_quot [NeZero d] : (quot f inj).hilbert = E.hilbert - F.hilbert := polyFun_ext fun _ c => by simp [Sheaf.hilbert_eq _ c, size_quot]

theorem thin_quot (h : IsTorsionFree E.M) (c : IsConvex v.1) : thin (quot f inj).M a v ≤ (E.size (a + v) - E.size a) + (F.size (a + v) - F.size a) := by
  refine ((kernels_iff ((quot f inj).finite _) ((quot f inj).finite _) c).1 (kernels_quotient f inj (h.kernels a v))).trans_eq ?_
  change _ + ((quot f inj).size _ - (quot f inj).size _) = _
  rw [size_quot, size_quot]; ring

end FormsAsCovers.Summit.Near
