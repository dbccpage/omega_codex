import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.WeakAndSocle

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Weak.Cone
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Matrix Tests.Filtration
open Generic (Part)
open Summit.Prime (gauge_eq)
open scoped ENNReal

local notation "Cvx" => Grand.Limit.IsConvex

variable {P K L α β : Type} [Limit.Divisors P] [OpField K] [OpField L] [Fintype α] [Fintype β] {d r : ℕ} {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {a b o : Deg H}
  {n : Deg H → ℕ} (C : Cone K 𝕐 n) {x : 𝕐.all.Alg H} (cv : Cvx o.1)

theorem isLat (p : Cvx a.1) : IsLat K (C.module.obj a) :=
  have : IsLat K (C.val p).range := .of_fg (C.range_val p ▸ Mx.fg_img _); .of_equiv (LinearEquiv.ofInjective _ (C.val_injective p))

theorem ne_top (p : Cvx a.1) (U V : Submodule Kᵐᵒᵖ (C.module.obj a)) : Rk U V ≠ ∞ := (Rk.map_eq (C.val_injective p) U V).symm.trans_ne (Rk.ne_top _ _)

theorem val_act (p : Cvx a.1) (q : Cvx b.1) (m : x ∈ 𝕐.all.deg H (b - a)) (v) : C.val q ((C.module.act a b x).hom v) = C.act a b (𝕐.all.value x) *ᵥ C.val p v := by
  rw [C.act_eq m]; exact C.val_step p q (value_mem m) v

def twist : Cone K 𝕐 fun a => n (a + o) := ⟨fun a b => C.act (a + o) (b + o), fun p q m k => C.add (Limit.Divisors.add_mem p cv) (Limit.Divisors.add_mem q cv) (Over.mem_shift m o) (Over.mem_shift k o),
  fun p q r m k => C.mul (Limit.Divisors.add_mem p cv) (Limit.Divisors.add_mem q cv) (Limit.Divisors.add_mem r cv) (Over.mem_shift m o) (Over.mem_shift k o)⟩

include cv in
theorem up (p : Cvx a.1) : Cvx (a + o).1 := Limit.Divisors.add_mem p cv

theorem mem_up (m : x ∈ 𝕐.all.deg H (b - a)) : x ∈ 𝕐.all.deg H (b + o - (a + o)) := by rwa [add_sub_add_right_eq_sub]

variable {C} (X : Part C.module) {Y : Part C.module}

def rowOf (p : Cvx a.1) := (X.row a).map (C.val p)

theorem map_rowOf (p : Cvx a.1) (q : Cvx b.1) (m : x ∈ 𝕐.all.deg H (b - a)) :
    (rowOf X p).map (Mx.lin (C.act a b (𝕐.all.value x))) = ((X.row a).map (C.module.act a b x).hom).map (C.val q) := by
  rw [rowOf, ← Submodule.map_comp, ← Submodule.map_comp]; exact congrArg (Submodule.map · _) (LinearMap.ext fun v => (C.val_act p q m v).symm)

def shift : Part (C.twist cv).module where
  row a := ⨅ (b : Deg H) (p : Cvx b.1) (s) (k : s ∈ 𝕐.all.sec ↑(b - a)), (rowOf X (up cv p)).comap ((C.twist cv).val p ∘ₗ (C.twist cv).step k)
  keeps a b x k v l := by
    simp only [Submodule.mem_comap, Submodule.mem_iInf, (C.twist cv).act_eq k] at l ⊢
    exact fun _ p _ n => (congrArg ((C.twist cv).val p · ∈ _) ((C.twist cv).step_step (value_mem k) n v)).mpr (l _ p _ (𝕐.all.mul_mem_sub (value_mem k) n))

theorem rowOf_shift (p : Cvx a.1) : rowOf (shift cv X) p = rowOf X (up cv p) := by
  refine .trans (congrArg (Submodule.map ((C.twist cv).val p)) (Submodule.ext fun v => ?_))
    (Submodule.map_comap_eq_self (LinearMap.map_le_range.trans ((C.range_val (up cv p)).trans ((C.twist cv).range_val p).symm).le))
  simp only [shift, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.comp_apply]
  refine ⟨fun l => (congrArg (· ∈ _) (val_eq ..)).mp (l a p 1 (𝕐.all.one_mem_sub a)), fun l b q s k => ?_⟩
  have := (map_rowOf X (up cv p) (up cv q) (mem_up (of_mem (F := 𝕐.all) (b - a) s))).trans_le (Submodule.map_mono (Submodule.map_le_iff_le_comap.2 (X.keeps (mem_up (of_mem ..)))))
  rw [value_of k] at this
  exact this ⟨_, l, ((C.twist cv).val_step p q k v).symm⟩

variable {X}

theorem shift_mono (l : X ≤ Y) : shift cv X ≤ shift cv Y := fun _ => iInf₂_mono fun _ _ => iInf₂_mono fun _ _ => Submodule.comap_mono (Submodule.map_mono (l _))

theorem shift_steady (p : Cvx a.1) (q : Cvx b.1) (m : x ∈ 𝕐.all.deg H (b - a)) (e : (X.row _).map (C.module.act (a + o) (b + o) x).hom = X.row _) :
    ((shift cv X).row a).map ((C.twist cv).module.act a b x).hom = (shift cv X).row b := Submodule.map_injective_of_injective ((C.twist cv).val_injective q) <| by
  rw [← map_rowOf _ p q m, ← rowOf, rowOf_shift, rowOf_shift]; exact (map_rowOf X (up cv p) (up cv q) (mem_up m)).trans (congrArg _ e)

theorem gap_shift (p : Cvx a.1) : Rk ((shift cv Y).row a) ((shift cv X).row a) = Rk (Y.row (a + o)) (X.row _) := by
  rw [← Rk.map_eq ((C.twist cv).val_injective p), ← Rk.map_eq (C.val_injective (up cv p)), ← rowOf, ← rowOf, rowOf_shift, rowOf_shift]; rfl

section
variable {a : α → Deg H} {b : β → Deg H} (p : ∀ i, Cvx (a i).1) (q : ∀ j, Cvx (b j).1) {s : α → β → 𝕐.all.Alg H} (m : ∀ i j, s i j ∈ 𝕐.all.deg H (b j - a i))
include m

theorem rank_rowOf : Rk (Generic.matrix (Y.mod X) a b s).range ⊥ = Rk ((Submodule.pi .univ (rowOf Y <| p ·)).map
    (.pi fun j => ∑ i, Mx.lin (C.act (a i) (b j) (𝕐.all.value (s i j))) ∘ₗ .proj i)) (.pi .univ (rowOf X <| q ·)) := by
  have pi {α : Type} {a : α → Deg H} (p : ∀ i, Cvx (a i).1) (X : Part C.module) : Submodule.pi .univ (rowOf X <| p ·) = (Submodule.pi .univ (X.row <| a ·)).map (.piMap (C.val <| p ·)) :=
    SetLike.coe_injective (Set.piMap_image_univ_pi ..).symm
  rw [Prime.rank_mod _ _ _ _ m, ← Rk.map_eq (f := .piMap (C.val <| q ·)) (.piMap (C.val_injective <| q ·)), pi, pi, ← Submodule.map_comp, ← Submodule.map_comp]
  exact congrArg (fun f => Rk (Submodule.map f _) _) (LinearMap.ext fun v => funext fun j => by simp [Generic.matrix, ← C.val_act (p _) (q _) (m _ _)])

include p q in
theorem rank_shift : Rk (Generic.matrix ((shift cv Y).mod (shift cv X)) a b s).range ⊥ = Rk (Generic.matrix (Y.mod X) (a · + o) (b · + o) s).range ⊥ := by
  rw [rank_rowOf p q m, rank_rowOf (up cv <| p ·) (up cv <| q ·) (mem_up <| m · ·)]; simp only [rowOf_shift]; rfl

end

open Robustness.Hodge in
theorem koszul_eq {V : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Lᵐᵒᵖ)} {X' Y' : Part V} {π : Deg H → Deg H} (add : ∀ a b, π (a + b) = π a + b) (cv : Cvx (π 0).1)
    (gap : ∀ {a : Deg H}, Cvx a.1 → Rk (Y'.row a) (X'.row a) = Rk (Y.row (π a)) (X.row _))
    (rank : ∀ {α β : Type} [Fintype α] [Fintype β] {a : α → Deg H} {b : β → Deg H} {s}, (∀ i, Cvx (a i).1) → (∀ j, Cvx (b j).1) → (∀ i j, s i j ∈ 𝕐.all.deg H (b j - a i)) →
      Rk (Generic.matrix (Y'.mod X') a b s).range ⊥ = Rk (Generic.matrix (Y.mod X) (π <| a ·) (π <| b ·) s).range ⊥)
    (𝔹 : RamanujanBound.Axes (𝕐.all.deg H) r) (nef : Cvx 𝔹.h.1) (p : Cvx (a - 𝔹.h).1) : Generic.koszul 𝔹 (Y'.mod X') a = Generic.koszul 𝔹 (Y.mod X) (π a) := by
  refine Finset.sum_congr rfl fun k _ => ?_
  replace p : Cvx (a + k • 𝔹.h - 𝔹.h).1 := add_sub_right_comm a .. ▸ Limit.Divisors.add_mem p ((convex P).Convex.nsmul_mem nef k)
  rw [← add]
  generalize a + k • 𝔹.h = b at p
  have q : Cvx b.1 := sub_add_cancel b 𝔹.h ▸ Limit.Divisors.add_mem p nef
  have eq {K : Type} [OpField K] (M : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) i j a b :
      delta 𝔹 M i j a b = Generic.matrix M (fun _ => a) (fun _ => b) fun T U => (RamanujanBound.Koszul.coef 𝔹.cen U.1 T.1).1 := LinearMap.ext fun _ => funext fun _ => by simp [delta_apply, Generic.matrix]
  have sum {K : Type} [OpField K] {V : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} (X Y : Part V) (b) : homol 𝔹 (Y.mod X) k b +
      (Rk (delta 𝔹 (Y.mod X) (k - 1) k (b - 𝔹.h) b).range ⊥ + Rk (delta 𝔹 (Y.mod X) k (k + 1) b (b + 𝔹.h)).range ⊥) = ∑ _ : Idx r k, Rk (Y.row b) (X.row b) := by
    rw [homol, gauge_eq, ← add_assoc, ← bounds, Rk.add_of_le (show bounds 𝔹 (Y.mod X) k b ≤ cycles 𝔹 _ k b by rintro _ ⟨v, rfl⟩; exact delta_delta (sub_add_cancel ..) rfl (sub_add_cancel ..) rfl v) bot_le, Rk.range_left, add_comm, ← gauge_eq (Y.row b), ← Part.elen_mod_obj]
    have := Rk.pi (fun _ : Idx r k => (⊤ : Submodule Kᵐᵒᵖ ((Y.mod X).obj b))) fun _ => ⊥
    rw [Submodule.pi_top, Submodule.pi_univ_bot] at this
    exact (Rk.add_of_le le_top bot_le).trans this
  have := sum X' Y' b
  rw [gap q, eq, eq, rank (fun _ => p) (fun _ => q) (fun _ _ => (sub_sub_cancel b _).symm ▸ coef_mem ..),
    rank (b := fun _ => b + 𝔹.h) (fun _ => q) (fun _ => Limit.Divisors.add_mem q nef) (fun _ _ => (add_sub_cancel_left b _).symm ▸ coef_mem ..), ← eq, ← eq, add,
    show π (b - 𝔹.h) = π b - 𝔹.h by simp only [sub_eq_add_neg, add], ← sum] at this
  exact (ENNReal.add_left_inj (ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun _ _ => C.ne_top (by rw [← zero_add b, add]; exact up q cv) _ _) (le_add_self.trans (sum X Y (π b)).le))).1 this

variable (C) (p : Cvx a.1) (q : Cvx b.1) (m : x ∈ 𝕐.all.deg H (b - a))

include p q m in
theorem range_act : (C.module.act a b x).hom.range.map (C.val q) = Mx.img (C.act a b (𝕐.all.value x)) := by
  rw [← Submodule.map_top]
  refine (map_rowOf ⊤ p q m).symm.trans ((congrArg _ ((Submodule.map_top _).trans (C.range_val p))).trans ?_)
  rw [← Mx.img_mul, C.mul p p q (𝕐.all.one_mem_sub a) (value_mem m), mul_one]

include p q in
theorem socle_twist {x : α → _} (m : ∀ j, x j ∈ 𝕐.all.deg H (b - a)) :
    Rk (⨅ j, ((C.twist cv).module.act a b (x j)).hom.ker) ⊥ = Rk (⨅ j, (C.module.act (a + o) (b + o) (x j)).hom.ker) ⊥ := by
  rw [Prime.Rk_socle _ p q m, Prime.Rk_socle _ (up cv p) (up cv q) (mem_up <| m ·)]; rfl

include p q m in
theorem ker_twist : Rk ((C.twist cv).module.act a b x).hom.ker ⊥ = Rk (C.module.act (a + o) (b + o) x).hom.ker ⊥ := by
  simpa only [iInf_const] using C.socle_twist cv p q fun _ : Unit => m

include p q m in
theorem coker_twist : Rk ⊤ ((C.twist cv).module.act a b x).hom.range = Rk ⊤ (C.module.act (a + o) (b + o) x).hom.range := by
  rw [← Rk.map_eq ((C.twist cv).val_injective q), ← Rk.map_eq (C.val_injective (up cv q)), range_act _ p q m, range_act _ (up cv p) _ (mem_up m), Submodule.map_top, Submodule.map_top,
    range_val, range_val]; rfl

variable {C} in
theorem isWeak_twist [Algebra ℚ K] {κ} {u : Deg H} (k : Generic.IsWeak (𝕐.all.rich H) κ u C.module) (nef : Cvx u.1) (units : ∀ z ∈ κ.unit, Cvx z.g.1) :
    Generic.IsWeak (𝕐.all.rich H) κ u (C.twist cv).module where
  finite p := (C.twist cv).ne_top p ⊤ ⊥
  solid p z := have := (C.twist cv).isLat p; le_bot_iff.1 (saturated_bot ((gauge_eq ..).symm.trans z))
  compact _ _ _ p q z := by have := (C.twist cv).isLat p; simp only [gauge_eq]; exact Prime.exists_finset_inf (fun i => have := (C.twist cv).isLat (q i); saturated_bot.comap _) z
  unit := by
    rintro a _ p z n rfl
    have q : Cvx (a + z.g).1 := Limit.Divisors.add_mem p (units z n); have m : z.x ∈ 𝕐.all.deg H (a + z.g - a) := by rw [add_sub_cancel_left]; exact z.mem
    have := (C.twist cv).isLat p; have := (C.twist cv).isLat q; obtain ⟨x, y⟩ := k.unit (up cv p) z n (add_right_comm ..)
    exact ⟨LinearMap.ker_eq_bot.1 (le_bot_iff.1 (saturated_bot ((C.ker_twist cv p q m).trans (Rk.eq_zero (LinearMap.ker_eq_bot.2 x).le)))),
      LinearMap.range_eq_top.1 (top_unique (saturated_iff_fg.2 (Submodule.fg_range _) ((C.coker_twist cv p q m).trans (Rk.eq_zero (LinearMap.range_eq_top.2 y).ge))))⟩
  kill {a} p z n (q : Cvx (a + z.g).1) := by
    have m : z.x ∈ 𝕐.all.deg H (a + z.g - a) := by rw [add_sub_cancel_left]; exact z.mem
    have := C.range_act (up cv p) (up cv q) (mem_up m); have zero := k.kill (c := a + o) (up cv p) z n
    rw [add_right_comm] at zero
    rw [zero (up cv q), ModuleCat.hom_zero, LinearMap.range_zero, Submodule.map_bot] at this
    exact ModuleCat.hom_ext (LinearMap.range_eq_bot.1 (Submodule.map_injective_of_injective ((C.twist cv).val_injective q) (((C.twist cv).range_act p q m).trans (by simpa using! this.symm))))
  thick {a _} p z := ((k.thick (c := a + o) (up cv p) z).and self_mem_nhdsWithin).mono fun θ ⟨l, pos⟩ s i m => (l s i m).trans_eq' <| by
    have q : Cvx (a + θ • u).1 := Limit.Divisors.add_mem p (Limit.Divisors.smul_mem (le_of_lt pos) nef)
    rw [← add_sub_cancel_left a (θ • u)] at m
    rw [add_right_comm a o]; simp only [Robustness.Hodge.kernelCokernelLength₂, gauge_eq, C.ker_twist cv p q m, C.coker_twist cv p q m]
  central := k.central

end FormsAsCovers.Summit.Weak.Cone
