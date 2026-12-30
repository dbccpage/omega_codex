import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Cells.ConeTwist
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.SubmoduleClosure

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Weak.Cone
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Model Model.Over Matrix Tests.Filtration
open Generic (Part)
open Summit.Prime (gauge_eq)
open Robustness.Values (grow gc_grow grow_img grow_map push_mulVec)
open scoped ENNReal

local notation "Cvx" => Grand.Limit.IsConvex

local infixl:70 " ⬝ " => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid

variable {P K L α β : Type} [Limit.Divisors P] [OpField K] [OpField L] [Fintype α] [Fintype β] {d r : ℕ} {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {a b : Deg H}
  {n : Deg H → ℕ} (C : Cone K 𝕐 n) (φ : K →+* L) {x : 𝕐.all.Alg H}

def map : Cone L 𝕐 n := ⟨fun a b s => (C.act a b s).map φ, fun p q m k => by rw [C.add p q m k, Matrix.map_add _ φ.map_add], fun p q r m k => by rw [← Matrix.map_mul, C.mul p q r m k]⟩

theorem grow_lin (M : Matrix β α K) (U) : grow φ (.map (Mx.lin M) U) = (grow φ U).map (Mx.lin (M.map φ)) := grow_map (fun _ => push_mulVec ..) U

theorem exists_conj {ι : Type} [Finite ι] (g : 𝔖) (s : ι → 𝕐.Ring) : ∃ u ∈ 𝕐.all.sec 0, ∃ v ∈ 𝕐.all.sec 0, ∀ i, u * s i * v = g • s i := by
  obtain ⟨_, ⟨θ, rfl⟩, e⟩ := exists_swap (UltraPower 𝕐.K late) g (Set.countable_range fun k : ι × ℕ => ev (s k.1 k.2))
  refine ⟨_, 𝕐.const_mem_sec fun _ => θ, _, 𝕐.const_mem_sec fun _ => ↑θ⁻¹, fun i => funext fun n => ?_⟩
  have := e _ ⟨(i, n), rfl⟩
  rw [show TestsBoundedBy.spare g • ev (s i n) = ev (g • s i n) from Mean.smul_move (TestsBoundedBy.spare_even g) _, ← _root_.map_mul, ← _root_.map_mul, ← sub_eq_zero, ← map_sub, ← norm_eq_zero, norm_hom,
    norm_eq_zero, sub_eq_zero] at this
  exact (congrArg (· * emb _ (UltraPower 𝕐.F late) θ⁻¹.1) this).trans (by rw [mul_assoc, ← _root_.map_mul]; simp)

theorem rank_smul (M : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)) (g : 𝔖) {a : α → Deg H} {b : β → Deg H} {s} (m : ∀ i j, s i j ∈ 𝕐.all.deg H (b j - a i)) :
    Rk (Generic.matrix M a b fun i j => 𝕐.all.of (b j - a i) (g • 𝕐.all.value (s i j))).range ⊥ = Rk (Generic.matrix M a b s).range ⊥ := by
  have le (g : 𝔖) {s : α → β → 𝕐.Ring} (m : ∀ i j, s i j ∈ 𝕐.all.sec ↑(b j - a i)) :
      Rk (Generic.matrix M a b fun i j => 𝕐.all.of (b j - a i) (g • s i j)).range ⊥ ≤ Rk (Generic.matrix M a b fun i j => 𝕐.all.of (b j - a i) (s i j)).range ⊥ := by
    obtain ⟨u, x, v, y, e⟩ := exists_conj g fun k : α × β => s k.1 k.2
    have z {u} (m : u ∈ 𝕐.all.sec 0) (a : Deg H) : u ∈ 𝕐.all.sec ↑(a - a) := by rwa [sub_self]
    refine (Rk.mono_left ?_).trans ((Rk.map_bot (LinearMap.piMap fun j => (M.act _ _ (𝕐.all.of (b j - b j) u) : M.obj (b j) ⟶ M.obj (b j)).hom) _).trans_le (Rk.anti_right bot_le))
    rintro _ ⟨w, rfl⟩
    refine ⟨_, ⟨fun i => M.act _ _ (𝕐.all.of (a i - a i) v) (w i), rfl⟩, funext fun j => ?_⟩
    simp only [Generic.matrix, LinearMap.coe_piMap, Pi.map_apply, LinearMap.pi_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← e (i, j), ← act_of M (z y (a i)) (𝕐.all.mul_mem_sub (m i j) (z x _)), ← act_of M (m i j) (z x _)]; rfl
  have := (le g (value_mem <| m · ·)).antisymm (by simpa only [inv_smul_smul] using le g⁻¹ fun i j => 𝕐.hasSwaps.copy g (value_mem (m i j)))
  exact this.trans (congrArg (fun s => Rk (Generic.matrix M a b s).range ⊥) (funext₂ fun i j => by obtain ⟨t, k, e⟩ := exists_of (m i j); rw [← e, value_of k]))

def Copies (C' : Cone L 𝕐 n) : Prop := ∀ ⦃ι : Type⦄ [Finite ι] (s : ι → 𝕐.Ring), ∃ g : 𝔖, ∀ i {a b : Deg H}, Cvx a.1 → Cvx b.1 → s i ∈ 𝕐.all.sec ↑(b - a) →
  C'.act a b (s i) = (C.act a b (g • s i)).map φ

variable {C} {C' : Cone L 𝕐 n} (X : Part C.module) {Y Z : Part C.module}

def larger (C' : Cone L 𝕐 n) (φ : K →+* L) (X : Part C.module) : Part C'.module where
  row a := ⨅ (b : Deg H) (p : Cvx b.1) (s) (k : s ∈ 𝕐.all.sec ↑(b - a)), (grow φ (rowOf X p)).comap (C'.val p ∘ₗ C'.step k)
  keeps a b x k v l := by
    simp only [Submodule.mem_comap, Submodule.mem_iInf, C'.act_eq k] at l ⊢
    exact fun _ p _ n => (congrArg (C'.val p · ∈ _) (C'.step_step (value_mem k) n v)).mpr (l _ p _ (𝕐.all.mul_mem_sub (value_mem k) n))

variable {φ} (h : C.Copies φ C')

include h in
theorem rowOf_larger (p : Cvx a.1) : rowOf (larger C' φ X) p = grow φ (rowOf X p) := by
  have one : C'.act a a 1 = (C.act a a 1).map φ := let ⟨_, e⟩ := h fun _ : Unit => 1; by simpa using e () p p (𝕐.all.one_mem_sub a)
  refine .trans (congrArg (Submodule.map (C'.val p)) (Submodule.ext fun v => ?_)) (Submodule.map_comap_eq_self (((gc_grow φ).monotone_l (LinearMap.map_le_range.trans (C.range_val p).le)).trans_eq
    ((grow_img ..).trans (one ▸ C'.range_val p).symm)))
  simp only [larger, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.comp_apply]
  refine ⟨fun l => (congrArg (· ∈ _) (val_eq ..)).mp (l a p 1 (𝕐.all.one_mem_sub a)), fun l b q s k => ?_⟩
  obtain ⟨g, e⟩ := h fun _ : Unit => s
  have := (gc_grow φ).monotone_l ((map_rowOf X p q (of_mem (F := 𝕐.all) (b - a) (g • s))).trans_le (Submodule.map_mono (Submodule.map_le_iff_le_comap.2 (X.keeps (of_mem ..)))))
  rw [value_of (𝕐.hasSwaps.copy g k), grow_lin, ← e () p q k] at this
  exact this ⟨_, l, (C'.val_step p q k v).symm⟩

variable {X}

theorem larger_mono (l : X ≤ Y) : larger C' φ X ≤ larger C' φ Y := fun _ => iInf₂_mono fun b _ => iInf₂_mono fun _ _ => Submodule.comap_mono ((gc_grow φ).monotone_l (Submodule.map_mono (l b)))

include h in
theorem larger_steady (fix : ∀ g : 𝔖, g • 𝕐.all.value x = 𝕐.all.value x) (p : Cvx a.1) (q : Cvx b.1) (m : x ∈ 𝕐.all.deg H (b - a)) (e : (X.row a).map (C.module.act a b x).hom = X.row b) :
    ((larger C' φ X).row a).map (C'.module.act a b x).hom = (larger C' φ X).row b := Submodule.map_injective_of_injective (C'.val_injective q) <| by
  obtain ⟨g, k⟩ := h fun _ : Unit => 𝕐.all.value x
  rw [← map_rowOf _ p q m, ← rowOf, rowOf_larger _ h, rowOf_larger _ h, k () p q (value_mem m), fix]; exact (grow_lin ..).symm.trans (congrArg _ (by rw [map_rowOf X p q m, e]; rfl))

variable (X) in
def IsClosed : Prop := ∀ ⦃a : Deg H⦄ (p : Cvx a.1), (rowOf X p).FG

section
variable {a : α → Deg H} {b : β → Deg H} (p : ∀ i, Cvx (a i).1) (q : ∀ j, Cvx (b j).1) {s : α → β → 𝕐.all.Alg H} (m : ∀ i j, s i j ∈ 𝕐.all.deg H (b j - a i))
include m

theorem rank_eq {W : ∀ i, Matrix _ (Fin (n (a i))) K} {E : ∀ j, Matrix (Fin (n (b j))) (Fin (n (b j))) K} (w : ∀ i, rowOf Y (p i) = Mx.img (W i)) (idem : ∀ j, E j * E j = E j)
    (e : ∀ j, rowOf X (q j) = Mx.img (E j)) : Rk (Generic.matrix (Y.mod X) a b s).range ⊥ =
      .ofReal (Mx.rk (.of fun (k : Σ j, Fin (n (b j))) (l : Σ i, Fin (n (a i))) => ((1 - E k.1) ⬝ C.act (a l.1) (b k.1) (𝕐.all.value (s l.1 k.1)) ⬝ W l.1) k.2 l.2)) := by
  let f := LinearMap.pi fun k : Σ j, Fin (n (b j)) => .proj k.2 ∘ₗ Mx.lin (1 - E k.1) ∘ₗ C.val (q k.1) ∘ₗ .proj (φ := fun j => C.module.obj (b j)) k.1
  have zero j v : (1 - E j) *ᵥ C.val (q j) v = 0 ↔ v ∈ X.row _ := by
    rw [← Submodule.comap_map_eq_of_injective (C.val_injective (q j)) (X.row _), ← rowOf, e, sub_mulVec, one_mulVec, sub_eq_zero]
    exact ⟨fun k => ⟨_, k.symm⟩, fun ⟨_, k⟩ => by simp [← k, idem]⟩
  rw [Prime.rank_mod _ _ _ _ m, ← Mx.Rk_img, show Submodule.pi .univ (X.row <| b ·) = f.ker by ext; simp [← zero, funext_iff, Sigma.forall, f], ← Rk.map_bot]
  generalize hM : Matrix.of _ = M
  have key (v : ∀ i, C.module.obj (a i)) (t : (Σ i, Fin (n (a i))) → K) (k : ∀ i, C.val (p i) (v i) = W i *ᵥ (t ⟨i, ·⟩)) : f (Generic.matrix C.module a b s v) = M *ᵥ t := funext fun l => by
    simp only [f, Generic.matrix, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.sum_apply, map_sum, C.val_act (p _) _ (m _ _), k, Mx.lin_apply, mulVec_mulVec]
    simp only [← hM, mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_apply, of_apply, Matrix.mul_assoc]
  congr 1; apply le_antisymm
  · rintro _ ⟨_, ⟨v, l, rfl⟩, rfl⟩
    choose t k using fun i => (w i).le ⟨_, l i trivial, rfl⟩
    exact ⟨_, (key v (fun l => t l.1 l.2) (k · |>.symm)).symm⟩
  · rintro _ ⟨t, rfl⟩
    choose v l k using fun i => (w i).ge ⟨(t ⟨i, ·⟩), rfl⟩
    exact ⟨_, ⟨v, fun i _ => l i, rfl⟩, key v t k⟩

include p q h in
theorem rank_larger (x : IsClosed X) (y : IsClosed Y) : Rk (Generic.matrix ((larger C' φ Y).mod (larger C' φ X)) a b s).range ⊥ = Rk (Generic.matrix (Y.mod X) a b s).range ⊥ := by
  choose W w using fun i => Mx.exists_eq_img (y (p i))
  have each j : ∃ E : Matrix (Fin (n (b j))) (Fin (n (b j))) K, E * E = E ∧ rowOf X (q j) = Mx.img E := by
    obtain ⟨Q, e⟩ := Mx.exists_eq_img (x (q j)); obtain ⟨B, reg, -⟩ := Mx.regular Q
    exact ⟨Q * B, by rw [← mul_assoc, reg], e.trans (le_antisymm (Mx.img_le_img.2 ⟨Q, reg.symm⟩) (Mx.img_mul_le ..))⟩
  choose E idem e using each
  obtain ⟨g, turn⟩ := h fun k : α × β => 𝕐.all.value (s k.1 k.2)
  rw [← rank_smul (Y.mod X) g m, rank_eq p q (fun _ _ => of_mem ..) w idem e, rank_eq p q m (W := (W · |>.map φ)) (E := (E · |>.map φ)) (fun _ => by rw [rowOf_larger _ h, w, grow_img]) (fun _ => by rw [← Matrix.map_mul, idem])
    fun _ => by rw [rowOf_larger _ h, e, grow_img], ← Action.rk_map φ (.of _)]
  refine congrArg _ (congrArg _ (Matrix.ext fun k l => ?_))
  simp only [map_apply, of_apply, value_of (𝕐.hasSwaps.copy g (value_mem (m _ _))), turn (l.1, k.1) (p _) (q _) (value_mem (m _ _))]; simp only [← map_apply (f := φ), Matrix.map_mul, Matrix.map_sub _ φ.map_sub, Matrix.map_one _ φ.map_zero φ.map_one]

end

variable (cx : IsClosed X) (cy : IsClosed Y)

include h cx cy in
theorem gap_larger (p : Cvx a.1) : Rk ((larger C' φ Y).row a) ((larger C' φ X).row a) = Rk (Y.row a) (X.row a) := by
  rw [← Rk.map_eq (C'.val_injective p), ← Rk.map_eq (C.val_injective p), ← rowOf, ← rowOf, rowOf_larger _ h, rowOf_larger _ h]
  exact (ENNReal.toReal_eq_toReal_iff' (Rk.ne_top _ _) (Rk.ne_top _ _)).1 (Robustness.Values.ex_grow φ (cy p) (cx p))

structure Same {V : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)} {V' : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Lᵐᵒᵖ)} (Y X : Part V) (Y' X' : Part V') : Prop where
  gap {a : Deg H} : Cvx a.1 → Rk (Y'.row a) (X'.row a) = Rk (Y.row a) (X.row a)
  rank {α β : Type} [Fintype α] [Fintype β] {a : α → Deg H} {b : β → Deg H} {s} : (∀ i, Cvx (a i).1) → (∀ j, Cvx (b j).1) → (∀ i j, s i j ∈ 𝕐.all.deg H (b j - a i)) →
    Rk (Generic.matrix (Y'.mod X') a b s).range ⊥ = Rk (Generic.matrix (Y.mod X) a b s).range ⊥

theorem map_closure_le {V W : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] (f : V →ₗ[Kᵐᵒᵖ] W) (U) : (Rk.closure U).map f ≤ Rk.closure (U.map f) :=
  Rk.closed_closure _ (le_zero_iff.1 ((Rk.anti_right (Rk.le_closure _)).trans ((Rk.map_le ..).trans (by rw [Rk.closure_left, Rk.eq_zero le_rfl]))))

theorem map_closure {V W : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] [IsLat K V] [IsLat K W] (f : V →ₗ[Kᵐᵒᵖ] W) (U) : (Rk.closure U).map f = Rk.closure (U.map f) :=
  (map_closure_le f U).antisymm ((Rk.closure_mono (Submodule.map_mono (Rk.le_closure U))).trans (saturated_iff_fg.2 ((saturated_iff_fg.1 (Rk.closed_closure U)).map f)).closure_eq.le)

variable (X) in
def closure : Part C.module := ⟨(Rk.closure <| X.row ·), fun _ _ _ m => Submodule.map_le_iff_le_comap.1 ((map_closure_le ..).trans (Rk.closure_mono (Submodule.map_le_iff_le_comap.2 (X.keeps m))))⟩

theorem isClosed_closure : IsClosed (closure X) := fun _ p => have := C.isLat p; (saturated_iff_fg.1 (Rk.closed_closure (X.row _))).map _

include h in
theorem Copies.same : Same Y X (larger C' φ (closure Y)) (larger C' φ (closure X)) := by
  have null (X : Part C.module) a : Rk ((closure X).row a) (X.row a) = 0 := (Rk.closure_left ..).trans (Rk.eq_zero le_rfl)
  have key {V : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] {A B A' B' : Submodule Kᵐᵒᵖ V} (x : A ≤ A') (y : B ≤ B') (u : Rk A' A = 0) (v : Rk B' B = 0) : Rk A' B' = Rk A B :=
    le_antisymm (by grw [Rk.triangle A' A, u, zero_add, Rk.anti_right y]) (by grw [Rk.triangle A B', v, add_zero, Rk.mono_left x])
  refine ⟨fun p => (gap_larger h isClosed_closure isClosed_closure p).trans (key (Rk.le_closure _) (Rk.le_closure _) (null ..) (null ..)),
    fun p q m => (rank_larger h p q m isClosed_closure isClosed_closure).trans ?_⟩
  rw [Prime.rank_mod _ _ _ _ m, Prime.rank_mod _ _ _ _ m]
  exact key (Submodule.map_mono (Submodule.pi_mono fun _ _ => Rk.le_closure _)) (Submodule.pi_mono fun _ _ => Rk.le_closure _)
    (le_zero_iff.1 ((Rk.map_le ..).trans (by simp [Rk.pi, null]))) (by simp [Rk.pi, null])

theorem koszul_congr {V : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} Lᵐᵒᵖ)} {X' Y' : Part V} (same : Same Y X Y' X') (𝔹 : RamanujanBound.Axes (𝕐.all.deg H) r) (nef : Cvx 𝔹.h.1) (p : Cvx (a - 𝔹.h).1) : 
    Generic.koszul 𝔹 (Y'.mod X') a = Generic.koszul 𝔹 (Y.mod X) a := koszul_eq (π := fun a => a) (fun _ _ => rfl) (zero_mem (convex P).Convex) same.gap same.rank 𝔹 nef p

variable (C φ) (p : Cvx a.1) (q : Cvx b.1) (m : x ∈ 𝕐.all.deg H (b - a))

include p q in
theorem socle_map {x : α → _} (m : ∀ j, x j ∈ 𝕐.all.deg H (b - a)) : Rk (⨅ j, ((C.map φ).module.act a b (x j)).hom.ker) ⊥ = Rk (⨅ j, (C.module.act a b (x j)).hom.ker) ⊥ := by
  rw [Prime.Rk_socle _ p q m, Prime.Rk_socle _ p q m, ← Action.rk_map φ, ← Action.rk_map φ (.of _)]; rfl

include p q m in
theorem ker_map : Rk ((C.map φ).module.act a b x).hom.ker ⊥ = Rk (C.module.act a b x).hom.ker ⊥ := by simpa only [iInf_const] using C.socle_map φ p q fun _ : Unit => m

include p q m in
theorem coker_map : Rk ⊤ ((C.map φ).module.act a b x).hom.range = Rk ⊤ (C.module.act a b x).hom.range := by
  rw [← Rk.map_eq ((C.map φ).val_injective q), ← Rk.map_eq (C.val_injective q), range_act _ p q m, range_act _ p q m, Submodule.map_top, Submodule.map_top, range_val, range_val]
  exact (ENNReal.toReal_eq_toReal_iff' (Rk.ne_top _ _) (Rk.ne_top _ _)).1 (by simpa only [grow_img] using! Robustness.Values.ex_grow φ (Mx.fg_img (C.act b b 1)) (Mx.fg_img (C.act a b _)))

variable {C} in
theorem isWeak_map [Algebra ℚ K] [Algebra ℚ L] {κ} {u : Deg H} (k : Generic.IsWeak (𝕐.all.rich H) κ u C.module) (cv : Cvx u.1) (units : ∀ z ∈ κ.unit, Cvx z.g.1) :
    Generic.IsWeak (𝕐.all.rich H) κ u (C.map φ).module where
  finite p := (C.map φ).ne_top p ⊤ ⊥
  solid p z := have := (C.map φ).isLat p; le_bot_iff.1 (saturated_bot ((gauge_eq ..).symm.trans z))
  compact _ _ _ p q z := by have := (C.map φ).isLat p; simp only [gauge_eq]; exact Prime.exists_finset_inf (fun i => have := (C.map φ).isLat (q i); saturated_bot.comap _) z
  unit := by
    rintro a _ p z n rfl
    have q : Cvx (a + z.g).1 := Limit.Divisors.add_mem p (units z n); have m : z.x ∈ 𝕐.all.deg H (a + z.g - a) := by rw [add_sub_cancel_left]; exact z.mem
    have := (C.map φ).isLat p; have := (C.map φ).isLat q; obtain ⟨x, y⟩ := k.unit p z n rfl
    exact ⟨LinearMap.ker_eq_bot.1 (le_bot_iff.1 (saturated_bot ((C.ker_map φ p q m).trans (Rk.eq_zero (LinearMap.ker_eq_bot.2 x).le)))),
      LinearMap.range_eq_top.1 (top_unique (saturated_iff_fg.2 (Submodule.fg_range _) ((C.coker_map φ p q m).trans (Rk.eq_zero (LinearMap.range_eq_top.2 y).ge))))⟩
  kill {a} p z n (q : Cvx (a + z.g).1) := by
    have m : z.x ∈ 𝕐.all.deg H (a + z.g - a) := by rw [add_sub_cancel_left]; exact z.mem
    have := congrArg (grow φ) (C.range_act p q m)
    rw [k.kill p z n q, grow_img, ModuleCat.hom_zero, LinearMap.range_zero, Submodule.map_bot, (gc_grow φ).l_bot] at this
    exact ModuleCat.hom_ext (LinearMap.range_eq_bot.1 (Submodule.map_injective_of_injective ((C.map φ).val_injective q) (((C.map φ).range_act p q m).trans (by simpa using! this.symm))))
  thick {a _} p z := ((k.thick p z).and self_mem_nhdsWithin).mono fun θ ⟨l, o⟩ s i m => (l s i m).trans_eq' <| by
    have q : Cvx (a + θ • u).1 := Limit.Divisors.add_mem p (Limit.Divisors.smul_mem (le_of_lt o) cv)
    rw [← add_sub_cancel_left a (θ • u)] at m
    simp only [Robustness.Hodge.kernelCokernelLength₂, gauge_eq, C.ker_map φ p q m, C.coker_map φ p q m]
  central := k.central

end FormsAsCovers.Summit.Weak.Cone
