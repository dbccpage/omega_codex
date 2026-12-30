import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.GenericPoint.GenericSemistability

noncomputable section

namespace FormsAsCovers.Summit.Products.Generic

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand.Limit RamanujanBound Filter Topology Products.Lat Products.Lat.Stage Finset Steps

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Lat.Frame ι X H} {W : Lat.Stage F} {r : ℝ} {Z : W.Sub} {ν : ι → Deg H} {k : ℕ}

theorem narrow_tiny (t : F.Tiny ν) (cv : ∀ n, IsConvex (ν n).1) (S : ℕ) {p : ℚ≥0 × ι → Prop} (h : ∀ᶠ x in F.narrow, p x) :
    ∀ᶠ n : ι in F.𝒰, ∃ c, p (c, n) ∧ ∀ j ≤ S, F.Within (c, n) (j • ν n) := by
  obtain ⟨c, h, pos : 0 < c⟩ := ((eventually_curry_iff.1 h).and self_mem_nhdsWithin).exists
  filter_upwards [h, (eventually_all_finset (Iic S)).2 fun j _ => t.nsmul j c (by positivity)] with n h k
  exact ⟨c, h, fun j l => ⟨Rough.convex_nsmul (cv n) j, (k j (mem_Iic.2 l)).2⟩⟩

abbrev diff (W : Lat.Stage F) (n) (z : Fin k → Subring.center ((W.Y n).all.Alg H)) (a : Finset (Fin k) → Deg H) := Model.block (W.M n) a a fun U T => (Koszul.coef z U T).1

def defect (n) (z : Fin k → Subring.center ((W.Y n).all.Alg H)) {a : Finset (Fin k) → Deg H} (V : ∀ U, Submodule (W.Y n).Cᵐᵒᵖ ((W.M n).obj (a U))) : ℝ :=
  2 * xs ⊤ ((diff W n z a).range ⊔ .pi .univ V) - xs ⊤ (.pi .univ V)

theorem defect_le (n z) {a : Finset (Fin k) → Deg H} (A B : ∀ U, Submodule (W.Y n).Cᵐᵒᵖ ((W.M n).obj (a U))) :
    defect n z B ≤ defect n z A + ∑ U, (xs (A U) (B U) + xs (B U) (A U)) := by
  simp only [defect, sum_add_distrib, ← relLength_pi₂]
  generalize Submodule.pi .univ A = A, Submodule.pi .univ B = B, (diff W n z a).range = R
  have := (relLength_sup_le₂ R A (R ⊔ B)).trans (add_le_add (relLength_eq_zero_of_le le_sup_left).le (relLength_mono₂ le_rfl le_sup_right))
  linarith [relLength_triangle₂ ⊤ (R ⊔ A) (R ⊔ B), excess_eq_sup_bot_sub_bot A B, sup_comm B A ▸ excess_eq_sup_bot_sub_bot B A, relLength_of_le₂ (le_top (a := A)), relLength_of_le₂ (le_top (a := B))]

theorem range_diff {n} {z : Fin k → _} {e c : Deg H} {a} (m : ∀ j, Subtype.val (z j) ∈ (W.Y n).all.deg H e) (eq : ∀ U, c + #U • e = a U) : (diff W n z a).range ≤ (diff W n z a).ker := by
  obtain rfl := funext eq; rintro _ ⟨v, rfl⟩; exact Rough.diff_diff m v

theorem defect_map {n} {z y : Fin k → Subring.center ((W.Y n).all.Alg H)} {a b : Finset (Fin k) → Deg H} {A : ∀ U, Submodule (W.Y n).Cᵐᵒᵖ ((W.M n).obj (a U))}
    {B : ∀ U, Submodule (W.Y n).Cᵐᵒᵖ ((W.M n).obj (b U))}
    (f : ∀ U, (W.M n).obj (a U) →ₗ[(W.Y n).Cᵐᵒᵖ] (W.M n).obj (b U)) (comm : ∀ U, ∀ j ∈ U, ∀ v, (W.M n).act _ (b U) (y j) (f (U.erase j) v) = f U ((W.M n).act _ _ (z j) v))
    (le : ∀ U, A U ≤ Submodule.comap (f U) (B U)) (near : ∀ U, 2 * xs ⊤ (f U).range + xs ⊤ (A U) - xs ⊤ (B U) ≤ r) : defect n y B ≤ defect n z A + 2 ^ k * r := by
  have onto : xs ⊤ (.map (LinearMap.piMap f) ⊤) ≤ ∑ U, xs ⊤ (f U).range := by
    rw [← relLength_pi₂, Submodule.pi_top]; refine relLength_mono₂ le_rfl fun v m => ?_
    choose w e using (m · trivial); exact ⟨w, trivial, funext e⟩
  have key := (relLength_triangle₂ ⊤ _ ((diff W n y b).range ⊔ .pi .univ B)).trans (add_le_add onto ((relLength_mono₂ le_rfl ((Submodule.map_sup (diff W n z a).range (.pi .univ A) (LinearMap.piMap f)).trans_le (sup_le_sup (by
    rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; refine ⟨LinearMap.piMap f v, funext fun U => ?_⟩
    simp only [LinearMap.coe_piMap, Pi.map_apply, Model.block_apply, Koszul.coef, AddSubmonoidClass.coe_finsetSum, map_sum, ModuleCat.hom_sum, LinearMap.sum_apply]
    refine sum_congr rfl fun T _ => sum_congr rfl fun j m => ?_
    split; swap; · simp
    subst T; rw [Koszul.sign, prod_ite, prod_const_one, mul_one, prod_const, neg_one_pow_eq_ite]; split <;> simp [comm U j m])
      ((Submodule.map_le_iff_le_comap (q := .pi .univ B)).2 fun v m U t => le U (m U t))))).trans (relLength_map_le₂ _ ⊤ ((diff W n z a).range ⊔ .pi .univ A))))
  have sum := sum_le_card_nsmul univ _ _ fun U _ => near U
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← relLength_pi₂ _ A, ← relLength_pi₂ _ B, Submodule.pi_top, Submodule.pi_top] at sum
  simp only [card_univ, Fintype.card_finset, Fintype.card_fin, nsmul_eq_mul, defect] at sum ⊢; push_cast at sum; linarith

namespace Site

variable (S : Site W) (slow : S.g .slow = 1)
include slow

theorem length_near {T U : ℕ → W.Sub} (h : IsFamily S.L S.g T) (k : IsFamily S.L S.g U) (t : F.Tiny ν) {ρ : ι → ℕ → Deg H} (eq : ∀ n i, ν n + F.deg (S.far i) n = ρ n i) (p : 0 < r) :
    S.GenericLengthLe (fun n i => |xs ((T (2 ^ i) n).1 (ρ n i)) ((U (2 ^ i) n).1 _) - excess S.L S.g T U * S.unit n i|) r :=
  (eventually_curry_iff.1 ((h.tendsto_near k (o := ν + F.deg S.g) (ρ := ρ) t.congr (by simp [← eq, far_eq, F.deg_add, add_assoc])).eventually
    (eventually_abs_sub_lt _ p))).mono fun n h => h.mono fun i h => by
    rw [slow, NNRat.cast_one, div_one, ← unit.eq_1 S, div_sub' (S.unit_pos n i).ne', abs_div, abs_of_pos (S.unit_pos n i), div_lt_iff₀ (S.unit_pos n i), mul_comm] at h
    exact h.le

theorem eventually_low (h : ∀ δ > 0, W.plain.Formula (Function.update S.g .slow δ) S.N) (p : 0 < r) : ∀ᶠ k : ℕ in atTop, ∀ δ ∈ Set.Ioc (0 : ℚ≥0) 1, ∀ a,
    F.Near (Function.update S.g .slow δ + S.L.up k) a → ∀ᶠ n in F.𝒰, |xs ⊤ ((S.N n).1 (a n)) / W.unit n / (δ * k) - excess S.L S.g (fun _ => ⊤) S.rel| < r := by
  filter_upwards [((Grows.const ⊤).tendsto (Grows.const (L := S.L) S.N) S.g).eventually (eventually_abs_sub_lt _ p)] with k l δ ⟨δ0, one⟩ a near
  have lin := (isLinear (h δ δ0)).add (S.L.up k); have e := (IsLinear.top lin.pos).excess_add_slow_of_isLinear lin (1 - δ)
  rw [show Function.update S.g .slow δ + S.L.up k + Dir.slow.by (1 - δ) = S.g + S.L.up k by ext1 i; cases i <;> simp [Leg.up, slow, add_tsub_cancel_of_le one]] at e
  refine ((Tendsto.div_const (scales_near (.top lin.pos) lin near) _).sub_const _).abs.eventually_lt_const (lt_of_eq_of_lt ?_ l)
  rw [e]; congr 2; simp [Leg.up, show ((1 - δ : ℚ≥0) : ℝ) = 1 - δ from eq_sub_of_add_eq (mod_cast tsub_add_cancel_of_le one)]; field_simp; ring

theorem coker_le (pos : S.g.Pos) (t : F.Tiny ν) (cv : ∀ n, IsConvex (ν n).1) {z : ∀ n, _} (mem : ∀ n, Subtype.val (z n) ∈ (W.Y n).all.sec (ν n)) (inv : ∀ n, IsUnit (z n).1)
    {ρ : ι → ℕ → Deg H} (eq : ∀ n i, ν n + F.deg (S.far i) n = ρ n i) (p : 0 < r) :
    S.GenericLengthLe (fun n i => xs ⊤ ((W.M n).act (F.deg (S.far i) n) (ρ n i) ((W.Y n).all.cen (ν n) (z n))).hom.range) r := by
  filter_upwards [narrow_tiny t cv 1 (narrow_step (S.g + S.L.up 1 + Dir.slow.by 0) (⊤ : W.Sub) ((pos.add _).add _) (show 0 < r / 7 by positivity))] with n ⟨_, h, w⟩
  let u := Shifted.central (W.M n) (ν n) ((W.Y n).all.cen (ν n) (z n))
  have one := one_nsmul (ν n) ▸ w 1 le_rfl
  replace h := (h (w 0 zero_le_one) one (by simpa) (mem n) (inv n) (add_eq_left.2 (zero_smul ..)) (add_comm ..)).2
  have key := eventually_colength_near (α := Unit) (x := r * W.unit n) S.L (fun _ => cv n) (fun _ a => .pi .univ fun l => (u.map ⊤).1 (a l))
    (fun _ _ _ _ _ _ _ _ => Submodule.map_le_iff_le_comap.2 fun v m l t => GradedSubmodules.act_mem _ (m l t) _ _) (o := fun _ => S.g) (fun _ => slow) one_pos one_pos 0
  simp only [← Submodule.pi_top .univ, relLength_pi₂, Fintype.sum_unique] at key
  rw [(Sub.IsTame.top ((pos.add _).add _)).jump] at h
  refine (key (by rw [u.map_apply (add_comm ..), div_lt_iff₀ (by simp)]; exact h.trans_lt (by simp; linarith [mul_pos p (W.pos n)]))).mono fun i l => ?_
  rw [← S.far_eq, u.map_apply (add_comm ..), GradedSubmodules.top_apply, Submodule.map_top, eq] at l; exact l.trans_eq (by rw [unit]; ring)

end Site

end FormsAsCovers.Summit.Products.Generic
