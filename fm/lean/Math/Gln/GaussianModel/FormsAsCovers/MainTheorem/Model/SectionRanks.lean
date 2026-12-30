import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Basic
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Matrices
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.ApproximateSections

noncomputable section
namespace FormsAsCovers.Summit.Model
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Filter Topology Matrix Tests.Filtration
open scoped ENNReal

section
variable {P A K : Type} [Ring A] [OpField K] {S : Tests.Space P} {d : ℕ} {F : Tests.Filtration S d A} {H : S.Convex} (M : GrMod (F.deg H) (ModuleCat.{0} Kᵐᵒᵖ))
  {a b c : S.under H} {s t : A}

def dim (a : S.under H) : ℝ := (elen (M.obj a)).toReal

def reach (a b : S.under H) (s : A) : ℝ := (Rk (M.act a b (F.of (b - a) s)).hom.range ⊥).toReal

variable {M}

theorem dim_nonneg : 0 ≤ dim M a := ENNReal.toReal_nonneg

theorem reach_nonneg : 0 ≤ reach M a b s := ENNReal.toReal_nonneg

theorem reach_one : reach M a a 1 = dim M a := by rw [reach, sub_self, of_one, M.act_one, ModuleCat.hom_id, LinearMap.range_id]; rfl

theorem Matrices.IsMatrixModel.reach {n ι} {R : Matrices F K n} (h : R.IsMatrixModel M ι) (m : s ∈ F.sec ↑(b - a)) : reach M a b s = Mx.rk (R.act a b s) := by
  rw [Model.reach, (h.shows a).rank (h.shows b).ker (R.mul_one m) (h.comm m), ENNReal.toReal_ofReal (Mx.rk_nonneg _)]

theorem Rk_row_ne_top (h : elen (M.obj a) ≠ ∞) (U V : Submodule Kᵐᵒᵖ (M.obj a)) : Rk U V ≠ ∞ := ne_top_of_le_ne_top h (Rk.mono le_top bot_le)

theorem Rk_range_ne_top (h : elen (M.obj a) ≠ ∞) (f : M.obj a ⟶ M.obj b) : Rk f.hom.range ⊥ ≠ ∞ := Rk.range_left f.hom _ ▸ Rk_row_ne_top h _ _

theorem ker_eq (h : elen (M.obj a) ≠ ∞) : (Rk (M.act a b (F.of (b - a) s)).hom.ker ⊥).toReal = dim M a - reach M a b s := by
  rw [eq_sub_iff_add_eq', reach, ← ENNReal.toReal_add (Rk_range_ne_top h _) (Rk_row_ne_top h _ _), Rk.range_add_ker]; rfl

theorem coker_eq (h : elen (M.obj b) ≠ ∞) : (Rk ⊤ (M.act a b (F.of (b - a) s)).hom.range).toReal = dim M b - reach M a b s := by
  rw [eq_sub_iff_add_eq, reach, ← ENNReal.toReal_add (Rk_row_ne_top h _ _) (Rk_row_ne_top h _ _), Rk.add_of_le le_top bot_le]; rfl

theorem reach_le_left (h : elen (M.obj a) ≠ ∞) : reach M a b s ≤ dim M a := sub_nonneg.1 (ENNReal.toReal_nonneg.trans_eq (ker_eq h))

theorem reach_le_right (h : elen (M.obj b) ≠ ∞) : reach M a b s ≤ dim M b := sub_nonneg.1 (ENNReal.toReal_nonneg.trans_eq (coker_eq h))

theorem reach_mul_le (h : elen (M.obj a) ≠ ∞) (m : s ∈ F.sec ↑(b - a)) (n : t ∈ F.sec ↑(c - b)) : reach M a c (t * s) ≤ reach M a b s :=
  ENNReal.toReal_mono (Rk_range_ne_top h _) <| by
    simpa only [← act_of M m n, ModuleCat.hom_comp, LinearMap.range_comp, Submodule.map_bot] using Rk.map_le (M.act b c (F.of (c - b) t)).hom _ ⊥

theorem reach_mul_le' (h : elen (M.obj b) ≠ ∞) (m : s ∈ F.sec ↑(b - a)) (n : t ∈ F.sec ↑(c - b)) : reach M a c (t * s) ≤ reach M b c t :=
  ENNReal.toReal_mono (Rk_range_ne_top h _) (Rk.mono_left (act_of M m n ▸ LinearMap.range_comp_le_range ..))

theorem reach_add_le (h : elen (M.obj a) ≠ ∞) (m : s ∈ F.sec ↑(b - a)) (n : t ∈ F.sec ↑(b - a)) : reach M a b (s + t) ≤ reach M a b s + reach M a b t := by
  refine ENNReal.toReal_le_add ?_ (Rk_range_ne_top h _) (Rk_range_ne_top h _)
  grw [of_add m n, map_add, ModuleCat.hom_add, LinearMap.range_add_le, Rk.sup_le_add]

theorem eq_zero_of_reach [IsLat K (M.obj b)] (h : reach M a b s = 0) : M.act a b (F.of (b - a) s) = 0 :=
  ModuleCat.hom_ext (LinearMap.range_le_bot_iff _ |>.1 (saturated_bot (by simpa [reach, ENNReal.toReal_eq_zero_iff] using h)))

end

namespace Over
variable {P I : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b v w : Deg H} {s : Y.Ring} {r r' : ℝ}

theorem loss_nonneg (M : Y.Mod H) (a b s) : 0 ≤ loss M a b s := by unfold loss; positivity

theorem loss_eq (f : elen (M.obj a) ≠ ∞) (g : elen (M.obj b) ≠ ∞) : loss M a b s = dim M a + dim M b - 2 * reach M a b s := by rw [loss, ker_eq f, coker_eq g]; ring

def Kernels (M : Y.Mod H) (a v : Deg H) (r : ℝ) : Prop := ∀ s ∈ Y.all.sec v, IsUnit s → dim M a ≤ reach M a (a + v) s + r

def AreUniformlyThick (l : Filter I) (M : I → Y.Mod H) : Prop := ∀ a, ∀ ε > 0, ∃ δ > 0, ∀ᶠ i in l, ∀ θ ∈ Set.Ioc 0 δ, ∀ s ∈ Y.all.sec (θ • H.1), 1 - δ ≤ ‖Y.fn s‖ →
  loss (M i) (a - θ • (convex P).polar H) a s ≤ ε

theorem thin_nonneg (M : Y.Mod H) (a v) : 0 ≤ thin M a v := Real.iSup_nonneg fun _ => loss_nonneg ..

theorem loss_le_thin (f : elen (M.obj a) ≠ ∞) (g : elen (M.obj (a + v)) ≠ ∞) (m : s ∈ Y.all.sec v) (u : IsUnit s) : loss M a (a + v) s ≤ thin M a v :=
  le_ciSup (f := fun s : {s // s ∈ Y.all.sec v ∧ IsUnit s} => loss M a (a + v) s)
    ⟨_, Set.forall_mem_range.2 fun _ => (loss_eq f g).trans_le (sub_le_self _ (mul_nonneg zero_le_two reach_nonneg))⟩ ⟨s, m, u⟩

theorem kernels_iff (f : elen (M.obj a) ≠ ∞) (g : elen (M.obj (a + v)) ≠ ∞) (c : IsConvex v.1) : Kernels M a v r ↔ thin M a v ≤ 2 * r + (dim M (a + v) - dim M a) := by
  have : Nonempty {s // s ∈ Y.all.sec v ∧ IsUnit s} := let ⟨_, h⟩ := Y.exists_central c; ⟨_, h⟩
  exact ⟨fun h => ciSup_le fun s => by linarith [loss_eq (s := s) f g, h s s.2.1 s.2.2], fun h s m u => by linarith [loss_eq (s := s) f g, loss_le_thin f g m u]⟩

theorem Kernels.mono (h : Kernels M a v r) (l : r ≤ r') : Kernels M a v r' := fun s m u => by linarith [h s m u]

theorem Kernels.anti (h : Kernels M a v r) (f : elen (M.obj a) ≠ ∞) (c : IsConvex (v - w).1) : Kernels M a w r := fun s m u => by
  obtain ⟨z, n, k⟩ := Y.exists_central c
  exact (h _ (by simpa using Y.all.mul n m) (k.mul u)).trans (add_le_add (reach_mul_le f (by simpa using m) (by simpa using n)) le_rfl)

theorem IsOver.reach_const (h : IsOver M a) (c) : reach M a a (Y.const c) = ‖UltraPower.mk late c‖ * dim M a := by
  obtain ⟨n, ι, h⟩ := h
  obtain ⟨E, o, s⟩ := IsEven.exists_odd (ρ := fun c => mul M a a (Y.const c)) h (UltraPower.mk_surjective late)
  have k c : reach M a a (Y.const c) = ‖UltraPower.mk late c‖ * Mx.rk E := by
    rw [reach, s.rank s.ker (A := ev (UltraPower.mk late c) • E) (by rw [Matrix.smul_mul, s.idem]) fun v => by rw [smul_mulVec, s.fix, ← h.2],
      ENNReal.toReal_ofReal (Mx.rk_nonneg _), Mx.rk_smul ((lies_ev _).apart o disjoint_halves), rkOf_field, norm_hom]
  rw [← reach_one, ← map_one Y.const, k, k, map_one, norm_one, _root_.one_mul]

theorem Kernels.le (h : Kernels M a v r) (o : IsOver M a) (c : IsConvex v.1) (m : s ∈ Y.all.sec v) : dim M a * ‖Y.fn s‖ ≤ reach M a (a + v) s + r := by
  obtain ⟨z, n, c, l, u⟩ := exists_completion c m
  have k : z * Y.const c ∈ Y.all.sec v := by simpa using Y.all.mul n (Y.const_mem_sec c)
  have := h _ (add_mem m k) u
  rw [← add_sub_cancel_left a v] at m n k
  grw [reach_add_le o.finite m k, reach_mul_le o.finite (const_mem_sub c a) n, o.reach_const] at this
  linarith [mul_le_mul_of_nonneg_right l (dim_nonneg (M := M) (a := a))]

end Over
end FormsAsCovers.Summit.Model
