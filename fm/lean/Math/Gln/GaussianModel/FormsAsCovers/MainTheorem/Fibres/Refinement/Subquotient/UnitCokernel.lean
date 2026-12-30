import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.TorsionFree

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Submodule Products Products.Rough Filter Topology Tests.Filtration
open Grand.Limit (Divisors IsConvex)

variable {P K : Type} [Divisors P] [OpField K] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}
  {a b c f g h Φ z z' : Deg H} {e r : ℝ} (T : GradedSubmodules M)

def reached (g : Deg H) (s : Y.Ring) (b : Deg H) := (M.act (b - g) b (Y.all.of g s)).hom.range ⊔ T.1 b

def IsThin (b g : Deg H) (r : ℝ) : Prop := ∀ s ∈ Y.all.sec g, IsUnit s → ex ⊤ (reached T g s b) ≤ r

theorem isKept_submodule : IsKept M T.1 := fun _ _ _ _ => map_le_iff_le_comap.2 fun _ m => GradedSubmodules.act_mem T m ..

theorem isKept_reached (g s) : IsKept M (reached T g s) := fun a b y m => (Submodule.map_sup ..).trans_le <| sup_le_sup
  (by rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩; exact ⟨_, act_comm (b := b - g) y m (of_mem ..) (by abel) (sub_add_cancel ..) v⟩) (isKept_submodule T m)

variable {T} [HasLengths M]

theorem IsThin.mono (t : IsThin T b g r) (c : IsConvex (g - f).1) : IsThin T b f r := fun s m unit => by
  obtain ⟨y, k, inv⟩ := Y.exists_central c
  refine (ex_mono le_rfl (sup_le_sup_right ?_ _)).trans (t (s * y) (add_sub_cancel f g ▸ Y.all.mul m k) (unit.mul inv))
  rintro _ ⟨v, rfl⟩
  rw [of_mul m k (add_sub_cancel ..)]; exact ⟨_, act_act (b := b - f) (of_mem ..) (by abel) _ v⟩

theorem IsThin.le {s} (t : IsThin T b g r) (l : r ≤ s) : IsThin T b g s := fun x m u => (t x m u).trans l

namespace IsFree
variable (F : IsFree z z' T)
include F

theorem window {V} (kept : IsKept M V) {n : ℕ} (p : IsConvex a.1) (lo : IsConvex (b - a).1) (hi : IsConvex (n • a - b).1) : ex ⊤ (V b) ≤ (d + 1) ^ (n * d + 1) * ex ⊤ (V a) := by
  have inv : (0 : ℝ) ≤ (n * d + 1 : ℝ)⁻¹ := by positivity
  obtain ⟨g, c, k, rfl⟩ : ∃ g : Deg H, IsConvex g.1 ∧ IsConvex (a - d • g).1 ∧ a + (n * d + 1) • g = b := ⟨(n * d + 1 : ℝ)⁻¹ • (b - a), Divisors.smul_mem inv lo,
    Products.Lat.conv (Divisors.smul_mem inv (Divisors.add_mem (Divisors.smul_mem d.cast_nonneg (Divisors.add_mem hi p)) p)) (by ext; simp; field_simp; ring), by ext; simp; field_simp; ring⟩
  clear lo hi
  induction n * d + 1 with
  | zero => rw [zero_nsmul, add_zero]; simp
  | succ j ih =>
    obtain ⟨x, div⟩ := Lat.exists_divides Y c
    rw [← iSup_range (b := a + j • g) (c := a + (j + 1) • g) (fun _ => of_mem ..)
      (F.exact (a := a - d • g + j • g) (δ := d • g) div c (Divisors.add_mem k (nsmul_mem (S := cone H) c j))) (by rw [Nat.add_sub_cancel]; abel) (by module)]
    refine (ex_iSup_le ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => le_trans ?_ ih).trans_eq (by simp; ring))
    rw [← Submodule.map_top]; exact (ex_mono le_rfl (kept (by rw [succ_nsmul, ← add_assoc, add_sub_cancel_left]; exact of_mem ..))).trans (ex_map_le ..)

theorem isThin (t : IsThin T a g r) {n : ℕ} (p : IsConvex a.1) (lo : IsConvex (b - a).1) (hi : IsConvex (n • a - b).1) : IsThin T b g ((d + 1) ^ (n * d + 1) * r) :=
  fun s m u => (F.window (isKept_reached T g s) p lo hi).trans (mul_le_mul_of_nonneg_left (t s m u) (by positivity))

variable (slant : Slant X Φ.1 z.1 z'.1 e) {u : ℝ × ℝ × ℝ} (eff : X.Effective (twists Φ z z' u).1) (p : IsConvex b.1) (q : IsConvex c.1) (eq : b + twists Φ z z' u = c)
include slant eff p q eq

theorem size_le : ex ⊤ (T.1 b) ≤ ex ⊤ (T.1 c) := by
  have key (a) : dm (⊤ : Submodule Kᵐᵒᵖ ((GradedSubmodules.quot T).obj a)) = ex ⊤ (T.1 a) := by simpa using! ex_map (T.1 a).mkQ ⊤ ⊥
  obtain ⟨τ⟩ := F.broad slant eff
  rw [← key, ← key]; exact (length_map_of_injective (τ.injective p q eq) ⊤).ge.trans (dim_submodule_mono le_top)

theorem between (t : IsThin T c f r) (low : X.Effective (b - g - (c - f)).1) (x : IsConvex f.1) (y : IsConvex g.1) (w : IsConvex (b - g).1) : IsThin T b g r := fun s m unit => by
  obtain ⟨⟨σ, i, up⟩, ⟨τ, j, down⟩, v, mem, inv⟩ := And.intro (eff Y) (And.intro (low Y) (Y.exists_central (slant.isConvex (abs_nonneg u))))
  have inj := F.injects slant (abs_nonneg u) mem inv
  have k := slant.isConvex (neg_le_iff_add_nonneg'.1 (neg_le_abs u))
  have size := F.size_le slant eff p q eq
  rw [map_add] at k
  generalize twists Φ z z' |u| = e, twists Φ z z' u = a at *
  have all : σ * s * τ ∈ Y.all.sec f := one_mul (σ * s * τ) ▸ ((up.mul (.of_mem y m)).mul down).mem x (le_of_eq (by simp [← eq]; abel)) (Y.all.one le_rfl)
  have first : v * σ ∈ Y.all.sec ↑(a + e) := up.mem k (add_comm ..).le mem
  refine le_trans ?_ (t _ all ((i.mul unit).mul j))
  suffices ex (M.act (c - f) c (Y.all.of f (σ * s * τ))).hom.range (T.1 c) ≤ ex (M.act (b - g) b (Y.all.of g s)).hom.range (T.1 b) by
    rw [ex_eq', ex_eq' _ (T.1 b)] at this; rw [ex_of_le le_top, ex_of_le le_top] at size ⊢; unfold reached; linarith
  refine (ex_mono (A' := (T.1 (c + e)).comap (M.act c _ (Y.all.of e v)).hom) le_rfl fun w m => (Quotient.mk_eq_zero _).1
    (inj.inj q rfl (((Quotient.mk_eq_zero (T.1 (c + e))).2 m).trans (map_zero ((GradedSubmodules.quot T).act c (c + e) (Y.all.of e v)).hom).symm))).trans ((ex_map ..).ge.trans ((ex_mono ?_
      (map_le_iff_le_comap.2 fun _ m => GradedSubmodules.act_mem T m ..)).trans (ex_map_le (M.act b (c + e) (Y.all.of (a + e) (v * σ))).hom ..)))
  rintro _ ⟨_, ⟨o, rfl⟩, rfl⟩
  obtain ⟨w, same⟩ := F.exists_image down w (add_sub_cancel ..) o
  have sum : b - g - (c - f) + (a + e + g) = e + f := by rw [← eq]; abel
  replace same := fun p q => @same (a + e + g) _ p q (Y.all.mul first m)
  rw [sum, show b - g + (a + e + g) = c + e by rw [← eq]; abel, of_mul first m rfl, mul_assoc v.1, mul_assoc v.1, of_mul mem all rfl] at same
  exact ⟨_, ⟨w, rfl⟩, (act_act (of_mem ..) (sub_add_cancel ..) _ w).trans ((same (Divisors.add_mem inj.1 x) (Divisors.add_mem q inj.1)).trans
    (act_act (of_mem ..) (sub_add_cancel ..) _ o).symm)⟩

end IsFree
end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
