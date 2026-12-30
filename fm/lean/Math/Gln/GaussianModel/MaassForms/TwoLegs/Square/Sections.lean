import Gln.GaussianModel.Foundations.Integers.Basic
import Gln.GaussianModel.Foundations.Sites.Independence

noncomputable section
namespace Maass.Legs.Square
open GaussianFoundations Lin.Sub Filter Topology

variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {𝒦 : Filter (L.Sub Unit)} {ε : ℝ}

def HasSections (K : L.Sub Unit) (ε : ℝ) (X : L.Sub ι) : Prop := ∃ S, Neutral S ∧ rk X - ε ≤ rk S ∧ exc S (X ⊔ K.pow ι) ≤ ε * (1 - rk K)

structure Jets (𝒦 : Filter (L.Sub Unit)) : Prop where
  rk_lt : ∀ᶠ K in 𝒦, rk K < 1
  off {R : Set Site} : R.Countable → ∀ᶠ K in 𝒦, On Rᶜ K
  fills (ι : Type) [Finite ι] : ∀ ε > 0, ∀ᶠ K in 𝒦, ∀ S : L.Sub ι, Neutral S → (rk S - ε) * (1 - rk K) ≤ exc S (K.pow ι)

namespace Jets
variable (J : Jets 𝒦)
include J

theorem indep (X : L.Sub ι) : ∀ᶠ K in 𝒦, Indep X K := by
  obtain ⟨R, c, h⟩ := Sited.exists_fixed X
  exact (J.off c).mono fun K o => ⟨R, ⟨R, le_rfl, c, h⟩, o⟩

theorem rk_le (X : L.Sub ι) (e : 0 < ε) :
    ∀ᶠ K in 𝒦, ∀ (S : L.Sub ι) (a : ℝ), Neutral S → exc S (X ⊔ K.pow ι) ≤ a * (1 - rk K) → rk S ≤ rk X + a + ε := by
  filter_upwards [J.rk_lt, J.indep X, J.fills ι ε e] with K lt i f S a n h
  have t := excess_triangle₄ S (X ⊔ K.pow ι) (K.pow ι)
  have u := excess_sup_le₂ X (K.pow ι) (K.pow ι)
  rw [exc_pow_eq_rk_mul_one_sub i, excess_self₃] at u
  exact le_of_mul_le_mul_right (by linarith [f S n]) (sub_pos.2 lt)

def cls : Class L where
  Mem X := ∀ ε > 0, ∀ᶠ K in 𝒦, HasSections K ε X
  top ε e := J.rk_lt.mono fun K lt => ⟨⊤, Class.top _, by linarith, by simpa using mul_nonneg e.le (sub_pos.2 lt).le⟩
  inf {ι _ X Y} x y ε e := by
    have p : 0 < ε / 5 := by positivity
    filter_upwards [J.rk_lt, x _ p, y _ p, J.indep X, J.indep Y, J.rk_le (X ⊔ Y) p] with K lt ⟨S, s, a, b⟩ ⟨T, t, c, d⟩ i j le
    have := le (S ⊔ T) (2 * (ε / 5)) (Class.sup _ s t) (by rw [sup_sup_distrib_right X]; exact (excess_sup_sup ..).trans (by linarith))
    refine ⟨S ⊓ T, Class.inf _ s t, by linarith [rk_sup_add_inf S T, rk_sup_add_inf X Y], ?_⟩
    rw [inf_sup_pow i j]
    exact (excess_inf_inf ..).trans (by nlinarith)
  map {ι κ _ _ f X} x ε e := by
    have p : 0 < ε / 3 := by positivity
    filter_upwards [J.rk_lt, x _ p, J.indep X, J.indep (ker f : L.Sub ι), J.indep (X.map f), J.rk_le (X ⊓ ker f) p] with K lt ⟨S, s, a, b⟩ i j k le
    have := le (S ⊓ ker f) (ε / 3) (by in_class) (by
      rw [inf_sup_pow i j]; exact (excess_inf_inf ..).trans (by rwa [excess_eq_zero₂.2 le_sup_left, add_zero]))
    refine ⟨S.map f, Class.map _ s, by linarith [rk_exact f S, rk_exact f X], ?_⟩
    have l : (X ⊔ K.pow ι).map f ≤ X.map f ⊔ K.pow κ := by
      rw [Lin.Sub.map_le_iff, comap_sup_pow k]; exact sup_le_sup_right (Lin.Sub.map_le_iff.1 le_rfl) _
    exact (excess_mono₃ le_rfl l).trans ((excess_map_le₃ ..).trans (by nlinarith))
  comap {ι κ _ _ f X} x ε e := by
    have p : 0 < ε / 3 := by positivity
    filter_upwards [J.rk_lt, x _ p, J.indep X, J.rk_le (Lin.Sub.map f ⊤ ⊔ X) p] with K lt ⟨S, s, a, b⟩ i le
    have := le (Lin.Sub.map f ⊤ ⊔ S) (ε / 3) (by in_class) (by rw [sup_assoc]; exact (excess_sup_sup ..).trans (by simpa using b))
    refine ⟨S.comap f, Class.comap _ s, by simp only [rk_comap, exc]; linarith, ?_⟩
    rw [← comap_sup_pow i]
    exact (excess_comap_le₄ ..).trans (by nlinarith)

theorem cls_apply {X : L.Sub ι} : J.cls X ↔ ∀ ε > 0, ∀ᶠ K in 𝒦, HasSections K ε X := .rfl

theorem neutral_le : Neutral ≤ J.cls := fun ι _ X n ε e => J.rk_lt.mono fun K lt =>
  ⟨X, n, by linarith, by rw [excess_eq_zero₂.2 le_sup_left]; exact mul_nonneg e.le (sub_pos.2 lt).le⟩

theorem closed : J.cls.Closed := fun ι _ => isClosed_of_closure_subset fun X m ε e => by
  obtain ⟨Y, y, d⟩ := Metric.mem_closure_iff.1 m _ (half_pos e)
  filter_upwards [J.rk_lt, y _ (half_pos e), J.indep X, J.indep Y] with K lt ⟨S, s, a, b⟩ i j
  refine ⟨S, s, by linarith [(abs_le.1 (abs_rk_sub_le X Y)).2], (excess_triangle₄ _ (Y ⊔ K.pow ι) _).trans ?_⟩
  rw [excess_sup_pow₂ j i]
  nlinarith [excess_le_dist₂ Y X, dist_comm X Y]

end Jets
end Maass.Legs.Square
