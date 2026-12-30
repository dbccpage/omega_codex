import Gln.GaussianModel.RankTwo.Congruence.Fibre.GaussFibre.Defs
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Multiplicities

noncomputable section
namespace RankTwoForms.Congruence.Fibre
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Heights Heights.Complete Filter Topology
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {U V W U' W' S Y Z M : K.Mod Unit} {b k k' η η' Λ : ℝ} {m : Level}

namespace Keeps
variable (g : Weight P) (X : Space K P)

def excess (U W : K.Mod Unit) : ℝ := (g fun z => len U (W ⊔ sub (X.kernel z))) / X.rank

theorem share_eq (k U) : X.share g (fun _ => k) U = excess g X U (twist k X.lat) := rfl

theorem excess_of_le (h : U ≤ W) : excess g X U W = 0 := by simp [excess, len_of_le (le_sup_of_le_left h)]

theorem excess_sup (U V W) (w : U ⊔ V ≲ W := by within) : excess g X (U ⊔ V) W = excess g X U (V ⊔ W) + excess g X V W := by
  simp only [excess, len_sup_eq U V _ (w.trans_le le_sup_left), g.map_add, add_div, sup_assoc]

theorem excess_twist (t U W) (w : U ≲ W := by within) : excess g X (twist t U) (twist t W) = excess g X U W := by
  simp only [excess, ← len_twist t U _ (w.trans_le le_sup_left), Hom.map_sup, twist_sub]

variable {X} (x : X.Valid)
include x

theorem excess_mono (i : U ≤ U') (j : W' ≤ W) (w : U' ≲ W' := by within) : excess g X U W ≤ excess g X U' W' :=
  div_le_div_of_nonneg_right (g.lenShare_mono (fun z => sup_le_sup_right j (sub (X.kernel z))) i) x.rank_pos.le

theorem excess_triangle (U V W) (v : U ≲ V := by within) (w : V ≲ W := by within) : excess g X U W ≤ excess g X U V + excess g X V W := by
  linarith [excess_sup g X U V W, excess_mono g x (le_sup_left : U ≤ U ⊔ V) (le_refl W), excess_mono g x (le_refl U) (le_sup_left : V ≤ V ⊔ W)]

theorem excess_sup_le (U V W) (u : U ≲ W := by within) (v : V ≲ W := by within) : excess g X (U ⊔ V) W ≤ excess g X U W + excess g X V W := by
  linarith [excess_sup g X U V W, excess_mono g x (le_refl U) (le_sup_right : W ≤ V ⊔ W)]

variable [g.IsMean]

theorem excess_le_len (U W) (w : U ≲ W := by within) : excess g X U W ≤ len U W / X.rank :=
  div_le_div_of_nonneg_right ((g.lenShare_le_len (fun z => (le_sup_left : W ≤ W ⊔ sub (X.kernel z))) U).trans (by simp)) x.rank_pos.le

theorem excess_self (U) (p : 0 ≤ k) (u : U ≲ X.lat := by within) (v : X.lat ≲ U := by within) : excess g X U (twist k U) = k := by
  have : span U = X.source := by simpa using le_antisymm u.span_le v.span_le
  simp [excess, len_target U _ p, this, x.rank_eq, x.rank_pos.ne']

end Keeps

open Keeps
variable {𝓢 : Surface K P} {X : Frame K P}

namespace Between
variable (h : Between 𝓢 X m b 0 η Y) (x : X.Valid)
include h x

theorem excess_le : excess 𝓢.g X.1 Y (twist b X.lat) ≤ η := (x.gauss_le 𝓢 m b Y h.le.within).trans h.defect

theorem excess_twist_le : excess 𝓢.g X.1 (twist b X.lat) Y ≤ η := (div_le_iff₀ x.rank_pos).2 (by simpa using h.gauss)

theorem deeper (p : 0 ≤ k) (l : η ≤ η') : Between 𝓢 X m b k η' Y := have := h.within
  ⟨h.le, h.within, h.defect.trans l, (div_le_iff₀ x.rank_pos).1 <|
    (excess_mono 𝓢.g x.1 (twist_le_twist (le_add_of_nonneg_right p : b ≤ _) (le_refl X.lat)) (le_refl Y)).trans ((h.excess_twist_le x).trans l)⟩

theorem near (i : M ≤ X.lat) (v : X.lat ≲ M) (p : 0 ≤ k) (l : len M Y + len (twist k Y) M ≤ k * X.rank) : Between 𝓢 X m b 0 (η + 2 * k) M := by
  have := h.le; have := h.within; have r := x.rank_pos
  refine ⟨i, v, ?_, (div_le_iff₀ r).1 ?_⟩
  · have a (w : Weight P) [w.IsMean] (e : P → ℝ) (_ : Bdd e) : X.share w e M ≤ X.share w e Y + k := by
      have := w.lenShare_le_add_len (X.vanish e) M Y
      simp only [x.lenShare_eq, Weight.IsMean.mass_eq] at this
      exact le_of_mul_le_mul_left (by linarith [len_nonneg (twist k Y) M]) r
    have := h.defect
    simp only [Frame.defect] at this ⊢
    linarith [a 𝓢.w (fun z => m (𝓢.plane z)) (by fun_prop), a 𝓢.g (fun _ => b) (by fun_prop)]
  have : len (twist k Y) M / X.rank ≤ k := by rw [div_le_iff₀ r]; linarith [len_nonneg M Y]
  rw [add_zero, ← excess]
  linarith [excess_triangle 𝓢.g x.1 (twist b X.lat) Y M, excess_triangle 𝓢.g x.1 Y (twist k Y) M, excess_self 𝓢.g x.1 Y p, h.excess_twist_le x,
    excess_le_len 𝓢.g x.1 (twist k Y) M]

theorem excess_le_len (l : Λ * (k - η) ≤ X.hull 𝓢 (b + k) Λ Y) (p : 0 ≤ k) (q : 0 ≤ Λ) (i : Y ≤ S) (s : S ≤ X.lat) (z : twist k S ≤ Z) :
    Λ * (excess 𝓢.g X.1 S Z - excess 𝓢.g X.1 S (twist b X.lat) - 2 * η) ≤ X.len Y Z := by
  have := h.within; have : S ≲ Z := ⟨_, z⟩
  replace l := l.trans (x.hull_le 𝓢 (b + k) Λ Y (Z ⊓ Y))
  rw [share_eq, Frame.len, len_inf', ← Frame.len, add_comm b, ← twist_twist] at l
  have a := excess_sup 𝓢.g X.1 S (Z ⊓ Y) (twist k (twist b X.lat))
  rw [sup_of_le_left (inf_le_of_right_le i)] at a
  linear_combination l + Λ * (excess_triangle 𝓢.g x.1 S (Z ⊓ Y ⊔ twist k (twist b X.lat)) Z - a + excess_sup_le 𝓢.g x.1 (Z ⊓ Y) (twist k (twist b X.lat)) Z +
    excess_of_le 𝓢.g X.1 (inf_le_left : Z ⊓ Y ≤ Z) + excess_mono 𝓢.g x.1 (le_refl (twist k (twist b X.lat))) (((twist k).mono i).trans z) +
    excess_twist 𝓢.g X.1 k (twist b X.lat) Y + h.excess_twist_le x + excess_triangle 𝓢.g x.1 S (twist b X.lat) (twist k (twist b X.lat)) +
    excess_self 𝓢.g x.1 (twist b X.lat) p)

end Between

theorem eventually_between [Counted 𝓢] (𝓕 : Frames 𝓢) {τ : Kind} (v : τ.Valid) (pos : 0 < 𝓕.vol τ) (H : ℝ) (e : 0 < η) :
    ∀ᶠ y in 𝓕.complete τ, twist H y.1.lat ≤ y.2 → Between 𝓢 y.1 τ.m τ.k 0 η y.2 := by
  obtain ⟨θ, p, l⟩ : ∃ θ, 0 ≤ θ ∧ H ≤ θ + τ.k := ⟨|H - τ.k|, abs_nonneg _, by grind⟩
  filter_upwards [𝓕.generates v p pos (half_pos e), 𝓕.eventually_holds τ (half_pos e)] with ⟨X, Y⟩ g ⟨x, i, w, d, _⟩ deep
  dsimp only at *
  refine ⟨i, w, by linarith, (div_le_iff₀ x.rank_pos).1 ?_⟩
  have a := excess_sup 𝓢.g X.1 (twist τ.k X.lat) Y (twist θ (twist τ.k X.lat))
  have s := x.gauss_le 𝓢 τ.m τ.k Y
  rw [sup_comm, excess_sup 𝓢.g X.1 Y (twist τ.k X.lat) (twist θ (twist τ.k X.lat)), sup_of_le_left (twist_le _ p), excess_self 𝓢.g x.1 (twist τ.k X.lat) p,
    sup_of_le_left (le_trans (by rw [twist_twist]; exact twist_le_twist l le_rfl) deep)] at a
  rw [share_eq] at s g
  rw [add_comm, ← twist_twist] at g
  rw [add_zero, ← excess]; linarith

end RankTwoForms.Congruence.Fibre
