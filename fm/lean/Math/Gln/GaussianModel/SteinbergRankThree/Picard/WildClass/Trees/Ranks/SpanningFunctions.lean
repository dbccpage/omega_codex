import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Ranks.TaylorExpansion
import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.Ranks.TreeOrderMeasure

noncomputable section

namespace SteinbergRankThree.Lam.Rooted

open Half Function Finset Filter Shear
open Upper (pull fac wt isFn_pull isFn_fac pull_sub pull_pull pull_one nnnorm_fac wt_eq_one mem_of_spread canon_eq_one)
open scoped NNReal

variable [Datum] {ι : Type} (F : Rooted ι) {𝕜 : Coef} {f g : (ι → Hs) → Cl} {a a' n : ι → ℕ} {R : ℕ} {B : ℝ≥0} {z : ι → Hs} {b : ι}
  {m k : ι → GL (Fin 3) ℚ_[ℓ]}

def base (m : ι → GL (Fin 3) ℚ_[ℓ]) (b : ι) (z : ι → Hs) : Hs := (m b * (m (F.up b))⁻¹) • z (F.up b)

@[simp] theorem base_one : F.base 1 b z = z (F.up b) := by simp [base]

theorem free_base [DecidableEq ι] (n : b ≠ F.root) : Free b (F.base m b) := fun _ _ => by simp [base, F.up_ne n]

variable [Fintype ι]

theorem isFn_base (m b) : IsFn 𝕜 (F.base m b) := by unfold base; is_fn

variable [DecidableEq ι]

theorem sorted (m) : Sorted (F.base m) F.order := by
  have r (b) := (F.mem_order (b := b)).1
  have s := F.pairwise_order
  generalize F.order = l at *
  induction s with
  | nil => exact .nil
  | cons k _ i => exact .cons (F.free_base (r _ (.head _))) (fun c m => by simp [Free, base, k c m]) (i (by grind))

def poly (a : ι → ℕ) : ((ι → Hs) → Cl) → (ι → Hs) → Cl := expand (F.base 1) a F.order

theorem isFn_poly (h : IsFn 𝕜 f) (a) : IsFn 𝕜 (F.poly a f) := (isLinear_expand (F.isFn_base 1) ..).isFn h

variable (𝕜) in
def Flat (a : ι → ℕ) (m : ι → GL (Fin 3) ℚ_[ℓ]) (f : (ι → Hs) → Cl) : Prop := Shear.Flat 𝕜 (F.base m) a F.order f

variable {F} in
theorem Flat.subst (e : F.Flat 𝕜 a (k * m) f) (i : IsFn 𝕜 g) : F.Flat 𝕜 a m fun z => g z * f (k • z) :=
  Shear.Flat.subst e i k (by simp [base, mul_smul])

variable {F} in
theorem Flat.mono (e : F.Flat 𝕜 a m f) (l : a' ≤ a) (k : GL (Fin 3) ℚ_[ℓ]) : F.Flat 𝕜 a' (m * fun _ => k) f := by
  rw [Flat, show F.base (m * fun _ => k) = F.base m by unfold base; simp [mul_smul]]; exact Shear.Flat.mono e l (.refl _)

variable {F} in
theorem Flat.expand (e : F.Flat 𝕜 a m f) : expand (F.base m) a F.order f = 0 := (F.sorted m).expand_eq_zero (F.isFn_base m) e

theorem flat_sub (h : IsFn 𝕜 f) (a n m) : F.Flat 𝕜 a m (f - pull n m⁻¹ (F.poly a (pull n m f))) := by
  have : F.Flat 𝕜 a m (pull n m⁻¹ _) := Flat.subst (f := pull n m f - F.poly a (pull n m f))
    (by rw [inv_mul_cancel]; exact Shear.flat_sub (F.isFn_base 1) (fun _ => (F.sorted 1).free) (isFn_pull h n m)) (isFn_fac _ _)
  rwa [pull_sub, pull_pull, mul_inv_cancel, pull_one] at this

theorem term_le (m : z ∈ region _ 0) (d : Idx a F.order) : ‖term (F.base 1) d z‖₊ ≤ 1 := by
  simpa using Shear.term_le (φ := F.base 1) m (by simp [mem_region_pi.1 m _]) d

theorem coef_le (h : IsFn 𝕜 f) {x : Hs} (m : x ∈ region Hs R) (l : ∀ z : ι → Hs, (∀ b, spread x (z b) = 1) → ‖f z‖₊ ≤ B) (d : Idx a F.order) :
    ‖coef (F.base 1) d f fun _ => x‖₊ ≤ ℓ ^ (R * ∑ b ∈ F.edges, a b) * B :=
  F.sum_order a ▸ Shear.coef_le (F.isFn_base 1) (Y := {y | spread x y = 1})
    (fun _ e => mem_region_iff_height.2 (height_congr e ▸ mem_region_iff_height.1 m))
    (fun _ a _ b => spread_eq_one.2 fun v => (spread_eq_one.1 a v).trans (spread_eq_one.1 b v)) (by simp +contextual) h l d (by simp)

theorem poly_apply (z) : F.poly a f z = ∑ d : Idx a F.order, coef (F.base 1) d f (fun _ => z F.root) * term (F.base 1) d z :=
  (Finset.sum_apply ..).trans (sum_congr rfl fun d _ => congrArg (· * _) ((F.sorted 1).coef_congr d f (by simp)))

theorem poly_le (h : IsFn 𝕜 f) (l : ∀ z ∈ region _ 0, ‖f z‖₊ ≤ B) (m : z ∈ region _ 0) (a) : ‖F.poly a f z‖₊ ≤ B := by
  have k := mem_region_pi.1 m F.root
  refine F.poly_apply z ▸ IsUltrametricDist.nnnorm_sum_le_of_forall_le fun d _ => ?_
  simpa using mul_le_mul' (F.coef_le h k (fun y e => l y (mem_of_spread (mem_region_pi.2 fun _ => k) e)) d) (F.term_le m d)

theorem coef_le_of_pull (h : IsFn 𝕜 f) {x : Hs} {k : GL (Fin 3) ℚ_[ℓ]} (m : x ∈ region Hs R) (v : k • x ∈ region Hs 0)
    (l : ∀ z ∈ region _ 0, ‖F.poly a (pull n (fun _ => k⁻¹) f) z‖₊ ≤ 1) (d : Idx a F.order) :
    ‖coef (F.base 1) d f fun _ => x‖₊ ≤ ℓ ^ (R * ∑ b ∈ F.edges, a b) * canon x ^ ∑ b, n b := by
  have q := isFn_pull (F.isFn_poly (isFn_pull h n fun _ => k⁻¹) a) n fun _ => k
  have := (F.sorted 1).coef_eq_zero (F.isFn_base 1) (f := f - pull n (fun _ => k) (F.poly a (pull n (fun _ => k⁻¹) f)))
    (by simpa [Flat, Pi.mul_def, Pi.inv_def, Pi.one_def] using (F.flat_sub h a n fun _ => k⁻¹).mono le_rfl k) d
  rw [(isLinear_coef (F.isFn_base 1) d).sub h q, sub_eq_zero] at this
  refine this ▸ F.coef_le q m (fun z s => ?_) d
  have r : (fun _ : ι => k) • z ∈ region _ 0 := mem_of_spread (mem_region_pi.2 fun _ => v) (by simpa using s)
  have := nnnorm_fac n (fun _ => k) z
  rw [wt_eq_one r, mul_one] at this
  rw [pull, nnnorm_mul, this]
  exact (mul_le_of_le_one_right' (l _ r)).trans (by simp [wt, ← canon_congr (s _), prod_pow_eq_pow_sum])

theorem exists_span : ∃ (C : ℕ) (Δ : Finset Dˣ), ∀ ε > 0, ∀ 𝕜 : Coef, ∀ᶠ N : ℕ in atTop,
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (F : Rooted ι) (n a : ι → ℕ) (m : ℕ), ∑ b, n b = N → ∑ b ∈ F.edges, a b ≤ m → ∃ t : Finset ((ι → Hs) → Cl),
      (∀ f ∈ t, IsFn 𝕜 f) ∧ #t ≤ (chi + ε) * (N + C * m) ^ 2 * ∏ b ∈ F.edges, (Fintype.card (Jet Hs (a b)) : ℝ) ∧ ∀ f, IsFn 𝕜 f →
        (∀ δ ∈ Δ, ∀ z ∈ region _ 0, ‖F.poly a (pull n (fun _ => unitMat δ) f) z‖₊ ≤ 1) →
          F.poly a f ∈ Submodule.span 𝕜.int t ⊔ Sec 𝕜 (region _ 0) fun _ => (ℓ : ℝ≥0)⁻¹ ^ m := by
  classical
  obtain ⟨R, C, s⟩ := spans_chi
  obtain ⟨Δ, v⟩ := exists_finset_vertices (R + 1)
  refine ⟨C * (R + 1), insert 1 (Δ.image (·⁻¹)), fun ε p 𝕜 => (s ε p 𝕜).mono ?_⟩
  rintro _ s ι _ _ F n a m rfl l
  obtain ⟨t, i, c, s⟩ := s ((R + 1) * m)
  let φ (d : Idx a F.order) : (Hs → Cl) →ₗ[𝕜.int] (ι → Hs) → Cl :=
    ⟨⟨fun g z => g (z F.root) * term (F.base 1) d z, fun _ _ => funext fun _ => add_mul ..⟩, fun c g => funext fun z => mul_assoc c.1 (g _) _⟩
  have u (d) {g} (h : IsFn 𝕜 g) : IsFn 𝕜 (φ d g) := (h.comp (isFn_apply F.root)).mul (isFn_term (F.isFn_base 1) d)
  refine ⟨image₂ (fun g d => φ d g) t univ, forall_mem_image₂.2 fun g h d _ => u d (i g h).1.1, ?_, fun f h b => ?_⟩
  · refine (Nat.cast_le.2 (card_image₂_le ..)).trans ?_
    rw [card_univ, card_idx, prod_order, Nat.cast_mul, Nat.cast_prod]
    gcongr ?_ * _; exact c.trans_eq (by push_cast; ring)
  rw [show F.poly a f = ∑ d, φ d fun x => coef (F.base 1) d f fun _ => x by ext; simp [poly_apply, φ]]
  refine sum_mem fun d _ => ?_
  have k : IsFn 𝕜 fun x : Hs => coef (F.base 1) d f fun _ => x := ((isLinear_coef (F.isFn_base 1) d).isFn h).comp (by is_fn)
  refine Submodule.mem_comap.1 <| (s.trans (sup_le (c := .comap (φ d) _) (Submodule.span_le.2 fun g m => Submodule.mem_sup_left (Submodule.subset_span
    (mem_image₂_of_mem m (mem_univ d)))) fun g m => Submodule.mem_sup_right (mem_Sec.2 ⟨u d m.1, fun z r => ?_⟩))) ⟨⟨k, fun x r => ?_⟩, k, fun x r => ?_⟩
  · exact (nnnorm_mul ..).trans_le ((mul_le_of_le_of_le_one (m.2 _ (mem_region_pi.1 r _)) (F.term_le r d)).trans
      (pow_le_pow_right_of_le_one' (inv_le_one_of_one_le₀ one_lt_ell.le) (Nat.le_mul_of_pos_left _ R.succ_pos)))
  · obtain ⟨y, w, q, z⟩ := k.exists_isVertex (∑ b, n b : ℕ) x
    have r : y ∈ region Hs (R + 1) := mem_region_iff_height.2 ((height_le_spread x y).trans
      ((mul_le_mul' q (mem_region_iff_height.1 r)).trans (pow_succ' ..).ge))
    obtain ⟨δ, j, w⟩ := v y r w
    have := F.coef_le_of_pull (k := unitMat δ) h r w (by simpa only [map_inv] using b δ⁻¹ (by simp [j])) d
    simp only [NNReal.rpow_natCast] at z
    rw [← div_le_iff₀ (by simp)] at this
    exact (div_le_iff₀ (by simp)).1 (z.trans (this.trans (pow_le_pow_right₀ one_lt_ell.le (Nat.mul_le_mul_left _ l))))
  · simpa [canon_eq_one r] using F.coef_le_of_pull (n := n) (k := 1) h r (by simpa) (by simpa only [map_one, inv_one] using b 1 (by simp)) d

end SteinbergRankThree.Lam.Rooted
