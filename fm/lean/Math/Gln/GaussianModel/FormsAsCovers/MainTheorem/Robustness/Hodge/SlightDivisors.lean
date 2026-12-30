import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Descent.FixedFibre
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.IsomorphismClasses

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Hodge
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Grand.GradedComplexes Finset FormsAsCovers.Language Transport
open FormsAsCovers.Tests.Mods (res ext_res ext_res_mul Covers row)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Module ℝ G] {A : Rich 𝔸} {h g q : G} {E : 𝔸.Mod R} {e y : Form 𝒜} {s : B}

theorem size_res (h : G) (y : Form 𝒜) (E : 𝔸.Mod R) : size h (res y E) = loss h y.g y.x E :=
  ((isSize_size h).iso (IsTri.coneIso (f := Shear.sec y.cen y.g E) (g := ObjectProperty.homMk (Y := res y E) (Descent.toCone _))
    (FinPart.isTri_iff.2 (Descent.tri_cone _)))).symm.trans (size_cone_sec h y.g y.cen E)

theorem size_res_pow (d : Dom A h e.g) (m : ℕ) (E : 𝔸.Mod R) : size h (res (e ^ m) E) ≤ (1 + cost r 1) ^ m * loss h e.g e.x E := by
  have := cost_twist_constant_pos r 1; have p := loss_nonneg h e.g e.x E
  induction m with
  | zero =>
    have z : IsZero (res 1 E) := IsZero.of_full_of_faithful_of_isZero (isFin _).ι _ (Tests.Mods.avoids_iff.1 (Tests.Mods.avoids_one _))
    rwa [pow_zero, (isSize_size h).iso z.isoZero, (isSize_size h).zero, pow_zero, one_mul]
  | succ m ih =>
    rw [pow_succ' e]
    grw [(isSize_size h).le_add (ext_res_mul ..), size_tw d.nef (K := 1) d.congr, ih, size_res, pow_succ]
    linarith [le_mul_of_one_le_left p (one_le_pow₀ (n := m) (a := 1 + cost r 1) (by linarith))]

theorem size_le_res (k : Kills y (𝟙 E.obj)) (h : G) : size h E ≤ size h (res y E) := by
  obtain ⟨u, v, e⟩ := Tests.Mods.exists_factor k
  let i := FinPart.shiftIso (res y E) (-1)
  exact ((isSize_size h).retract (Y := (res y E)⟦(-1 : ℤ)⟧) ⟨ObjectProperty.homMk (u ≫ i.inv), ObjectProperty.homMk (i.hom ≫ v),
    ObjectProperty.hom_ext _ (by simpa using e)⟩).trans_eq ((isSize_size h).shift ..)

def Divides (e y : Form 𝒜) (g : G) (s : B) : Prop := ∃ b ∈ 𝒜 (g + y.g - e.g), b * e.x = y.x * s

theorem Divides.loss_le (k : Divides e y g s) (m : s ∈ 𝒜 g) (de : Dom A h e.g) (dy : Dom A h y.g) (dg : Dom A h g) (E : 𝔸.Mod R) :
    loss h e.g e.x E ≤ (r + 1) * (2 * cost r (r + 4)) * (loss h g s E + loss h y.g y.x E) := by
  have n := de.nef
  have one {a b} (d : Dom A ((r + 3 : ℝ) • h) a) (e : a + g + y.g = b) : lossAt a b (y.x * s) E ≤ cost r (r + 4) * (loss h g s E + loss h y.g y.x E) := by
    grw [← e, lossAt_mul (b := a + g) (by simpa), cost_lossAt_le_const_mul_loss n (d.of_le (y := r + 4) n (by linarith)), cost_lossAt_le_const_mul_loss n (K := r + 4) (d.add dg).congr, mul_add]
  obtain ⟨b, mem, k⟩ := k
  rw [loss_eq_sum]
  refine (sum_le_card_nsmul _ _ (2 * (cost r (r + 4) * (loss h g s E + loss h y.g y.x E))) fun j l => ?_).trans_eq (by simp [mul_assoc])
  have d : Dom A ((r : ℝ) • h) (j • h) := (Dom.of_abs (x := j) (y := r) n (by simpa using mem_range_succ_iff.1 l)).congr rfl
  grw [lossAt_factor (t := b) (a' := j • h - (g + y.g - e.g)) (b' := j • h + g + y.g) (by simpa using e.mem) (by simpa), (e.central b).eq, k,
    one (d.of_le n (by linarith)) rfl, one (d.sub ((dg.add dy).sub de)).congr (by abel), two_mul]

variable (r) in
def chartCostConstant : ℕ → ℕ → NNReal
  | 0, _ => 0
  | n + 1, m => (1 + (cost r 1).toNNReal) ^ m * ((r + 1) * (2 * (cost r (r + 4)).toNNReal)) * (1 + chartCostConstant n (m + m) * (1 + (cost r 1).toNNReal))

theorem loss_res (d : Dom A h y.g) (g s) (E : 𝔸.Mod R) : loss h g s (res y E) ≤ (1 + cost r 1) * loss h g s E := by
  grw [(isSize_loss h g s).le₃ (ext_res y E), loss_tw d.nef (K := 1) d.congr, one_add_mul]

theorem size_le_loss {l : List (Form 𝒜)} {m : ℕ} (c : Covers l E.obj) (k : Kills (e ^ m) (𝟙 E.obj)) (mem : s ∈ 𝒜 g) (de : Dom A h e.g) (dg : Dom A h g)
    (div : ∀ y ∈ l, Dom A h y.g ∧ Divides e y g s) : size h E ≤ chartCostConstant r l.length m * loss h g s E := by
  have a := cost_twist_constant_pos r 1; have b := cost_twist_constant_pos r (r + 4)
  induction l generalizing m E with
  | nil => simp [chartCostConstant, (isSize_size h).iso (IsZero.of_full_of_faithful_of_isZero (isFin _).ι E c.isZero).isoZero, (isSize_size h).zero]
  | cons y l ih =>
    obtain ⟨⟨dy, w⟩, div⟩ := List.forall_mem_cons.1 div
    have next : Kills (e ^ (m + m)) (𝟙 (res y E).obj) := pow_add e m m ▸
      Tests.Mods.kills_ext (Descent.ext_cone _).rot (Tests.Mods.kills_twist_obj.2 k) ((Tests.Mods.kills_shift 1).2 k)
    grw [size_le_res k, size_res_pow de, w.loss_le mem de dy dg, ← size_res h y,
      ih (c.tail (fun _ n => nil_cone' n _) (Tests.Mods.nil_of_pow (n := 2) (Tests.Mods.nil_of_kills (sq y ▸ Tests.Mods.kills_cone ..)))) next div, loss_res dy]
    simp [chartCostConstant, a.le, b.le]; linarith

variable (r) in
irreducible_def fractionCostConstant : ℝ := chartCostConstant r (r + 1) 2 * (1 + cost r 1)

theorem fractionCostConstant_nonneg : 0 ≤ fractionCostConstant r := by have := cost_twist_constant_pos r 1; rw [fractionCostConstant_def]; positivity

theorem loss_le_of_divides {x : Fin (r + 1) → Form 𝒜} (no : 𝔸.NoZero (.range fun i => (x i).x)) (mem : s ∈ 𝒜 g) (de : Dom A h e.g) (dg : Dom A h g)
    (div : ∀ i, Dom A h (x i).g ∧ Divides e (x i) g s) (E : 𝔸.Mod R) : loss h e.g e.x E ≤ fractionCostConstant r * loss h g s E := by
  grw [← size_res, size_le_loss (m := 2) (Tests.Mods.covers_ofFn no _) (sq e ▸ Tests.Mods.kills_cone ..) mem de dg (List.forall_mem_ofFn_iff.2 div), loss_res de,
    List.length_ofFn, fractionCostConstant_def, mul_assoc]

variable (r) in
irreducible_def hypersurfaceConstantCost : ℝ := (r + 1) * (cost r r * (1 + cost r 1) ^ r)

theorem hypersurfaceConstantCost_pos : 0 < hypersurfaceConstantCost r := by have := cost_twist_constant_pos r 1; have := cost_twist_constant_pos r r; rw [hypersurfaceConstantCost_def]; positivity

theorem abs_size_sub_le (de : Dom A h e.g) (dq : Dom A h q) (E : 𝔸.Mod R) : |size (q + e.g) E - size q E| ≤ hypersurfaceConstantCost r * loss h e.g e.x E := by
  have := cost_twist_constant_pos r 1; have := cost_twist_constant_pos r r; have := loss_nonneg h e.g e.x E
  rw [size_eq_sum, size_eq_sum, ← sum_sub_distrib, hypersurfaceConstantCost_def]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (cost r r * ((1 + cost r 1) ^ r * loss h e.g e.x E)) fun n m => ?_).trans_eq (by simp [mul_assoc]))
  rw [mem_range_succ_iff] at m
  have l : row (res (e ^ n) E) (n • q) ≤ cost r r * ((1 + cost r 1) ^ r * loss h e.g e.x E) := by
    grw [row_le de.nef (K := r) ((dq.smul n.cast_nonneg).of_le (y := r) de.nef (mod_cast m)).congr, size_res_pow de, m]; linarith
  have a := (isSize_row (n • q)).le_add (ext_res (e ^ n) E)
  have b := (isSize_row (n • q)).le₁ (ext_res (e ^ n) E)
  rw [Tests.Mods.row_tw, pow_g, ← smul_add] at a b
  exact abs_le.2 ⟨by linarith, by linarith⟩

end FormsAsCovers.Summit.Robustness.Hodge
