import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.ImagesCokernels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.AmpleDegree
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.StrongNormOfTests

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Strong
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Filter Topology Finset Transport
open FormsAsCovers.Tests.Mods (row res ext_res)
open FormsAsCovers.Shear (tw twAdd twZero)

variable {G B S : Type} [AddCommGroup G] {f : G → ℝ} {a h k u v : G} {K : ℝ}

variable (f u) in
def IsLinear : Prop := ∀ a (j : ℕ), f (a + j • u) ≤ (j + 1) * (f a + f (a + u))

theorem IsLinear.square (x : IsLinear f u) (y : IsLinear f v) (a) (i j : ℕ) : f (a + i • u + j • v) ≤ (i + 1) * (j + 1) * (f a + f (a + u) + f (a + v) + f (a + u + v)) := by
  grw [y _ j, add_right_comm a _ v, x _ i, x _ i, add_right_comm a v]; linarith

variable [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {μ : 𝔸.Mod R → ℝ}

variable (𝔸) in
def IsPencil (u : G) : Prop := ∃ x y : Axes.Form 𝒜, x.g = u ∧ y.g = u ∧ 𝔸.NoZero {x.x, y.x}

open Fibres FormsAsCovers.Tests in
theorem IsPencil.isLinear (p : IsPencil 𝔸 u) (m : IsSize μ) (E) : IsLinear (fun a => μ ((tw 𝔸 R a).obj E)) u := fun a j => by
  obtain ⟨x, y, rfl, deg, no⟩ := p
  suffices μ (res x ((tw 𝔸 R (a + j • x.g)).obj E)) = μ (res x ((tw 𝔸 R a).obj E)) ∧
      μ ((tw 𝔸 R (a + j • x.g)).obj E) ≤ μ ((tw 𝔸 R a).obj E) + j * μ (res x ((tw 𝔸 R a).obj E)) by
    have e : μ ((Tests.Mods.tw x.g).obj ((tw 𝔸 R a).obj E)) = μ ((tw 𝔸 R (a + x.g)).obj E) := m.iso (twAdd (by abel) E)
    dsimp only
    grw [this.2, m.le₃ (ext_res ..), e]; linarith only [m.nonneg ((tw 𝔸 R (a + x.g)).obj E)]
  induction j with
  | zero => simp
  | succ j ih =>
    have e : (Tests.Mods.tw x.g).obj ((tw 𝔸 R (a + j • x.g)).obj E) ≅ (tw 𝔸 R (a + (j + 1) • x.g)).obj E := twAdd (by rw [succ_nsmul]; abel) E
    generalize (tw 𝔸 R (a + j • x.g)).obj E = F at e ih
    refine ⟨(m.iso (resCongr x e.symm ≪≫ ObjectProperty.isoMk (Y := (Tests.Mods.tw x.g).obj (res x F)) _ (Tests.Mods.coneTwist x x.g F.obj) ≪≫
      (deg ▸ Tests.Mods.Avoids.iso (M := res x F) (Tests.Mods.avoids_cone no F.obj) : _ ≅ (Tests.Mods.tw x.g).obj (res x F)).symm)).trans ih.1, ?_⟩
    grw [← m.iso e, m.le_add (ext_res x F), ih.1, ih.2]; push_cast; linarith only

theorem row_twist (E : 𝔸.Mod R) (g a) : row ((tw 𝔸 R g).obj E) a = row E (a + g) := Tests.Mods.row_tw

theorem size_total (E : 𝔸.Mod R) : size h E = total (row · 0) h E := by simp only [size_eq_sum, total, row_twist, zero_add]

theorem loss_total (g s) (E : 𝔸.Mod R) : loss h g s E = total (lossAt 0 g s) h E := by simp only [loss_eq_sum, total, lossAt_tw, zero_add, add_comm g]

theorem IsPencil.row (p : IsPencil 𝔸 u) (E : 𝔸.Mod R) : IsLinear (row E) u := by simpa only [row_twist, zero_add] using p.isLinear (isSize_row 0) E

theorem eventually_size_le (x : ∀ t : ℕ, IsPencil 𝔸 (t • u)) (y : ∀ t : ℕ, IsPencil 𝔸 (t • v)) {E : 𝔸.Mod R} {s t : ℝ} (lt : s < t)
    (le : ∀ n ≤ r, ∀ᶠ i : ℕ in atTop, row E (a + n • h + 2 ^ i • u + 2 ^ i • v) ≤ s * 4 ^ i) :
    ∀ᶠ i : ℕ in atTop, size (h + 2 ^ i • u + 2 ^ i • v) ((tw 𝔸 R a).obj E) ≤ (r + 1) ^ 3 * (t * 4 ^ i) := by
  have small (c : ℝ) : ∀ᶠ i : ℕ in atTop, (2 ^ i + 1) * c ≤ (t - s) / 3 * 4 ^ i := by
    filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).const_mul_atTop (r := (t - s) / 3) (by linarith)).eventually_ge_atTop (2 * |c|)] with i l
    grw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, ← mul_assoc, ← l]
    nlinarith only [le_abs_self c, abs_nonneg c, one_le_pow₀ (n := i) (one_le_two (α := ℝ))]
  have side {u} (x : IsPencil 𝔸 (1 • u)) (a) : ∀ᶠ i : ℕ in atTop, row E (a + 2 ^ i • u) ≤ (t - s) / 3 * 4 ^ i :=
    (small _).mono fun i => le_trans (mod_cast (one_nsmul u ▸ x).row E a (2 ^ i))
  filter_upwards [(Set.finite_Iic r).eventually_all.2 fun n l => ((le n l).and (small (row E (a + n • h)))).and ((side (x 1) (a + n • h)).and (side (y 1) (a + n • h)))] with i all
  refine (size_eq_sum ..).trans_le ((sum_le_card_nsmul _ _ ((r + 1) * (r + 1) * (t * 4 ^ i)) fun n m => ?_).trans_eq (by simp; ring))
  replace m := mem_range_succ_iff.1 m
  obtain ⟨⟨p, q⟩, b, c⟩ := all n m
  have pos (a) : 0 ≤ row E a := Tests.Mods.row_nonneg
  rw [row_twist, show n • (h + 2 ^ i • u + 2 ^ i • v) + a = a + n • h + n • 2 ^ i • u + n • 2 ^ i • v by simp only [smul_add]; abel]
  exact (((x _).row E).square ((y _).row E) ..).trans (mul_le_mul (by gcongr) (by linarith only [p, q, b, c, mul_nonneg (pow_pos two_pos i).le (pos (a + n • h))])
    (add_nonneg (add_nonneg (add_nonneg (pos _) (pos _)) (pos _)) (pos _)) (by positivity))

variable [Module ℝ G] {A : Rich 𝔸}

variable (r) in
theorem exists_stretch (K : ℝ) : ∃ C > 0, ∀ {B S : Type} [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} {A : Rich 𝔸} {R : Type} [Ring R] [BigLength R]
    {μ : 𝔸.Mod R → ℝ} {a h k u v}, IsSize μ → IsPencil 𝔸 u → IsPencil 𝔸 v → k ∈ A.nef → (∀ g ∈ [a, h, u, v], Dom A (K • k) g) → ∀ E (s t s' t' : NNReal),
      total μ (h + (s : ℝ) • u + (t : ℝ) • v) ((tw 𝔸 R (a + (s' : ℝ) • u + (t' : ℝ) • v)).obj E) ≤ C * ((s + s' + 1) * (t + t' + 1)) * total μ k E := by
  obtain ⟨L, hL⟩ : ∃ L, L = |K| + r * |K| + 4 * |K| := ⟨_, rfl⟩
  have := cost_twist_constant_pos r L
  refine ⟨(r + 1) ^ 3 * (4 * cost r L), by positivity, fun {B S _ _ _ 𝒜 _ 𝔸 A R _ _ μ a h k u v} m x y nef dom E s t s' t' => ?_⟩
  replace dom (g m) := (dom g m).of_le nef (le_abs_self K)
  simp only [List.forall_mem_cons] at dom
  obtain ⟨da, dh, du, dv, -⟩ := dom
  have := (m.total k).nonneg E
  refine (sum_le_card_nsmul _ _ ((r + 1) * (s + s' + 1) * ((r + 1) * (t + t' + 1)) * (4 * (cost r L * total μ k E))) fun n l => ?_).trans_eq (by simp; ring)
  replace l : (n : ℝ) ≤ r := mod_cast mem_range_succ_iff.1 l
  have part {u} (d : Dom A (|K| • k) u) (s s' : NNReal) : ∃ (i : ℕ) (e : G), Dom A (|K| • k) e ∧ e = (n * s + s' - i : ℝ) • u ∧ (i + 1 : ℝ) ≤ (r + 1) * (s + s' + 1) := by
    have le := Nat.floor_le (a := (n * s + s' : ℝ)) (by positivity)
    refine ⟨_, _, one_smul ℝ (|K| • k) ▸ (d.smul (sub_nonneg.2 le)).of_le d.nef (by linarith only [Nat.lt_floor_add_one (n * s + s' : ℝ)]), rfl, ?_⟩
    grw [le, l, ← sub_nonneg]; ring_nf; positivity
  obtain ⟨⟨i, e, de, ee, li⟩, j, f, df, ef, lj⟩ := And.intro (part du s s') (part dv t t')
  have near {u v} (du : Dom A (|K| • k) u) (dv : Dom A (|K| • k) v) : μ ((tw 𝔸 R (a + n • h + e + f + u + v)).obj E) ≤ cost r L * total μ k E :=
    le_trans ((m.iso (twZero (zero_nsmul k) _)).ge.trans (single_le_sum (f := fun j : ℕ => μ ((tw 𝔸 R (j • k)).obj _)) (fun _ _ => m.nonneg _) (mem_range.2 r.succ_pos)))
      (m.total_tw nef (.of_le (x := |K| + n * |K| + 4 * |K|) nef (((((da.add (dh.smul n.cast_nonneg)).add de).add df).add du).add dv).congr (by grw [hL, l])) E)
  have o := Dom.zero du.nef
  refine (m.iso (twAdd (by rw [ee, ef]; module) E)).trans_le (((x.isLinear m E).square (y.isLinear m E) (a + n • h + e + f) i j).trans ?_)
  have k := And.intro (And.intro (near o o) (near du o)) (And.intro (near o dv) (near du dv))
  simp only [add_zero] at k
  grw [k.1.1, k.1.2, k.2.1, k.2.2, li, lj]; linarith only

variable (r) in
theorem exists_doubles (K : ℝ) : ∃ C > 0, ∀ {B S : Type} [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {𝔸 : Axes 𝒜 r} {A : Rich 𝔸} {R : Type} [Ring R] [BigLength R]
    {μ : 𝔸.Mod R → ℝ} {a h k u v}, IsSize μ → IsPencil 𝔸 u → IsPencil 𝔸 v → k ∈ A.nef → (∀ g ∈ [a, h, u, v], Dom A (K • k) g) →
    ∀ E (i : ℕ), total μ (h + 2 ^ i • u + 2 ^ i • v) ((tw 𝔸 R a).obj E) ≤ C * 4 ^ i * total μ k E := by
  obtain ⟨C, C0, le⟩ := exists_stretch (G := G) r K
  refine ⟨C * 4, by positivity, fun m x y nef dom E i => le_trans (le_of_eq (by simp [← Nat.cast_smul_eq_nsmul ℝ])) ((le m x y nef dom E (2 ^ i) (2 ^ i) 0 0).trans ?_)⟩
  rw [mul_assoc C 4, show (4 : ℝ) ^ i = 2 ^ i * 2 ^ i by rw [← mul_pow]; norm_num]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by push_cast; nlinarith only [one_le_pow₀ (n := i) (one_le_two (α := ℝ))]) C0.le) ((m.total _).nonneg E)

theorem loss_pencil {x y : Axes.Form 𝒜} (no : 𝔸.NoZero {x.x, y.x}) (deg : y.g = x.g) (E : 𝔸.Mod R) (h) (m : ℕ) :
    loss (h + m • x.g) x.g x.x E ≤ size h E + size h ((tw 𝔸 R x.g).obj E) := by
  have same : Function.Periodic (row (res x E)) x.g := fun c =>
    (((isSize_row c).iso (deg ▸ Tests.Mods.Avoids.iso (M := res x E) (Tests.Mods.avoids_cone no E.obj) : _ ≅ (Tests.Mods.tw x.g).obj (res x E))).trans Tests.Mods.row_tw).symm
  refine le_of_eq_of_le ?_ ((isSize_size h).le₃ (ext_res x E))
  simp only [← size_res, size_eq_sum, smul_add, smul_smul, same.nsmul _ _]

end FormsAsCovers.Summit.Strong
