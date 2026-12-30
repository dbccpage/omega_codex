import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.CutErrorBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.SubquotientDefect

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Transport.Frame
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing FormsAsCovers.Language Real Finset Filter Topology GenericFibreTheory.Rational ZeroObject
open FormsAsCovers.Shear (tw twAdd twZero)
open FormsAsCovers.Language.Thick (coh len_coh)
open FormsAsCovers.Tests.Mods (row)
open scoped ENNReal NNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {a g h k : G} {θ ε ξ κ x c C K : ℝ} {X Y Z E N : 𝔸.Mod R}
  {𝒟 : Set (GrMod 𝒜 (ModuleCat.{0} R) → G → ℝ≥0∞)}

theorem coh_apply (V : Ordinary 𝒜) (j) (X : 𝔸.Mod R) : Nonempty (coh j (V.apply X) ≅ (V.spaces 𝔸 R j).obj X) := by
  have f (T : Operation 𝔸 R) := Localization.fac (W := GenericFibreTheory.Rational.weak 𝔸 R) (T.F ⋙ sections 𝔸 R j) (fun _ _ f h => isIso_sections j _ (T.weak f h)) (𝔸.Q R)
  have e : ((Ordinary.operation 𝔸 R []).rows j).obj (V.apply X).obj ≅ ((V.operation 𝔸 R).rows j).obj X.obj :=
    Functor.mapIso _ (Rate.Fast.apply_model V X.obj.complexIso).some ≪≫ (f _).app _ ≪≫ ((f (V.operation 𝔸 R)).app _).symm ≪≫ ((V.operation 𝔸 R).rows j).mapIso X.obj.complexIso.symm
  exact ⟨⟨fun a => ⟨e.hom.app a⟩, fun _ _ _ => ObjectProperty.hom_ext _ (e.hom.comm ..)⟩, ⟨fun a => ⟨e.inv.app a⟩, fun _ _ _ => ObjectProperty.hom_ext _ (e.inv.comm ..)⟩,
    GrMod.hom_ext fun a => ObjectProperty.hom_ext _ (GrMod.congr_app e.hom_inv_id a), GrMod.hom_ext fun a => ObjectProperty.hom_ext _ (GrMod.congr_app e.inv_hom_id a)⟩

theorem stray_nonneg (δ) (N : GrMod 𝒜 (Spaces R)) (a) : 0 ≤ stray δ N a := ENNReal.toReal_nonneg

theorem len_zero (j a) : len ((coh j (0 : 𝔸.Mod R)).obj a) = 0 := ((len_le_row ..).trans (Tests.Mods.row_zero (isZero_zero _)).le).antisymm (len_nonneg _)

variable [Module ℝ G] {A : Rich 𝔸} {z : Fin (r + 1) → ℂ}

theorem _root_.FormsAsCovers.Summit.Transport.Regular.irreg (n : Regular A h X) (d : Dom A h a) : irreg X a = 0 :=
  (tail_iff.1 fun _ l => (sum_eq_zero fun j m => by rw [len_coh, n d j (by simpa using l j m)]; rfl).le).antisymm (irreg_nonneg ..)

theorem IsSharp.mass_tw (f : IsSharp A h C z σ) (d : Dom A (K • h) g) (X) : σ.mass ((tw 𝔸 R g).obj X) ≤ C * cost r K * size h X := by
  have := f.one_le; grw [f.mass_le, size_tw f.ample.nef d, mul_assoc]

variable (A) in
def IsNearlyRegularComplex (𝒟 : Set (GrMod 𝒜 (ModuleCat.{0} R) → G → ℝ≥0∞)) (k : G) (x : ℝ) (X : 𝔸.Mod R) : Prop :=
  ∀ ⦃a⦄, Dom A k a → irreg X a ≤ x ∧ ∀ δ ∈ 𝒟, stray δ (coh 0 X) a ≤ x

theorem IsNearlyRegularComplex.zero {T} (d : ∀ δ ∈ 𝒟, IsDefect T δ) : IsNearlyRegularComplex A 𝒟 k 0 (0 : 𝔸.Mod R) := fun a _ =>
  ⟨tail_iff.1 fun _ _ => by simp [len_zero], fun δ m => ((d δ m).stray_le ..).trans (len_zero ..).le⟩

namespace Lens
variable (L : Lens A σ θ ε k)

abbrev rows := L.V.spaces 𝔸 R L.j

def iso (X) : coh 0 (L.on X) ≅ L.rows.obj X := (Rate.Fast.rows_shift L.j _).some ≪≫ (coh_apply ..).some

theorem len_le (e : σ.rk θ ((tw 𝔸 R g).obj X) = 0) : L.w * len ((L.rows.obj X).obj g) ≤ ε * σ.mass ((tw 𝔸 R g).obj X) := by
  rw [← show len ((coh 0 (L.on X)).obj g) = len ((L.rows.obj X).obj g) from len_congr ((GrMod.eval 𝒜 _ g).mapIso (L.iso X))]
  simpa [e] using le_of_abs_le (L.abs_le X g 0)

theorem irreg_le (b : σ.Between (θ - π / 2) (θ + π / 2) ((tw 𝔸 R g).obj X)) : L.w * irreg (L.on X) g ≤ ε * σ.mass ((tw 𝔸 R g).obj X) := by
  refine (le_div_iff₀' L.pos).1 (tail_iff.1 fun J l => (le_div_iff₀' L.pos).2 ((mul_sum ..).trans_le ((sum_le_sum fun j m => ?_).trans (L.ranks X g J))))
  suffices σ.rk (θ + j * π) ((tw 𝔸 R g).obj X) = 0 by rw [this, sub_zero]; exact le_abs_self _
  obtain n | n : (j : ℝ) ≤ -1 ∨ (1 : ℝ) ≤ j := by have := l j m; norm_cast; grind
  exacts [σ.rk_of_above b.1 (by nlinarith [pi_pos]), σ.rk_of_below b.2 (by nlinarith [pi_pos])]

theorem exists_spread (nef : k ∈ A.nef) : ∃ c : ℝ≥0, ∀ (φ : G → ℝ≥0) a x, (∀ g, Dom A ((4 * (r + 1) : ℝ) • k) g → φ (a + g) ≤ x) → Rate.Fast.spread L.V φ a ≤ c * x :=
  (Frame.exists_spread L.short).imp fun _ h φ a x l => h φ a x fun g d => l g (.of_le (x := L.V.length) nef d.congr (mod_cast L.length))

theorem exists_cone {u : G} (d : ∀ δ ∈ 𝒟, IsDefect {g | Dom A u g} δ) (nef : k ∈ A.nef) (pos : u ∈ A.nef) : ∃ c ≥ 0, ∀ {X Y Z x v a}, 0 ≤ x → IsExt X Y Z →
    IsNearlyRegularComplex A 𝒟 v x X → IsNearlyRegularComplex A 𝒟 v x Y → Dom A (v - u - (4 * (r + 1) : ℝ) • k) a → ∀ δ ∈ 𝒟, stray δ (L.rows.obj Z) a ≤ c * x := by
  classical
  obtain ⟨c, h⟩ := L.exists_spread nef
  refine ⟨12 * c, by positivity, fun {X Y Z x v a} x0 t p q l δ m => ?_⟩
  lift x to ℝ≥0 using x0
  rw [← (d δ m).stray_iso (coh_apply ..).some]
  refine ((d δ m).cone (φ := fun b => if Dom A v b then x else (max (row X b) (row Y b)).toNNReal) (x := c * (x + x + (x + x))) (fun W w b => ?_) t L.V
    (fun g e => h _ _ _ fun g' e' => ?_) L.j).trans_eq (by push_cast; ring)
  · obtain ⟨n, le⟩ : IsNearlyRegularComplex A 𝒟 v x W ∧ row W b ≤ max (row X b) (row Y b) := by simp at w; obtain rfl | rfl := w <;> simpa
    replace le := le.trans (le_coe_toNNReal _)
    split_ifs with i
    exacts [⟨fun _ e => (len_le_irreg e).trans (n i).1, (n i).2 δ m⟩, ⟨fun _ _ => (len_le_row ..).trans le, (((d δ m).stray_le ..).trans (len_le_row ..)).trans le⟩]
  · have : Dom A v (a + g + g') := ((l.add (e.elim (fun e => e ▸ Dom.zero pos) id)).add e').congr
    simp [this]

end Lens

theorem IsSharp.exists_far (f : IsSharp A h C z σ) (n : cos θ ≠ 0) (l : |θ| ≤ π) (p : 0 < ε) (q : 0 < κ) : ∃ c ≥ 0, ∀ {X Y Z x}, 0 ≤ x → IsExt X Y Z →
    IsNearlyRegularComplex A 𝒟 (κ • h) x X → IsNearlyRegularComplex A 𝒟 (κ • h) x Y → ∀ J : Finset ℤ, (∀ m ∈ J, 6 * r + 9 < |m|) → ∑ m ∈ J, σ.rk (θ + m * π) Z ≤ ε * σ.mass Z + c * x := by
  obtain ⟨L⟩ := f.lens n p (δ := (4 * (r + 1) : ℝ)⁻¹ * κ) (by positivity)
  obtain ⟨c, h⟩ := L.exists_spread (A.nef.smul_mem (by positivity) f.ample.nef)
  have := L.pos
  refine ⟨L.w * c * 2, by positivity, fun {X Y Z x} x0 ⟨u, _, t⟩ p q J far => ?_⟩
  have small : |L.j| ≤ 2 * r + 4 := by
    rify; refine le_of_mul_le_mul_right ?_ pi_pos
    have := abs_sub_abs_le_abs_sub (L.j * π) θ
    rw [abs_mul, abs_of_pos pi_pos] at this; linarith [L.shift]
  have tail := Tail.apply (b := 1) (X := Z) (φ := fun a => (irreg Y a + irreg X a).toNNReal) (fun a J l => by
    grw [← le_coe_toNNReal, ← tail_iff.2 le_rfl J fun j m => by grind,
      ← tail_iff.2 le_rfl (J.map (addRightEmbedding 1)) (forall_mem_map.2 fun j m => by have := l j m; simp; grind), sum_map, ← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    simp only [len_coh, ← show (Descent.cone u).obj.hl a j = Z.obj.hl a j from Large.cohomologyLength_congr₂ ((isFin _).ι.mapIso t.coneIso) a j, Thick.homologyLength_cone_eq_sub_hrank]
    exact add_le_add (sub_le_self _ ENNReal.toReal_nonneg) (sub_le_self _ ENNReal.toReal_nonneg)) L.V 0 (J.map (addRightEmbedding L.j))
    (forall_mem_map.2 fun j m => by have := far j m; have := L.length; simp; grind)
  grw [h _ 0 (x + x).toNNReal fun g d => Real.toNNReal_mono (by
    rw [smul_smul, mul_inv_cancel_left₀ (by positivity)] at d; simpa using add_le_add (q d).1 (p d).1), sum_map, NNReal.coe_mul, coe_toNNReal _ (by positivity)] at tail
  have k := (sum_le_sum fun _ _ => neg_le_abs _).trans (L.ranks Z 0 J)
  simp only [σ.mass_iso (twZero rfl _), σ.rk_iso (twZero rfl _), len_coh, homologyLength_shift, neg_sub, sum_sub_distrib, ← mul_sum, addRightEmbedding_apply] at k tail
  linarith [mul_le_mul_of_nonneg_left tail this.le]

variable (A) in
def Seen (σ : Stability (𝔸.Mod R)) (𝒟 : Set (GrMod 𝒜 (ModuleCat.{0} R) → G → ℝ≥0∞)) (k v : G) (X : 𝔸.Mod R) : Prop :=
  ∃ c, ∀ ε > 0, ∀ L : Lens A σ (-(π / 4)) ε k, ∀ δ ∈ 𝒟, ∀ a, Dom A v a → L.w * stray δ (L.rows.obj X) a ≤ c * ε

section
variable {δ} {u : ℝ} (f : IsSharp A h C z σ) (L : Lens A σ θ ε k) (ε0 : 0 ≤ ε) (κ0 : 0 ≤ κ) (t : IsExt X Y Z)
include f ε0 κ0 t

theorem Lens.stray_sub (d : IsDefect {g | Dom A (u • h) g} δ) (l : Dom A ((κ - u) • h) a) (b : σ.above (θ - π / 2 + C * κ) Z) :
    L.w * stray δ (L.rows.obj X) a ≤ L.w * stray δ (L.rows.obj Y) a + ε * (C * cost r κ * size h Z) := by
  have w := L.pos; have := f.one_le; have := cost_twist_constant_pos r κ; have := size_nonneg h Z
  grw [d.stray_right L.rows (x := ε * (C * cost r κ * size h Z) / L.w) (by positivity) (fun g m => ?_) t.inv, mul_add, mul_div_cancel₀ _ w.ne']
  have e : Dom A (κ • h) (a + g) := (l.add m).congr
  grw [le_div_iff₀' w, L.len_le (σ.rk_of_above ((f.turns κ0 e).above (b.shift (θ := θ + π / 2 + C * κ) (-1))) (by linarith)), f.mass_tw e, (isSize_size h).shift]

theorem Lens.stray_quot {T} (d : IsDefect T δ) (l : Dom A (κ • h) a) (b : σ.below (θ + π / 2 - C * κ) X) :
    L.w * stray δ (L.rows.obj Z) a ≤ L.w * stray δ (L.rows.obj Y) a + ε * (C * cost r κ * size h X) := by
  have w := L.pos
  grw [d.stray_left L.rows a t.rot, mul_add, L.len_le (σ.rk_of_below ((f.turns κ0 l).below (b.shift (θ := θ - π / 2 - C * κ) 1)) (by linarith)), f.mass_tw l,
    (isSize_size h).shift]

end

theorem Seen.seen_of_isNearlyRegularComplex {u v : G} (d : ∀ δ ∈ 𝒟, IsDefect {g | Dom A u g} δ) (nef : k ∈ A.nef) (pos : u ∈ A.nef) (n : IsNearlyRegularComplex A 𝒟 h 0 N)
    (l : h - u - (4 * (r + 1) : ℝ) • k - v ∈ A.nef) : Seen A σ 𝒟 k v N := ⟨0, fun ε _ L δ m a e => by
  obtain ⟨c, -, h⟩ := L.exists_cone d nef pos
  grw [h le_rfl (.zero_id (isZero_zero _) N) (.zero d) n (e.mono l) δ m]
  exacts [by simp, L.pos.le]⟩

theorem Seen.made (n : Seen A σ 𝒟 k ((2 * κ) • h) N) (f : IsSharp A h C z σ) (d : ∀ δ ∈ 𝒟, IsDefect {g | Dom A (κ • h) g} δ) (κ0 : 0 ≤ κ) (l : C * κ ≤ 1 / 12)
    (m : Made σ N X) : Seen A σ 𝒟 k ((2 * κ) • h) X := by
  have := pi_gt_three
  induction m with
  | base => exact n
  | iso _ e ih => exact ih.imp fun _ h ε p L δ m a i => (d δ m).stray_iso (L.rows.mapIso e) a ▸ h ε p L δ m a i
  | sum _ _ u v =>
    obtain ⟨⟨c, u⟩, c', v⟩ := And.intro u v
    exact ⟨c + c', fun ε p L δ m a i => by have := L.pos; grw [(d δ m).stray_sum, mul_add, u ε p L δ m a i, v ε p L δ m a i, add_mul]⟩
  | sub _ t b ih =>
    obtain ⟨c, u⟩ := ih
    exact ⟨_, fun ε p L δ m a i => (L.stray_sub (κ := 3 * κ) f p.le (by positivity) t (d δ m) i.congr (b.mono (by linarith))).trans
      ((add_le_add (u ε p L δ m a i) (mul_comm ..).le).trans (add_mul ..).ge)⟩
  | quot _ t b ih =>
    obtain ⟨c, u⟩ := ih
    exact ⟨_, fun ε p L δ m a i => (L.stray_quot f p.le (by positivity) t (d δ m) i (b.mono (by linarith))).trans
      ((add_le_add (u ε p L δ m a i) (mul_comm ..).le).trans (add_mul ..).ge)⟩

theorem Seen.eventually_isNearlyRegularComplex (n : Seen A σ 𝒟 k ((2 * κ) • h) X) (f : IsSharp A h C z σ) {T} (e : ∀ δ ∈ 𝒟, IsDefect T δ) (κ0 : 0 ≤ κ) (l : C * κ ≤ 1 / 12)
    (b : σ.Between (-(2 * π / 3)) (π / 6) X) (p : 0 < x) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ L : Lens A σ (-(π / 4)) ε k, IsNearlyRegularComplex A 𝒟 ((2 * κ) • h) (x / L.w) (L.on X) := by
  obtain ⟨c, n⟩ := n
  have := pi_gt_three
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((Hall.Angles.Ordinary.small_mul c p).and (Hall.Angles.Ordinary.small_mul (C * cost r (2 * κ) * size h X) p))]
    with ε (ε0 : 0 < ε) ⟨u, v⟩ L a d
  refine ⟨(le_div_iff₀' L.pos).2 ?_, fun δ m => (le_div_iff₀' L.pos).2 ?_⟩
  · grw [L.irreg_le (((f.turns (by positivity) d).between b).mono (by linarith) (by linarith)), f.mass_tw d]; linarith
  · grw [(e δ m).stray_iso (L.iso X), n ε ε0 L δ m a d, u]

theorem Lens.ext (L : Lens A σ θ ε k) : IsExt X Y Z → IsExt (L.on X) (L.on Y) (L.on Z) := fun ⟨_, _, t⟩ => by
  obtain ⟨T, s, ⟨e⟩⟩ := exists_splits (FinPart.isTri_iff.1 t)
  have m {X : 𝔸.Mod R} {K} (e : X.obj ≅ (𝔸.Q R).obj K) := (Rate.Fast.apply_model L.V e).some.symm
  obtain ⟨_, _, t⟩ := FinPart.isExt_iff.2 ((Splits.isTri (𝔸 := 𝔸) ((L.V.operation 𝔸 R).splits s)).isExt.of_iso (m (ShortComplex.π₁.mapIso e))
    (m (ShortComplex.π₂.mapIso e)) (m (ShortComplex.π₃.mapIso e)))
  exact (t.shift L.j).isExt

end FormsAsCovers.Summit.Transport.Frame
