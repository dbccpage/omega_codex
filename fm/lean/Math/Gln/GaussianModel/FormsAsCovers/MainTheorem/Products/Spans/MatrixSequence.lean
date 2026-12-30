import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.SmallResolution
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.AtomFamilies

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory Grand.Limit RamanujanBound Finset Tests.Filtration Products.Lat Products.Lat.Stage Filter Topology
open Summit.Model (dim block block_apply)
open Transport (fixed)
variable {P ι : Type} [Divisors P] {d w : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W E : Stage F} {x y : F.Axis} {g e : Point} {c : ℚ≥0} {K₀ : ℝ}

theorem row_finite (W : Stage F) (n a) : Module.Finite (W.Y n).Cᵐᵒᵖ ((W.M n).obj a) := inferInstance

def relMap (K : Rounding x) {Y : X.Over} (M : Y.Mod H) (n l a b) := block M (fun _ => a) (fun _ => b) fun i j => Y.all.of (F.deg (x.i.by K.e) n) (fixed Y (K.k l n i j))

abbrev images {κ : Type} [Fintype κ] (v : κ → W.Endo e) : W.Sub := univ.sup fun k => (v k).push ⊤

theorem images_apply {κ : Type} [Fintype κ] (v : κ → W.Endo e) {n a b} (h : ∀ k, a + (v k).shift n = b) : (images v n).1 b = ⨆ k, (((v k).u n).app a b).range := by
  simp [sup_univ_eq_iSup, Endo.push, Shifted.map_apply _ (h _)]

theorem endo_apply (K : Rounding x) (l n a b) : ((K.endo E l).u n).app a b = relMap K (E.M n) n l a b :=
  LinearMap.ext fun v => funext fun i => (Shifted.matrix_apply _ v i).trans (by rw [relMap, block_apply]; rfl)
theorem rel_apply (K : Rounding x) {n a b} (h : a + F.deg (x.i.by K.e) n = b) : (K.rel E n).1 b = ⨆ l, (relMap K (E.M n) n l a b).range :=
  (images_apply _ fun _ => h).trans (iSup_congr fun l => congrArg _ (endo_apply ..))

theorem le_images (K : Rounding x) (B : E.Sub) (n a) : ⨆ j, .map (relMap K (E.M n) n j a (a + F.deg (x.i.by K.e) n)) (.pi .univ fun _ => (B n).1 a) ≤
    ((univ.sup fun l => (K.endo E l).push (B.pow _)) n).1 (a + F.deg (x.i.by K.e) n) := iSup_le fun j => by
  rw [← endo_apply]; exact (((K.endo E j).u n).map_apply (a := a) rfl (B.pow _ n)).ge.trans (le_sup (f := fun l => (K.endo E l).push (B.pow _)) (mem_univ j) n _)

theorem quot_apply (K : Rounding x) (A : E.Sub) {n a b} (h : a + F.deg (x.i.by K.e) n = b) :
    ((K.rel E ⊔ A.pow _) n).1 b = .comap (((A n).1 b).mkQ.compLeft (Fin (K.q n))) (⨆ l, (relMap K (GradedSubmodules.quot (A n)) n l a b).range) := by
  have this (l) : (relMap K (GradedSubmodules.quot (A n)) n l a b).range = .map (((A n).1 b).mkQ.compLeft _) (relMap K (E.M n) n l a b).range := by
    rw [← LinearMap.range_comp, ← LinearMap.range_comp_of_range_eq_top (f := ((A n).1 a).mkQ.compLeft _) _ (LinearMap.range_eq_top.2 (Submodule.mkQ_surjective _).comp_left)]
    exact congrArg _ (LinearMap.ext fun v => funext fun i => by simp [relMap, -Submodule.mkQ_apply]; rfl)
  simp only [this, ← Submodule.map_iSup]
  exact .trans (congrArg₂ (· ⊔ ·) (rel_apply (E := E) K h) (show Submodule.pi .univ (fun _ => (A n).1 b) = (((A n).1 b).mkQ.compLeft (Fin (K.q n))).ker by ext; simp [funext_iff]))
    (Submodule.comap_map_eq (((A n).1 b).mkQ.compLeft _) _).symm

structure Shape (K : Rounding x) (W : Stage F) (g : Point) where
  M (n : ι) : (W.Y n).Mod H
  finite (n : ι) (a : Deg H) : Module.Finite (W.Y n).Cᵐᵒᵖ ((M n).obj a)
  good (n : ι) ⦃a : Deg H⦄ : IsConvex (a - F.deg g n).1 → ((W.Y n).all.axes H).Good (M n) a
  map (n : ι) : W.M n ⟶ power (M n) (Fin (K.q n))
  onto (n : ι) (a : Deg H) : Function.Surjective ((map n).app a)
  rel : W.Sub
  eq {n : ι} {a b : Deg H} : a + F.deg (x.i.by K.e) n = b → (rel n).1 b = .comap ((map n).app b).hom (⨆ l, (relMap K (M n) n l a b).range)

attribute [instance] Shape.finite

def scaled (x : F.Axis) (c : ℚ≥0) (n : ι) : ℚ →+ Deg H := multiples (F.deg (x.i.by c⁻¹) n)
theorem scaled_eq (p : 0 < c) (n) (t : ℚ≥0) : scaled x c n (c * t) = F.deg (x.i.by t) n := by
  simp only [scaled, multiples, F.deg_by, AddMonoidHom.mk'_apply, smul_smul]; congr 1; push_cast; field_simp

structure Shape.Seen {K : Rounding x} (s : Shape K W g) (K₀ : ℝ) (c : ℚ≥0) (f : ι → Fin (d + 1) → ℝ) where
  Z : W.Sub
  (ε ν : ι → ℝ)
  null : F.Null ε
  pos (n : ι) : 0 < ν n
  S (n : ι) : Sight d (W.Y n).C K₀ (ε n) (ν n)
  view (n : ι) : View (S n) (Z n) (Descends (s.map n)) (scaled x c n) {a | IsConvex (a - F.deg (g + x.i.by K.ℓ) n).1} ((Subring.center _).comap (W.Y n).all.value)
  le : s.rel ≤ Z
  smooth : Z.IsSmooth (g + x.i.by K.ℓ)
  near {a : ι → Deg H} {e : Point} : F.Near e a → (∀ᶠ n in F.𝒰, IsConvex (a n - F.deg (g + x.i.by K.ℓ) n).1) → F.Null (term a Z s.rel)
  dim (n : ι) {a : Deg H} : IsConvex (a - F.deg (g + x.i.by K.ℓ) n).1 → dim (GradedSubmodules.quot (Z n)) a = K.ν n * ∑ j, f n j * dim (s.M n) (a + F.deg (x.i.by j.1) n)

structure ComesFrom (K : Rounding x) (L : ι → Lens d w K₀ c) : Prop where
  pos : 0 < c
  null : F.Null (L · |>.ε)
  e : K.e = 2 * w / c
  ℓ : K.ℓ = 9 * (d + 1) * w / c
  ν (n : ι) : K.ν n = K.q n
  setup {n : ι} {Y : X.Over} {l : Line (Y.all.deg H) d} : l.deg = scaled x c n →
    Nonempty ((L n).Setup l ((convex P).Convex.toAddSubmonoid.comap (Deg H).subtype) fun j a b => Y.all.of (F.deg (x.i.by K.e) n) (fixed Y (K.k j n a b)))

theorem scaled_div (p : 0 < c) (n) (u : ℚ≥0) {v} (e : v = (u : ℚ)) : scaled x c n v = F.deg (x.i.by (u / c)) n := by rw [← scaled_eq p, e]; congr 1; push_cast; field_simp

theorem exists_rounding (x : F.Axis) (L : ι → Lens d w K₀ c) (c0 : 0 < c) (null : F.Null (L · |>.ε)) : ∃ K : Rounding x, ComesFrom K L := by
  choose N long using fun n => exists_inner ((d + 1) * (x.r + 1)) (2 * (w * (L n).q)) (L n).pos.1
  let i (n) := Fintype.equivFin ((L n).Index x.r (N n))
  let t (n) : ℚ≥0 := ((L n).q : ℚ≥0)⁻¹ / c
  have forms (n l) : Forms _ ((L n).rel x.r (N n) l) := (relation_forms (L n).forms l).toeplitz
  choose k mem eq using fun n l a b => exists_form x.Q n (t n) (forms n l a b)
  refine ⟨⟨⟨fun n => Fintype.card ((L n).Index x.r (N n)), fun n => Fintype.card ((L n).Index x.r (N n)), fun _ => Nat.cast_pos.2 Fintype.card_pos, 1, fun _ => (one_mul _).ge⟩,
    2 * w / c, 9 * (d + 1) * w / c, by gcongr; norm_cast; omega, fun l n a b => k n l ((i n).symm a) ((i n).symm b),
    fun l n a b => by convert mem n l _ _; have := (L n).q0; simp only [t]; push_cast; field_simp⟩, c0, null, rfl, rfl, fun _ => rfl, fun {n Y l} hl => ?_⟩
  have cv := F.convex_deg (x.i.by c⁻¹) n
  have top := x.greatest (t n) n; rw [← scaled_div c0 n _ (v := ((L n).q : ℚ)⁻¹) (by simp)] at top
  obtain ⟨T, hT, div⟩ := exists_coefs Y (multiples_convex cv _ (by simp)) top
  have um (j) := Lat.unit_mem Y fun p => (top p).2 ⟨j, rfl⟩
  let y : Coords (Y.all.deg H) ⊤ x.r := ⟨_, fun j => Y.all.cen (scaled x c n ((L n).q : ℚ)⁻¹) (Lat.unit _ ((t n : ℚ) • x.Q.vertex n j)), trivial, fun _ => of_mem ..⟩
  refine ⟨x.r, N n, long n, Classical.ofNonempty, hl ▸ multiples_convex cv, y.x, hl ▸ y.mem, fun j => Y.all.cen 0 (T.uncurry (finProdFinEquiv.symm j)), fun _ => of_mem .., ?_, i n,
    fun j p q => ?_⟩
  · rw [hl]; convert! spanning_of_divides cv (θ := ((L n).q : ℚ)⁻¹) (by simpa using (L n).q0) (k := d) (by rwa [Nat.cast_smul_eq_nsmul]) using 2 with a
    simp only [Equiv.symm_apply_apply]; ext; simp only [cen, AddSubmonoidClass.coe_finsetSum]
    exact ((of_sum fun j _ => by simpa using! Y.all.mul (um j) (hT a j)).trans (sum_congr rfl fun j _ => of_mul (g' := 0) (um j) (hT a j) (add_zero _))).symm
  simp only [eq, Equiv.symm_apply_apply]
  refine .trans (congrArg _ (map_aeval (Y.all.value.comp (Subring.center (Y.all.Alg H)).subtype) (Subring.center Y.Ring).subtype (x := y.x)
    (y := fun j => Lat.unit Y ((t n : ℚ) • x.Q.vertex n j)) (fun j => value_of (um j)) _).symm) (of_value ?_)
  rw [← scaled_div c0 n (2 * w) (v := (2 * (w * (L n).q)) • ((L n).q : ℚ)⁻¹) (by simp [mul_assoc, (L n).q0.ne']), map_nsmul]; exact y.eval_mem (forms n j p q)

namespace ComesFrom
variable {K : Rounding x} {L : ι → Lens d w K₀ c} (h : ComesFrom K L)
include h

theorem deg_e (n) : scaled x c n (2 * w) = F.deg (x.i.by K.e) n := h.e ▸ scaled_div h.pos n _ (by simp)
theorem deg_ℓ (n) : scaled x c n (9 * (d + 1) * w) = F.deg (x.i.by K.ℓ) n := h.ℓ ▸ scaled_div h.pos n _ (by simp)

theorem small {a} (below : F.Below a) : F.Null fun n => (d + 1) * (L n).ε * term a (⊤ : W.Sub) ⊥ n := by
  obtain ⟨B, bound⟩ := W.bounded below
  have pos (n) : 0 ≤ (d + 1) * (L n).ε := mul_nonneg (by positivity) (L n).pos.1.le
  exact squeeze_zero' (.of_forall fun n => mul_nonneg (pos n) (term_nonneg ..)) (bound.mono fun n l => mul_le_mul_of_nonneg_left (l ..) (pos n))
    (by simpa using (h.null.const_mul (d + 1 : ℝ)).mul_const B)

theorem near {Z R : W.Sub} (l : ∀ n a b, a + F.deg (x.i.by K.e) n = b → xs ((Z n).1 b) ((R n).1 b) ≤ (d + 1) * (L n).ε * xs (⊤ : Submodule (W.Y n).Cᵐᵒᵖ ((W.M n).obj a)) ⊥)
    {a p} (k : F.Near p a) (high : ∀ᶠ n in F.𝒰, IsConvex (a n - F.deg (g + x.i.by K.ℓ) n).1) : F.Null (term a Z R) := by
  obtain ⟨B, below⟩ := (k.near_add (F.near_deg 1)).near_below fun _ => add_pos_of_right one_pos _
  refine squeeze_zero (term_nonneg _ _ _) (fun n => ?_) (h.small (W := W) (a := a - F.deg (x.i.by K.e)) ⟨B, ?_⟩)
  · rw [term_eq, term_eq, ← mul_div_assoc]; exact div_le_div_of_nonneg_right (l n _ _ (sub_add_cancel ..)) (W.pos n).le
  filter_upwards [below, high] with n below high
  have := F.convex_sub (s := 1) (t := 1) (g := x.i.by K.e) (e := g + x.i.by K.ℓ) (fun i => by rw [one_mul, one_mul]; exact mod_cast le_add_left (K.by_le i)) n
  have add {a b c : Deg H} (p : IsConvex a.1) (q : IsConvex b.1) (e : c = a + b) : IsConvex c.1 := e ▸ Divisors.add_mem p q
  exact ⟨add high this (by simp), add below.2 (F.convex_deg (1 + x.i.by K.e) n) (by simp [F.deg_add]; abel)⟩

theorem seen (s : Shape K W g) : Nonempty (s.Seen K₀ c (L · |>.f)) := by
  choose l hl ours no using fun n => exists_line (W.Y n) (F.convex_deg (x.i.by c⁻¹) n)
  change ∀ n, _ = scaled x c n at hl
  choose S Z view rows near using fun n => (h.setup (hl n)).some.exists_level (𝔸 := (W.Y n).all.axes H) (ours n) H.2 (no n) (s.map n) (s.onto n) (s.good n)
  simp only [hl, h.deg_ℓ, h.deg_e, ← F.deg_add] at view rows near
  exact ⟨Z, _, _, by simpa using h.null.const_mul 3, (L · |>.pos.2), S, (view · |>.some), fun n b => (s.eq (sub_add_cancel ..)).trans_le (near n _ b (sub_add_cancel ..)).1,
    fun n a m => (rows n a m).1, h.near fun n a b e => s.eq e ▸ (near n a b e).2, fun n a m => (rows n a m).2.trans (by simp only [← scaled_eq h.pos, h.ν, Fintype.card_fin]; rfl)⟩

theorem resolved (B : E.Sub) : Nonempty (K.Resolved B) := by
  choose l hl _ using fun n => exists_line (E.Y n) (F.convex_deg (x.i.by c⁻¹) n)
  have s (n) := (h.setup (hl n)).some
  have he (n) := congr($(hl n) _).trans (h.deg_e n); have hℓ (n) := congr($(hl n) _).trans (h.deg_ℓ n)
  let f (n) := (powerF _ _ (Fin (K.q n))).map (GradedSubmodules.proj (B n))
  have onto (n a) : Function.Surjective ((f n).app a) := (Submodule.mkQ_surjective _).comp_left
  have near (n a b) (e : a + F.deg (x.i.by K.e) n = b) := (s n).base_near (f n) (onto n) e
  refine ⟨fun n => ⟨(s n).Term, fun m => ((s n).card_term m).trans (by simp), (s n).diff _ _, (s n).diff_diff _ (he n), fun z e => (s n).kills _ (he n) z (hℓ n ▸ e)⟩,
    fun n => f n ≫ (s n).jets _,
    fun n a => ((LinearEquiv.curry (E.Y n).Cᵐᵒᵖ _ _ _).symm.surjective.comp ((s n).into_onto a)).comp (onto n a),
    fun n => ((s n).cover (f n) (onto n)).comap ((s n).z.base _ (relation (w * (L n).q) (L n).mat) (F.deg (x.i.by K.e) n)),
    fun n a => congrArg (Submodule.comap ((f n).app _).hom) ((s n).comap_jets _ a).symm, fun n b => (quot_apply K B (sub_add_cancel ..)).trans_le (near n _ b (sub_add_cancel ..)).1,
    fun k high => h.near (g := 0) (fun n a b e => (congrArg _ (quot_apply K B e)).trans_le (near n a b e).2) k (by rwa [zero_add]), fun g η p => ?_⟩
  filter_upwards [(h.small (W := K.on E) ((F.below_deg g).add (F.below_deg (x.i.by K.e)))).eventually_le_const p] with n le
  grw [← le, term_eq, term_eq, ← mul_div_assoc, ← add_div, F.deg_add, F.deg_add]
  refine div_le_div_of_nonneg_right (le_trans (relLength_mono₂ (K := (E.Y n).C) (V := Fin (K.q n) → (E.M n).obj _)
    (inf_le_inf_left _ (rel_apply K rfl).le) (le_images K B n _)) ((s n).le_tor _ (he n) (B n) _)) ((K.on E).pos n).le

end ComesFrom
end FormsAsCovers.Summit.Products.Spans
