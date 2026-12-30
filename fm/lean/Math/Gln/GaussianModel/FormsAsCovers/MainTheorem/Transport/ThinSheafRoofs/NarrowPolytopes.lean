import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.ThinSheafRoofs.MonomialCombinations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.AmpleDegreeAxes
import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Growth.Main

noncomputable section
namespace FormsAsCovers.Summit.Transport.Seeds
open GaussianFoundations.Laurent Grand Grand.Variety Grand.Limit Finset
open FormsAsCovers.Sheaf.Growth (Edges edges_seg vol_nsmul_seg)
open Grand.Toric (seg seg_nonneg)
open scoped Pointwise

variable {P : Type} [Divisors P] {d n e I k : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {h f Z g : Deg H} {w w' θ q : ℝ} {t : ℚ} (p : Polar X n e w h f Z)

def hull : Val (X.E n) → ℝ := fun G => p.vertices.sup' p.nonempty G

theorem hull_nonneg : 0 ≤ hull p := let ⟨_, z, l⟩ := p.big; fun G => (mul_nonneg z.le ((X.chart n).variety.H_nonneg G)).trans (l G)

theorem isPolytope_hull : IsPolytope (hull p) := ⟨_, _, rfl⟩

theorem hull_comp : hull p ∘ X.val n = p.Q := (funext p.polytope).symm

theorem seg_comp : seg p.φ ∘ X.val n = f := funext fun x => (max_comm ..).trans (p.fibre x).symm

include p in
theorem fibre_nonneg : 0 ≤ f.1 := seg_comp p ▸ fun _ => seg_nonneg ..

include p in
theorem fibre_convex : IsConvex f.1 := seg_comp p ▸ X.isConvex (by fun_prop)

theorem above_nonneg : 0 ≤ p.h₀.1 := le_trans (hull_comp p ▸ fun _ => hull_nonneg p _) p.le

theorem exists_vertices : ∃ ψ : Fin e → X.E n, (∀ i (G : Val _), G (ψ i) ≤ hull p G) ∧ ∀ G, ∃ i, hull p G = G (ψ i) := by
  have := p.nonempty.to_subtype
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α := p.vertices) (β := Fin e) (by simpa using p.few)
  refine ⟨fun i => (Function.invFun j i).1, fun i G => le_sup' G (Subtype.prop _), fun G => ?_⟩
  obtain ⟨φ, m, eq⟩ := exists_mem_eq_sup' p.nonempty G
  exact ⟨j ⟨φ, m⟩, eq.trans (by simp [Function.leftInverse_invFun j.injective _])⟩

def poly (t : ℚ) : Val (X.E n) → ℝ := (t : ℝ) • hull p + 12 • seg p.φ

theorem isPolytope_poly (z : 0 ≤ t) : IsPolytope (poly p t) := ((isPolytope_hull p).ratCast_smul z).add (by fun_prop)

theorem poly_comp (t) : poly p t ∘ X.val n = 12 • f.1 + (t : ℝ) • p.Q := by rw [← hull_comp, ← seg_comp p, add_comm]; rfl

theorem seg_nsmul (k : ℕ) (φ : X.E n) : seg (k • φ) = k • seg φ := by ext; simp [seg, mul_max_of_nonneg]

theorem edges_poly (z : 0 ≤ t) : Edges (e + 1) (poly p t) := by
  obtain ⟨ψ, a, b⟩ := exists_vertices p
  rw [poly, ← seg_nsmul]
  refine (Rate.edges_smul (mod_cast z) ⟨ψ, fun i G => max_le (a i G) (hull_nonneg p G), hull_nonneg p, fun G => ?_⟩).add (edges_seg _)
  obtain ⟨i, eq⟩ := b G
  exact eq.trans_le ((le_max_left ..).trans (single_le_sum (f := fun i => seg (ψ i)) (fun _ _ => seg_nonneg _) (mem_univ i) G))

theorem absorbs_of {W} (A : Chart X.k X.F (X.E n) d) : FormsAsCovers.Sheaf.Ring.Absorbs (X.chart n).variety W → FormsAsCovers.Sheaf.Ring.Absorbs A.variety W := by
  rintro ⟨t, z, l⟩
  obtain ⟨s, ne, eq⟩ := A.polytope
  obtain ⟨c, pos, k⟩ : ∃ c > 0, ∀ φ ∈ s, ∀ G : Val _, G φ ≤ c * (X.chart n).H G := ((Filter.eventually_gt_atTop 0).and (s.eventually_all.2 fun φ _ =>
    let ⟨c, _, k⟩ := (X.chart n).absorbs φ; (Filter.eventually_ge_atTop c).mono fun _ l G => (k G).trans (mul_le_mul_of_nonneg_right l ((X.chart n).variety.H_nonneg G)))).exists
  refine ⟨t / c, by positivity, le_trans (fun G => ?_) l⟩
  change t / c * A.H G ≤ t * (X.chart n).H G
  grw [show A.H G ≤ _ from (congrFun eq G).trans_le (sup'_le _ _ (k · · G)), ← mul_assoc, div_mul_cancel₀ _ pos.ne']

theorem slim_poly_of_isCompanion {A} (c : IsCompanion X n A) (pos : 0 < I) (big : 13 ≤ θ * k) : Rate.IsNarrowPolytope A.variety θ (poly p (I : ℚ)⁻¹) (k • p.φ) := by
  obtain ⟨t, z, l⟩ := absorbs_of (W := hull p) A p.big
  have a := isPolytope_poly p (t := (I : ℚ)⁻¹) (by simp)
  have q := isPolytope_hull p
  refine ⟨a, ⟨(I : ℝ)⁻¹ * t, by positivity, le_add_of_le_of_nonneg (by push_cast; rw [mul_smul]; gcongr) (nsmul_nonneg (seg_nonneg _) _)⟩, ?_⟩
  have one (k : ℕ) : A.variety.vol (poly p (I : ℚ)⁻¹ + k • seg p.φ) = (I : ℝ)⁻¹ ^ d * A.variety.vol (hull p + ((12 + k) * I) • seg p.φ) := by
    rw [c.vol (by fun_prop), c.vol (by fun_prop), ← X.vol_smul (X.isConvex (by fun_prop)) (by simp)]
    congr 1; ext; simp [poly]; field_simp; ring
  have wide : 2 * A.variety.vol (hull p) ≤ A.variety.vol (hull p + seg p.φ) := by
    rw [c.vol q, c.vol (by fun_prop), Pi.add_comp, hull_comp, seg_comp]; exact p.wide
  have zero := one 0
  rw [zero_smul, add_zero] at zero
  rw [seg_nsmul, one, zero, mul_left_comm, vol_nsmul_seg _ q, vol_nsmul_seg _ q]
  have v := (FormsAsCovers.Sheaf.Ring.Absorbs.vol_pos (X := A.variety) (W := hull p) ⟨t, z, l⟩).le
  have θ0 : 0 ≤ θ := (pos_of_mul_pos_left (lt_of_lt_of_le (by simp) big) k.cast_nonneg).le
  have le := le_mul_of_one_le_left (by linarith : 0 ≤ A.variety.vol (hull p + seg p.φ) - A.variety.vol (hull p)) (Nat.one_le_cast.2 pos)
  gcongr _ * ?_; push_cast
  simp only [mul_assoc]
  generalize (I : ℝ) * _ = x at le
  nlinarith [mul_nonneg θ0 v, mul_nonneg θ0 (by linarith : 0 ≤ x)]

theorem exists_digits (z : 0 ≤ t) : ∃ ψ : Fin e → X.E n, (∀ (a : Fin e → ℕ) x, X.val n x (∑ v, a v • ψ v) ≤ (∑ v, a v : ℕ) * (t * p.h₀.1 x)) ∧ ∀ (Y : X.Over) (k : ℕ),
    Y.all.sec (poly p ((e * d + k) * t) ∘ X.val n) ≤ .closure (Y.all.sec (poly p (e * d * t) ∘ X.val n) * scalar Y '' monomials ψ k) := by
  obtain ⟨ψ, a, b⟩ := exists_vertices p
  have : NeZero e := ⟨(p.nonempty.card_pos.trans_le p.few).ne'⟩
  have t0 : (0 : ℝ) ≤ t := mod_cast z
  have eq : (univ.sup' univ_nonempty fun i => (X.val n · (t • ψ i))) = (t : ℝ) • p.Q := funext fun x => by
    obtain ⟨i, e⟩ := b (X.val n x)
    simp only [Finset.sup'_apply, map_rat_smul, Rat.smul_def, ← mul₀_sup' t0, ← hull_comp]
    exact congrArg _ (le_antisymm (sup'_le _ _ fun i _ => a i _) (le_sup'_of_le _ (mem_univ i) e.le))
  refine ⟨(t • ψ ·), fun k x => ?_, fun Y k => ?_⟩
  · simp only [map_sum, map_nsmul, map_rat_smul, Rat.smul_def, nsmul_eq_mul, Nat.cast_sum, sum_mul]
    gcongr with i; exact (a ..).trans ((p.polytope x).ge.trans (p.le x))
  have := sec_le_closure (Y := Y) (t • ψ ·) ((convex P).Convex.nsmul_mem (fibre_convex p) 12) k
  rw [eq] at this; rw [poly_comp, poly_comp]
  simpa only [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Nat.cast_add, Nat.cast_mul] using this

variable (Y : X.Over) (nef : h ∈ (Y.all.rich H).nef)
include nef

theorem dom (z : Dom (Y.all.rich H) ((20 : ℝ)⁻¹ • h + f) Z) (one : 1 ≤ q) (a b c u : ℝ) (e : a • h + b • p.h₀ + c • Z + u • f = g)
    (l : -10 ≤ a ∧ a ≤ 10 ∧ -10 ≤ b ∧ b ≤ 10 ∧ -10 ≤ c ∧ c ≤ 10 ∧ -q ≤ u ∧ u ≤ q) : Dom (Y.all.rich H) ((50 : ℝ) • (h + q • f)) g := by
  have k {h g : Deg H} {x y : ℝ} (m : Dom (Y.all.rich H) h g) (a : -y ≤ x) (b : x ≤ y) : Dom (Y.all.rich H) (y • h) (x • g) :=
    (le_total 0 x).elim (fun z => (m.smul z).of_le m.nef b) fun z => .of_le (x := -x) m.nef (m.neg.smul (neg_nonneg.2 z)).congr (by linarith)
  have fn : f ∈ (Y.all.rich H).nef := fibre_convex p
  obtain ⟨a₁, a₂, b₁, b₂, c₁, c₂, u₁, u₂⟩ := l
  refine e ▸ ((((k (.refl nef) a₁ a₂).add (k p.dom b₁ b₂)).add (k z c₁ c₂)).add (k (.refl fn) u₁ u₂)).mono ?_
  convert add_mem ((Y.all.rich H).nef.smul_mem (by norm_num : (0 : ℝ) ≤ 39 / 2) nef) ((Y.all.rich H).nef.smul_mem (by linarith : 0 ≤ 49 * q - 20) fn) using 1; module

theorem narrow (a b u : ℝ) (e : a • h + b • p.h₀ + u • f = g) (l : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ u ∧ a + 2 * b ≤ w' ∧ b + u ≤ w' * q) :
    g ∈ (Y.all.rich H).nef ∧ w' • (h + q • f) - g ∈ (Y.all.rich H).nef := by
  have k {x y z : ℝ} {g} (m : g ∈ (Y.all.rich H).nef) (a : 0 ≤ x) (b : 0 ≤ y) (c : 0 ≤ z) : x • h + y • g + z • f ∈ (Y.all.rich H).nef :=
    add_mem (add_mem ((Y.all.rich H).nef.smul_mem a nef) ((Y.all.rich H).nef.smul_mem b m)) ((Y.all.rich H).nef.smul_mem c (fibre_convex p))
  subst e
  exact ⟨k p.convex l.1 l.2.1 l.2.2.1, by convert k p.dom.2 (sub_nonneg.2 l.2.2.2.1) l.2.1 (sub_nonneg.2 l.2.2.2.2) using 1; module⟩

end FormsAsCovers.Summit.Transport.Seeds
