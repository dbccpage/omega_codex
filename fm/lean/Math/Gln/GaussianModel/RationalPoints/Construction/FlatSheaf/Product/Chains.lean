import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Product.FiniteProductStages
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.FlatStages
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.ChainRefinement
import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Main

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub MeasureTheory Product Finset
open scoped RealInnerProductSpace
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U U₁ U₂ I ι κ : Type} [Finite ι] [Finite κ]
  [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] [AddCommGroup U₁] [Module ℝ U₁] [ShiftRightModule c.spectrum U₁]
  [AddCommGroup U₂] [Module ℝ U₂] [ShiftRightModule c.spectrum U₂] [c.spectrum.Growth] {S : Set Site}

namespace Product
variable {V₁ V₂ V : Vars c}

theorem disjoint_sites (a : V₁.sites ⊆ S) (b : V₂.sites ⊆ Sᶜ) : Disjoint V₁.sites V₂.sites := disjoint_compl_right.mono a b

theorem joins_union (a : V₁.sites ⊆ S) (b : V₂.sites ⊆ Sᶜ) (x₁ x₂) : Joins V₁ V₂ (V₁.union V₂ (disjoint_sites a b)) S x₁ x₂ (V₁.keep x₁ + V₂.keep x₂) :=
  have d := axes_disjoint (disjoint_sites a b)
  ⟨Vars.isUnion _ a b, fun F m => by simp [Vars.keep_apply, m, disjoint_left.1 d m], fun F m => by simp [Vars.keep_apply, m, disjoint_right.1 d m]⟩

def cell (b₁ t₁ lo hi t₂ X : L.Sub Unit) : L.Sub Unit := X ⊓ hi ⊔ (b₁ ⊓ t₂ ⊔ t₁ ⊓ lo)

structure Inside (V : Vars c) (x : Axis c → c.spectrum.N) (S : Set Site) (b lo hi t : L.Sub Unit) : Prop where
  outer : V.IsFiniteDegreeSubquotient x b t
  inner : V.IsFiniteDegreeSubquotient x lo hi
  bot_le : b ≤ lo
  le_top : hi ≤ t
  on_bot : On S b
  on_lo : On S lo
  on_hi : On S hi
  on_top : On S t

namespace Inside
variable {x x₁ x₂ : Axis c → c.spectrum.N} {b₁ l₁ h₁ t₁ b₂ l₂ h₂ t₂ : L.Sub Unit} {S' T : Set Site}

theorem mono (a : Inside V₁ x₁ S b₁ l₁ h₁ t₁) (l : S ⊆ T) : Inside V₁ x₁ T b₁ l₁ h₁ t₁ :=
  ⟨a.1, a.2, a.3, a.4, On.mono a.5 l, On.mono a.6 l, On.mono a.7 l, On.mono a.8 l⟩

variable (a : Inside V₁ x₁ S b₁ l₁ h₁ t₁) (b : Inside V₂ x₂ S' b₂ l₂ h₂ t₂)
include a b

theorem cell_spec : l₁ ⊓ h₂ ⊔ h₁ ⊓ l₂ ≤ cell b₁ t₁ l₂ h₂ t₂ l₁ ∧ cell b₁ t₁ l₂ h₂ t₂ l₁ ≤ l₁ ⊔ l₂ ∧
    cell b₁ t₁ l₂ h₂ t₂ h₁ = h₁ ⊓ h₂ ⊔ cell b₁ t₁ l₂ h₂ t₂ l₁ := by
  have := a.3; have := a.4; have := a.2.3
  unfold cell; refine ⟨?_, ?_, ?_⟩ <;> order

variable (j : Joins V₁ V₂ V S x₁ x₂ x) (d : S' ⊆ Sᶜ)
include j d

theorem prod (u : S ⊆ T) (v : S' ⊆ T) : Inside V x T (b₁ ⊓ t₂ ⊔ t₁ ⊓ b₂) (cell b₁ t₁ l₂ h₂ t₂ l₁) (cell b₁ t₁ l₂ h₂ t₂ h₁) (t₁ ⊓ t₂) := by
  obtain ⟨-, -, _, _, _, _, _, _⟩ := a.mono u
  obtain ⟨-, -, _, _, _, _, _, _⟩ := b.mono v
  replace b := b.mono d
  have := j.fin a.1.1 (a.1.3.trans a.1.4) a.5; have := j.fin a.2.1 (a.2.3.trans a.2.4) a.6; have := j.fin a.2.2 a.2.4 a.7; have := j.fin a.1.2 a.1.4 a.8
  have := j.symm.fin b.1.1 (b.1.3.trans b.1.4) b.5; have := j.symm.fin b.2.1 (b.2.3.trans b.2.4) b.6
  have := j.symm.fin b.2.2 b.2.4 b.7; have := j.symm.fin b.1.2 b.1.4 b.8
  have := a.2.3; have := b.2.3
  have : t₁ ⊓ t₂ ≤ V.amb.pow Unit := by rw [j.union.amb, pow_inf]; exact inf_le_inf a.1.4 b.1.4
  unfold cell
  exact ⟨⟨by in_class, by in_class, by order, this⟩, ⟨by in_class, by in_class, by order, by order⟩, by order, by order, by in_class, by in_class,
    by in_class, by in_class⟩

theorem slopes : V.slopes x (cell b₁ t₁ l₂ h₂ t₂ l₁) (cell b₁ t₁ l₂ h₂ t₂ h₁) = V₁.slopes x₁ l₁ h₁ ∗ V₂.slopes x₂ l₂ h₂ ∧
    rk (cell b₁ t₁ l₂ h₂ t₂ h₁) - rk (cell b₁ t₁ l₂ h₂ t₂ l₁) = (rk h₁ - rk l₁) * (rk h₂ - rk l₂) ∧
      V.deg x (cell b₁ t₁ l₂ h₂ t₂ h₁) - V.deg x (cell b₁ t₁ l₂ h₂ t₂ l₁) =
        (rk h₂ - rk l₂) * (V₁.deg x₁ h₁ - V₁.deg x₁ l₁) + (rk h₁ - rk l₁) * (V₂.deg x₂ h₂ - V₂.deg x₂ l₂) := by
  obtain ⟨l, u, e⟩ := a.cell_spec b
  have q := (a.prod b j d S.subset_univ S'.subset_univ).inner
  replace b := b.mono d
  rw [e] at q ⊢
  exact ⟨j.slopes_unit a.2 b.2 a.6 a.7 b.6 b.7 q l u, j.deg_unit a.2 b.2 a.6 a.7 b.6 b.7 q l u⟩

end Inside

variable [FiniteDimensional ℝ U]

theorem sum_chernForm_product {α β : Type} [Fintype α] [Fintype β] (s : α → ℝ) (t : β → ℝ) (g : α → Form U) (h : β → Form U) (x v : U) :
    ∑ b, ∑ a, s a * t b * (g a + h b).ch x v = (∑ b, t b) * (∑ a, s a * (g a).ch x v) + (∑ a, s a) * (∑ b, t b * (h b).ch x v) +
      (∑ a, s a • g a) x * (∑ b, t b • h b) v + (∑ b, t b • h b) x * (∑ a, s a • g a) v -
        2 * ⟪(∑ a, s a • g a).kappa x v, (∑ b, t b • h b).kappa x v⟫ := by
  rw [mul_comm (∑ b, t b), mul_comm ((∑ b, t b • h b) x)]
  simp only [Form.sum_apply, map_sum, LinearMap.sum_apply, inner_sum]
  simp only [mul_sum _ (fun b : β => _)]
  simp only [sum_inner, sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  simp only [Form.chernForm_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, norm_add_sq_real, Form.add_apply, Form.smul_apply,
    real_inner_smul_left, real_inner_smul_right]
  ring

end Product

namespace Member
variable [FiniteDimensional ℝ U] [FiniteDimensional ℝ U₁] [FiniteDimensional ℝ U₂] {m : Member c U Unit} {m₁ : Member c U₁ Unit} {m₂ : Member c U₂ Unit}

theorem Regular.inside (r : m.Regular) (o : m.IsChainOnSites S) (t x) : Inside m.vars (m.probe x) S m.bot (m.lo t) (m.hi t) m.top :=
  have l := m.fills.le fun t => (m.subq t x).3
  ⟨⟨r.1.left.fin _, r.1.right.fin _, l.1, r.1.right.le⟩, m.subq t x, (l.2 t).1, (l.2 t).2, o.bot, o.lo t, o.hi t, o.top⟩

variable (m₁ m₂ S) in
structure Pair : Prop where
  left : m₁.Regular
  right : m₂.Regular
  on : m₁.IsChainOnSites S
  on' : m₂.IsChainOnSites Sᶜ

namespace Pair
variable (p : Pair S m₁ m₂) (f₁ : ShiftEquivariantMap U U₁) (f₂ : ShiftEquivariantMap U U₂)

def prod : Member c U Unit where
  vars := m₁.vars.union m₂.vars (disjoint_sites p.on.1 p.on'.1)
  probe := m₁.vars.keep.comp (m₁.probe.comp f₁) + m₂.vars.keep.comp (m₂.probe.comp f₂)
  bot := m₁.bot ⊓ m₂.top ⊔ m₁.top ⊓ m₂.bot
  top := m₁.top ⊓ m₂.top
  T := m₂.T × m₁.T
  lo t := cell m₁.bot m₁.top (m₂.lo t.1) (m₂.hi t.1) m₂.top (m₁.lo t.2)
  hi t := cell m₁.bot m₁.top (m₂.lo t.1) (m₂.hi t.1) m₂.top (m₁.hi t.2)
  chern t := Form.comap f₁ (m₁.chern t.2) + Form.comap f₂ (m₂.chern t.1)
  χ x v := (∑ b, ∑ a, m₁.size a * m₂.size b * (Form.comap f₁ (m₁.chern a) + Form.comap f₂ (m₂.chern b)).ch x v) -
    ((∑ b, m₂.size b) * m₁.disc (f₁ x) (f₁ v) + (∑ a, m₁.size a) * m₂.disc (f₂ x) (f₂ v))
  fills := by
    have l := p.left.1.le
    have f := (m₂.fills.map fun Y => m₁.bot ⊓ m₂.top ⊔ m₁.top ⊓ Y).prod (l := fun b a => cell m₁.bot m₁.top (m₂.lo b) (m₂.hi b) m₂.top (m₁.lo a))
        (u := fun b a => cell m₁.bot m₁.top (m₂.lo b) (m₂.hi b) m₂.top (m₁.hi a)) fun b => by
      have i := p.right.inside p.on' b 0
      have := i.4; have := i.2.3
      convert m₁.fills.map (cell m₁.bot m₁.top (m₂.lo b) (m₂.hi b) m₂.top) using 1 <;> unfold cell <;> order
    rwa [sup_eq_right.2 (inf_le_inf_right m₂.top l)] at f
  subq t x := ((p.left.inside p.on t.2 (f₁ x)).prod (p.right.inside p.on' t.1 (f₂ x)) (joins_union p.on.1 p.on'.1 ..) le_rfl S.subset_univ Sᶜ.subset_univ).2
  deg_eq t x := by
    obtain ⟨-, r, d⟩ := (p.left.inside p.on t.2 (f₁ x)).slopes (p.right.inside p.on' t.1 (f₂ x)) (joins_union p.on.1 p.on'.1 ..) le_rfl
    exact d.trans (by rw [r, m₁.deg_eq, m₂.deg_eq]; simp; ring)
  memLp t x := by
    have := SlopeLawConvolution.memLp_conv (m₁.memLp t.2 (f₁ x)) (m₂.memLp t.1 (f₂ x))
    rwa [← ((p.left.inside p.on t.2 (f₁ x)).slopes (p.right.inside p.on' t.1 (f₂ x)) (joins_union p.on.1 p.on'.1 ..) le_rfl).1] at this

theorem size_eq (b a) : (p.prod f₁ f₂).size (b, a) = m₁.size a * m₂.size b :=
  ((p.left.inside p.on a 0).slopes (p.right.inside p.on' b 0) (joins_union p.on.1 p.on'.1 ..) le_rfl).2.1

theorem sum_eq (f : (p.prod f₁ f₂).T → ℝ) : ∑ t, f t = ∑ b, ∑ a, f (b, a) := Fintype.sum_prod_type f

theorem sum_size : ∑ t, (p.prod f₁ f₂).size t = (∑ a, m₁.size a) * ∑ b, m₂.size b := by simp only [sum_eq, size_eq, ← sum_mul, ← mul_sum]

theorem disc_eq (x v) : (p.prod f₁ f₂).disc x v = (∑ b, m₂.size b) * m₁.disc (f₁ x) (f₁ v) + (∑ a, m₁.size a) * m₂.disc (f₂ x) (f₂ v) := by
  rw [disc, sum_eq]; simp only [size_eq]; exact sub_sub_cancel ..

theorem var_le (x) : ∑ t, (p.prod f₁ f₂).var x t ≤ 2 * ((∑ b, m₂.size b) * (∑ a, m₁.var (f₁ x) a) + (∑ a, m₁.size a) * ∑ b, m₂.var (f₂ x) b) := by
  have this (b a) : (p.prod f₁ f₂).var x (b, a) ≤ m₂.size b * (2 * m₁.var (f₁ x) a) + m₁.size a * (2 * m₂.var (f₂ x) b) := by
    have := (SlopeLawConvolution.conv_sq (m₁.memLp a (f₁ x)) (m₂.memLp b (f₂ x)) (m₁.chern a (f₁ x)) (m₂.chern b (f₂ x))).2
    rwa [Product.slopes_univ (m₁.subq ..), Product.slopes_univ (m₂.subq ..),
      ← ((p.left.inside p.on a (f₁ x)).slopes (p.right.inside p.on' b (f₂ x)) (joins_union p.on.1 p.on'.1 ..) le_rfl).1] at this
  rw [sum_eq]
  refine (sum_le_sum fun b _ => sum_le_sum fun a _ => this b a).trans_eq ?_
  simp only [sum_add_distrib, ← sum_mul, ← mul_sum]; ring

theorem prod_on {T} (a : m₁.IsChainOnSites T) (b : m₂.IsChainOnSites T) : (p.prod f₁ f₂).IsChainOnSites T := by
  obtain ⟨s, _, _, _, _⟩ := a
  obtain ⟨s', _, _, _, _⟩ := b
  refine ⟨(Vars.union_sites (disjoint_sites p.on.1 p.on'.1)).trans_subset (Set.union_subset s s'), ?_, ?_, fun _ => ?_, fun _ => ?_⟩ <;> simp only [prod, cell] <;> in_class

theorem regular : (p.prod f₁ f₂).Regular := by
  have j (x) := joins_union p.on.1 p.on'.1 (m₁.probe (f₁ x)) (m₂.probe (f₂ x))
  have r := p.left.1.tens p.right.1 (j 0).union p.on.bot p.on.top p.on'.bot p.on'.top
  have s : (m₁.bot.tens m₂.top ⊔ m₁.top.tens m₂.bot).reindex (.prodPUnit Unit) = (p.prod f₁ f₂).bot := by
    rw [reindex_eq_map, Lin.Sub.map_sup, ← reindex_eq_map, ← reindex_eq_map, tens_unit, tens_unit, pow_unit, pow_unit]; rfl
  have t : (m₁.top.tens m₂.top).reindex (.prodPUnit Unit) = (p.prod f₁ f₂).top := by rw [tens_unit, pow_unit]; rfl
  refine ⟨s ▸ t ▸ r.reindex _, fun x v => ?_⟩
  have d {U' : Type} [AddCommGroup U'] [Module ℝ U'] [ShiftRightModule c.spectrum U'] (m : Member c U' Unit) (f : ShiftEquivariantMap U U') {x y}
      (e : ∀ F ∈ m.vars.axes, y F = m.probe (f x) F) : (∑ t, m.size t • Form.comap f (m.chern t)) x = m.vars.deg y m.top - m.vars.deg y m.bot := by
    have := m.fills.sum_sub (m.vars.deg (m.probe (f x)))
    simp only [m.deg_eq] at this
    simpa [size, Vars.deg, Vars.lift_congr e] using this
  have e := p.left.1.euler_tens p.right.1 (j 0).union p.on.bot p.on.top p.on'.bot p.on'.top (p.prod f₁ f₂).probe (fun x => d m₁ f₁ (j x).left)
    (fun x => d m₂ f₂ (j x).right) x v
  have e₁ : (m₁.vars.euler m₁.top - m₁.vars.euler m₁.bot) ((p.prod f₁ f₂).probe x) ((p.prod f₁ f₂).probe v) = m₁.χ (f₁ x) (f₁ v) :=
    (congrArg₂ (· - ·) (p.left.1.right.congr (j x).left (j v).left) (p.left.1.left.congr (j x).left (j v).left)).trans (p.left.2 ..).symm
  have e₂ : (m₂.vars.euler m₂.top - m₂.vars.euler m₂.bot) ((p.prod f₁ f₂).probe x) ((p.prod f₁ f₂).probe v) = m₂.χ (f₂ x) (f₂ v) :=
    (congrArg₂ (· - ·) (p.right.1.right.congr (j x).right (j v).right) (p.right.1.left.congr (j x).right (j v).right)).trans (p.right.2 ..).symm
  rw [e₁, e₂, ← (r.left.reindex (.prodPUnit Unit)).euler_eq, ← (r.right.reindex (.prodPUnit Unit)).euler_eq, s, t] at e
  refine Eq.trans ?_ e.symm
  rw [← show ∑ t, m₁.size t = _ from m₁.fills.sum_sub rk, ← show ∑ t, m₂.size t = _ from m₂.fills.sum_sub rk]
  simp only [prod, sum_chernForm_product, disc]
  simp only [Form.chernForm_apply, Form.comap_apply, Form.kappa_comap]; ring

end Pair
end Member
end GaussianFoundations.Points.Construction.Flat
