import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.PoleExtension
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Functor
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.RoundedChernForms
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Product.Tensor
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.ChainRefinement
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.WeakRegularity

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Master
open Lin.Sub Filter Topology Finset MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U I : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] {W : Stages c U I} (M : Master W)

def DependsOnlyOnPieceData (s : M.Part) : Prop :=
  ∀ i j j', (W i.1 j).vars = (W i.1 j').vars → (W i.1 j).probe = (W i.1 j').probe → M.round i.1 j = M.round i.1 j' → s i j = s i j'

theorem few_firstGridPart (A) : M.DependsOnlyOnPieceData (M.first A) := fun _ _ _ _ _ _ => rfl

namespace Cover
variable (i : M.Index I) {m : Member c U Unit} (o : m.IsChainOnSites W.sites)

@[reducible] def spot (P : Piece c U) (l : P.vars.sites ⊆ W.sites) (o : On W.sites P.lo) (o' : On W.sites P.hi) : Spot c U :=
  ⟨P, M.x, W.sites, M.F i.2.1, M.w i.2.1, M.pole i.2.1, M.grid i.2.2, l, o, o', M.disjoint.mono_right (M.subset _),
    fun m => (M.nonempty _).elim fun _ h => Set.disjoint_left.1 M.disjoint (l (Vars.sites_subset _ m h)) (M.subset _ h),
    On.mono (M.on _) fun _ h => M.disjoint.subset_compl_left h.1, On.mono (M.on _) fun _ h => h.2, M.good _, M.dom .., M.lt_w .., M.w_lt _⟩

abbrev part (t : m.T) : Spot c U := spot M i (m.piece t 0) o.subset (o.lo t) (o.hi t)

abbrev base : Spot c U := spot M i ⟨m.vars, m.probe, ⊥, ⊥, 0, fun _ => ⟨Class.bot _, Class.bot _, le_rfl, bot_le⟩⟩ o.subset (Class.bot _) (Class.bot _)

variable [c.spectrum.Growth] (N : Submodule ℝ c.spectrum.N) [IsProbeSpace N] (θ : ShiftEquivariantMap U c.spectrum.N) {s : Finset ℕ}
  (r : s.card * (M.grid i.2.2).ε < M.w i.2.1)

variable (s) in
def scale : ℝ := (M.grid i.2.2).ε / (2 * (M.F i.2.1).width) * s.card

include r in
theorem slopes_eq (t) (b : Fin 2) (p) : (base M i o).vars.slopes ((base M i o).probe N θ p) ((part M i o t).split s b) ((part M i o t).split s (b + 1)) =
    ENNReal.ofReal (scale M i s) • m.vars.slopes (m.probe p.1) (m.lo t) (m.hi t) := by
  rw [Spot.testMap_eq_update]; exact (part M i o t).slopes_split r b ..

theorem isSubbundlePair_split (t) (b : Fin 2) (p) : (base M i o).vars.IsFiniteDegreeSubquotient ((base M i o).probe N θ p) ((part M i o t).split s b) ((part M i o t).split s (b + 1)) := by
  rw [Spot.testMap_eq_update]; exact (part M i o t).subquotient_split_succ s b ..

omit [c.spectrum.Growth] in
theorem scale_nonneg : 0 ≤ scale M i s := by have := (M.good i.2.2).pos; have := (M.F i.2.1).width_pos; unfold scale; positivity

@[reducible] def member : Member c (U × N) Unit where
  vars := (base M i o).vars
  probe := (base M i o).probe N θ
  bot := (base M i o).full s m.bot
  top := (base M i o).full s m.top
  T := m.T × Fin 2
  lo t := (part M i o t.1).split s t.2
  hi t := (part M i o t.1).split s (t.2 + 1)
  chern t := .comap .fst (m.chern t.1)
  χ x v := 2 * scale M i s * m.χ x.1 v.1
  fills := (m.fills.map ((base M i o).full s)).prod fun t => Fills.chain ((part M i o t).split s) 2
  subq t := isSubbundlePair_split M i o N θ t.1 t.2
  deg_eq t p := by
    rw [← Product.integral_slopes (isSubbundlePair_split M i o N θ t.1 t.2 p), ← Product.slopes_univ (isSubbundlePair_split M i o N θ t.1 t.2 p), slopes_eq M i o N θ r]
    simp [Product.integral_slopes (m.subq ..), Product.slopes_univ (m.subq ..), m.deg_eq, mul_assoc]
  memLp t p := by rw [slopes_eq M i o N θ r]; exact (m.memLp ..).smul_measure ENNReal.ofReal_ne_top

theorem size_eq (t) : (member M i o N θ r).size t = scale M i s * m.size t.1 := by
  refine (Product.slopes_univ (isSubbundlePair_split M i o N θ t.1 t.2 0)).symm.trans ?_
  rw [slopes_eq M i o N θ r, measureReal_ennreal_smul_apply, Product.slopes_univ (m.subq ..), ENNReal.toReal_ofReal (scale_nonneg M i), Member.size]

theorem var_eq (p t) : (member M i o N θ r).var p t = scale M i s * m.var p.1 t.1 := by
  simp [Member.var, slopes_eq M i o N θ r, scale_nonneg]

theorem disc_eq [FiniteDimensional ℝ U] (x v) : (member M i o N θ r).disc x v = scale M i s * (2 * m.disc x.1 v.1) := by
  simp only [Member.disc, size_eq, Fintype.sum_prod_type]
  simp [Form.chernForm_apply, mul_assoc, ← mul_sum]; ring

theorem on_member (g : m.Regular) : (member M i o N θ r).IsChainOnSites (W.sites ∪ M.sites) :=
  have l : W.sites ⊆ W.sites ∪ M.sites := Set.subset_union_left
  have l' : (M.F i.2.1).sites ⊆ W.sites ∪ M.sites := (M.subset _).trans Set.subset_union_right
  have k (t) := (part M i o t).on_split s l l' (On.mono (M.on _) fun _ h => .inr h.1)
  ⟨(base M i o).new.vars_sites.trans_subset (Set.union_subset l' (o.subset.trans l)), (base M i o).on_full s l l' g.regular.left.sh o.bot,
    (base M i o).on_full s l l' g.regular.right.sh o.top, fun _ => k .., fun _ => k ..⟩

theorem member_weaklyRegular (g : m.Regular) : (member M i o N θ r).IsWeaklyRegularMember := fun ι _ => by
  have off {Y : L.Sub Unit} (h : On W.sites Y) : On (M.F i.2.1).sitesᶜ (Y.pow ι) := Class.pow _ (On.mono h (base M i o).disjoint.subset_compl_right)
  have h := Vars.Regular.roch_grid (fun _ => (g.regular.pow (ι := ι)).1) (base M i o).lifts.fits (base M i o).new (fun _ => off o.bot) (fun _ => off o.top) (M.good i.2.2) r
  have e {Y : L.Sub Unit} (y : m.vars.SubsheafClass Y) : ((base M i o).full s Y).pow ι =
      (base M i o).vars.amb.pow ι ⊓ s.inf fun k => ((M.grid i.2.2).J k (M.F i.2.1)).pow ι ⊔ (base M i o).tr k (Y.pow ι) := by
    simp only [PHom.map_pow _ (Vars.moving_of_subsheaf y), ← pow_sup]
    ext; simp only [Spot.full, Lin.Sub.mem_pow, Lin.Sub.mem_inf, mem_finsetInf, forall_and]
    exact and_congr .rfl ⟨fun h _ m _ => h _ _ m, fun h _ _ m => h _ m _⟩
  rw [← e g.regular.left.sh, ← e g.regular.right.sh] at h
  refine ⟨_, h, fun x v => ?_⟩
  have k (x) : ∀ F ∈ m.vars.axes, (base M i o).probe N θ x F = m.probe x.1 F := fun F h => by
    rw [Spot.testMap_eq_update, Function.update_of_ne (ne_of_mem_of_not_mem h (base M i o).notMem)]
  simp only [g.regular.pow.2, Pi.smul_apply, Finset.sum_apply, Pi.sub_apply, g.regular.left.congr (k x) (k v), g.regular.right.congr (k x) (k v), ← g.χ_eq]
  simp [scale]; ring

theorem low [FiniteDimensional ℝ U] (g : m.Regular) : ∃ q : Form (U × N), ∀ x v, -(q x * q v) ≤ (member M i o N θ r).χ x v := by
  obtain ⟨q, l⟩ := g.low
  have p := mul_nonneg two_pos.le (scale_nonneg M i (s := s))
  refine ⟨√(2 * scale M i s) • .comap .fst q, fun x v => le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (l x.1 v.1) p)⟩
  rw [Form.smul_apply, Form.smul_apply, mul_mul_mul_comm, Real.mul_self_sqrt p, mul_neg]; rfl

end Cover

open Cover
variable [c.spectrum.Growth] [FiniteDimensional ℝ U] (N : Submodule ℝ c.spectrum.N) [IsProbeSpace N] {M} {s : M.Part} {𝒰 : Ultrafilter I} {A : ℝ} {B : ENNReal}

theorem DependsOnlyOnPieceData.exists_cover (few : M.DependsOnlyOnPieceData s) {i} (f : M.Fine s i) {E : (W i.1).Cover} {q : Form U} {q' : Form (U × N)} (g : E.Good W.sites q)
    {centre : E.M → Form U} {R : Finset (Form U)} (mem : ∀ j, M.round i.1 j - centre (E.index j).1 ∈ R) (small : E.Small ((R.card + 1 : ℝ)⁻¹ • q))
    (p : ∀ x, 0 ≤ q x) (l : ∀ x, q x.1 ≤ q' x) : ∃ E' : (M.stages N s i).Cover, E'.IsWeaklyRegularCover (W.sites ∪ M.sites) q' := by
  rw [← Nat.card_eq_finsetCard] at small
  let key (j) : E.M × R := ((E.index j).1, ⟨_, mem j⟩)
  have (a : E.M × R) : ∃ t : Finset ℕ, t.Nonempty ∧ t.card * (M.grid i.2.2).ε < M.w i.2.1 ∧ ∀ j, key j = a → s i j = t := by
    by_cases h : ∃ j, key j = a
    swap; exact ⟨{0}, by simp, by simpa using M.lt_w .., fun j e => (h ⟨j, e⟩).elim⟩
    obtain ⟨j, rfl⟩ := h
    refine ⟨_, f.nonempty j, f.room j, fun j' e => ?_⟩
    have k : E.member (E.index j').1 = E.member (E.index j).1 := congrArg (E.member ·.1) e
    exact few _ _ _ ((congrArg Piece.vars (E.piece_eq j')).trans ((congrArg Member.vars k).trans (congrArg Piece.vars (E.piece_eq j)).symm))
      ((congrArg Piece.probe (E.piece_eq j')).trans ((congrArg Member.probe k).trans (congrArg Piece.probe (E.piece_eq j)).symm)) 
      (by simpa [key] using congrArg (fun a => a.2.1 + centre a.1) e)
  choose t ne room eq using this
  have piece {m : Member c U Unit} (o : m.IsChainOnSites W.sites) (u) {P : Piece c U} {h} (e : P = m.piece u h) (l o₁ o₂) {θ θ' s t} (_ : θ' = θ) (e' : s = t) (r g k) :
      Piece.mk (Cover.spot M i P l o₁ o₂).vars ((Cover.spot M i P l o₁ o₂).probe N θ) ((Cover.spot M i P l o₁ o₂).Φ s P.lo)
        ((Cover.spot M i P l o₁ o₂).Φ s P.hi) g k = (member M i o N θ' (s := t) r).piece (u, 0) g := by
    subst_vars; exact (Piece.mk.injEq ..).mpr ⟨rfl, rfl, Spot.Φ_lo_eq_full .., rfl, rfl⟩
  let E' : (M.stages N s i).Cover :=
    { M := E.M × R
      member a := member M i (g.on a.1) N ((a.2.1 + centre a.1).kappaMap M.x) (room a)
      weight a := E.weight a.1 * (scale M i (t a))⁻¹
      nonneg a := mul_nonneg (E.nonneg _) (inv_nonneg.2 (scale_nonneg M i))
      index := ⟨fun j => ⟨key j, (E.index j).2, 0⟩, fun j j' e => E.index.injective 
        (congrArg (fun a : Σ a : E.M × R, (E.member a.1).T × Fin 2 => (⟨a.1.1, a.2.1⟩ : Σ m, (E.member m).T)) e)⟩
      piece_eq j := piece (g.on _) _ (E.piece_eq j) (W.subset ..) (W.on_lo ..) (W.on_hi ..) (congrArg (Form.kappaMap · M.x) (sub_add_cancel ..)) (eq _ j rfl) ..
      weight_eq j := (E.weight_eq j).imp (fun e => by simp [e]) fun e => by
        simp only [e, eq _ j rfl, scale]; congr 1; rw [div_mul_eq_mul_div, inv_div, mul_comm (M.grid _).ε]; rfl }
  have sum (F : E.M → ℝ) : ∑ a : E.M × R, E.weight a.1 * (scale M i (t a))⁻¹ * (scale M i (t a) * (2 * F a.1)) = 2 * Nat.card R * ∑ m, E.weight m * F m := by
    have this (a) : scale M i (t a) ≠ 0 := by
      have := (M.good i.2.2).pos; have := (M.F i.2.1).width_pos; have := (ne a).card_pos; unfold scale; positivity
    simp only [mul_assoc, inv_mul_cancel_left₀ (this _), Fintype.sum_prod_type, sum_const, card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  have bound (x v) {a : ℝ} (h : a ≤ (Nat.card R + 1 : ℝ)⁻¹ * q (Prod.fst x) * ((Nat.card R + 1 : ℝ)⁻¹ * q (Prod.fst v))) : 2 * Nat.card R * a ≤ q' x * q' v := by
    grw [h, ← mul_le_mul (l x) (l v) (p _) ((p _).trans (l x))]
    have := mul_nonneg (p x.1) (p v.1)
    field_simp; nlinarith [sq_nonneg (Nat.card R : ℝ)]
  refine ⟨E', ⟨fun x => ?_, fun x v => ?_⟩, fun a => Cover.member_weaklyRegular M i _ N _ (room a) (g.regular _), fun a => on_member M i _ N _ (room a) (g.regular _),
    fun x => ?_, fun a => low M i _ N _ (room a) (g.regular _)⟩
  · rw [sq]; refine le_of_eq_of_le (.trans ?_ (sum _)) (bound x x ((small.var x.1).trans_eq (sq _)))
    refine sum_congr rfl fun a _ => congrArg _ ((sum_congr rfl fun u _ => var_eq M i _ N _ (room a) x u).trans ?_)
    rw [← mul_sum, mul_sum _ _ 2]; exact congrArg _ ((Fintype.sum_prod_type _).trans (by simp))
  · exact le_of_eq_of_le ((sum_congr rfl fun a _ => congrArg _ (disc_eq M i _ N _ (room a) x v)).trans (sum fun m => (E.member m).disc x.1 v.1))
      (bound x v (small.disc x.1 v.1))
  refine le_of_eq_of_le (sum_congr rfl fun j _ => ?_) ((g.centre x.1).trans (pow_le_pow_left₀ (p _) (l x) 2))
  have e : (M.stages N s i j).size = scale M i (s i j) * (W i.1 j).size := by
    rw [E'.piece_eq j, E.piece_eq j, eq _ j rfl]
    exact size_eq M i (g.on (key j).1) N 0 (room (key j)) ((E.index j).2, 0)
  have := (M.good i.2.2).pos; have := (M.F i.2.1).width_pos; have := (f.nonempty j).card_pos
  change _ * _ * (_ * ((W i.1 j).form x.1 - E.chern j x.1) ^ 2) = _
  rw [e, scale]; field_simp

theorem isWeaklyFlat_sections_stages (h : W.IsFlat 𝒰 B) (r : W.Rounds 𝒰 M.round) (few : M.DependsOnlyOnPieceData s) (d : M.HasDegree s A) (pos : 0 < A) : (M.stages N s).IsWeaklyFlat (M.ultra 𝒰) where
  size := (h.size.comp M.tendsto_fst).congr' ((d.fine pos).mono fun _ f => (f.size_eq N).symm)
  cover q' p' := by
    obtain ⟨q, p⟩ := Form.exists_posDef U
    obtain ⟨C, k, l⟩ := Round.exists_abs_le p' (.comap .fst q)
    have p : (C⁻¹ • q).PosDef := fun x n => mul_pos (inv_pos.2 k) (p x n)
    filter_upwards [d.fine pos, M.tendsto_fst.eventually (r.eventuallyExistsGoodCover _ p)] with i f ⟨E, g, _, _, mem, small⟩
    exact few.exists_cover N f g mem small p.nonneg fun x => (inv_mul_le_iff₀ k).2 ((le_abs_self _).trans (l x))

end GaussianFoundations.Points.Construction.Flat.Master
