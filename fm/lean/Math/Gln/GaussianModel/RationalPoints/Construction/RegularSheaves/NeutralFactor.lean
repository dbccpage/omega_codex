import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Product
import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Translation

noncomputable section
namespace GaussianFoundations.Points.Construction.Vars
open Finset Lin.Sub Construction.Regular Function
open Rules (mass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {ι : Type} [Finite ι]
  {V : Vars c} {Y Y' : L.Sub ι} {G J Q : L.Sub Unit} {F : Axis c} {w μ μ' : ℝ} {y : c.Point} {φ ψ : Z → ℝ}

def _root_.GaussianFoundations.Points.Construction.Regular.Vanishing (F : Axis c) (w : ℝ) (Q : L.Sub Unit) (μ : ℝ) : Prop :=
  ∃ (y : c.Point) (φ : Z → ℝ), y.General ∧ Smooth φ ∧ μ < w ∧ mass φ = μ ∧ F.value y φ ⊓ F.T w = Q

theorem _root_.GaussianFoundations.Points.Construction.Regular.Vanishing.on_sites (h : Vanishing F w Q μ) : On F.sites Q := by
  obtain ⟨y, φ, -, -, -, -, rfl⟩ := h; in_class

theorem IsGas.exists_affine (h : V.IsGas G) (F : Axis c) : ∃ χ, ∀ {w} (n : V.New F w), n.vars.Exact (G ⊓ F.T w) (χ + (w / F.width) • V.euler G) := by
  let g w := free c.spectrum fun _ : Unit => w
  refine ⟨rk G • (fun x v => (g 0).chi {()} (fun _ => x F) (fun _ => v F) / F.width) +
    cross (V.deg · G) fun x => (g 0).degree {()} (fun _ => x F) / F.width, fun {w} n => ?_⟩
  have m : F ∈ n.vars.axes := mem_insert_self ..
  have p : (alone m).Presents {()} (fun _ => F) (g w) (F.T w) :=
    ⟨by simp [alone], by simp, by simp [alone, g], ⟨by simp [g], 0, by simp [g, margin_zero], by simpa [g] using n.pos⟩, by simp [g, WeightedConfiguration.states, amb, alone]⟩
  obtain ⟨k, e⟩ := h.inf ⟨_, _, _, _, p⟩ (S := V.sites)
    ⟨n.le, alone_le m, by simp [alone], le_rfl, by simpa [sites, alone] using n.disjoint.subset_compl_left⟩
  obtain ⟨-, a, b⟩ := WeightedConfiguration.sub_width (g := g w) (g' := g 0) (notMem_empty ()) (by simp) rfl (by simp)
  have z : (g w).degree ∅ = 0 ∧ ∀ x, (g w).chi ∅ x = 0 := by simp [Form.ext_iff, WeightedConfiguration.degree, WeightedConfiguration.chi, WeightedConfiguration.DeterminantCycleExpansion.der, WeightedConfiguration.DeterminantCycleExpansion.der₂]
  simp only [z, smul_zero, sub_eq_zero, insert_empty] at a b
  have r : rk (F.T w) = w / F.width := by rw [eq_div_iff F.width_pos.ne', mul_comm, F.rk_T n.lt.le, max_eq_left n.pos.le]
  have k := k.exact
  rw [e, p.exact.euler_eq, add_rotate] at k
  simpa only [p.deg_eq, a, b, r, prod_singleton, comp_def] using k

theorem IsGas.exists_value (h : V.IsGas G) (n : V.New F w) : ∃ χ, ∀ {Q μ}, Vanishing F w Q μ → n.vars.Exact (G ⊓ Q) (χ - (μ / F.width) • V.euler G) := by
  obtain ⟨χ, k⟩ := h.exists_affine F
  refine ⟨χ + (w / F.width) • V.euler G, ?_⟩
  rintro _ _ ⟨y, φ, g, s, l, rfl, rfl⟩
  have n' : V.New F (w - mass φ) := ⟨n.1, n.2, sub_pos.2 l, by linarith [n.lt, s.profile.mass_nonneg]⟩
  have f : n'.vars.Fits (Pi.single F φ) := by
    constructor <;> intro H m <;> by_cases e : H = F
    exacts [by simpa [e], by simpa [e] using n'.vars.fits_zero.1 m, by simpa [e] using n.lt, by simpa [e] using n'.vars.lt m]
  have e : f.wide = n.vars := Vars.ext rfl fun H m => (f.wide_w m).trans (by by_cases e : H = F <;> simp [e])
  have m : F ∈ n'.vars.axes := mem_insert_self ..
  have o : On F.sitesᶜ G := On.compl h.on n.1.symm
  have a := moving_of_subsheaf (sh_extend n'.le h.exact.sh (On.compl h.on Set.disjoint_sdiff_left))
  have t := (k n').tr f g
  rw [show F.T (w - mass φ) = F.T (n'.vars.w F) by simp, PHom.map_inf _ a (moving_of_subsheaf (sh_T m)), f.tr_T g m,
    f.tr_freeze g (alone_le m) (by simp +contextual [alone]) a, tr_rat ⟨alg_of_moving a, by simpa [sites, alone]⟩, e] at t
  simpa [sub_div, sub_smul, add_sub] using t

namespace Regular

theorem between (h : V.Regular Y Y') (n : V.New F w) (o : On F.sitesᶜ Y) (o' : On F.sitesᶜ Y') (a : Vanishing F w Q μ) (b : Vanishing F w J μ') (le : J ≤ Q) :
    ∃ χ, n.vars.Exact (Y ⊓ Q.pow ι ⊔ Y' ⊓ J.pow ι) χ ∧ n.vars.Exact (Y' ⊓ Q.pow ι) (χ + ((μ' - μ) / F.width) • (V.euler Y' - V.euler Y)) := by
  classical
  obtain ⟨p, s, t, off, l, rfl, rfl⟩ := h.exists_off F.countable n.1.symm o o'
  choose χ k using fun i => (p.gas i).exists_value n
  have C i : n.vars.Coef (p.C i) := ⟨(p.coef i).1, by rw [n.vars_sites, Set.compl_union]; exact On.inter (off i) (p.coef i).2⟩
  have key (Q : p.σ → L.Sub Unit) (μ : p.σ → ℝ) (h : ∀ i, Vanishing F w (Q i) (μ i)) :
      n.vars.Exact (t.sup fun i => p.C i ⊓ (p.G i ⊓ Q i).pow ι) (∑ i ∈ t, rk (p.C i) • (χ i - (μ i / F.width) • V.euler (p.G i))) := by
    rw [← sup_attach, ← sum_coe_sort]
    exact (Exact.direct (σ := t) (fun i => (k i (h i)).const_inf (C i) ⟨_, by
      rw [n.vars_sites]; exact Class.inf _ (On.inr (p.gas i).on) (On.inl (h i).on_sites), (C i).2⟩) (C ·) (fun _ => inf_le_left)
      ((sum_coe_sort t _).trans ((direct_subset p.direct t).trans (congrArg _ (sup_attach t _).symm)))).1
  have e s {Q μ} (a : Vanishing F w Q μ) : p.sum s ⊓ Q.pow ι = s.sup fun i => p.C i ⊓ (p.G i ⊓ Q).pow ι :=
    (finsetSup_inf_pow fun i _ => Indep.symm ⟨F.sites, a.on_sites, Class.inf _ (off i) (Class.pow _ (On.compl (p.gas i).on n.1.symm))⟩).trans
      (by simp only [Lin.Sub.pow_inf, inf_assoc])
  refine ⟨_, (congrArg (n.vars.Exact · _) ?_).mp (key (fun i => if i ∈ s then Q else J) (fun i => if i ∈ s then μ else μ') (by grind)), ?_⟩
  · rw [e _ a, e _ b]
    refine le_antisymm (Finset.sup_le fun i m => ?_) (_root_.sup_le (Finset.sup_le fun i m => le_sup_of_le (l m) (by simp only [m, ite_true, le_rfl]))
      (sup_mono_fun fun i _ => by split <;> gcongr))
    split; exacts [le_sup_of_le_left (le_sup_of_le ‹_› le_rfl), le_sup_of_le_right (le_sup_of_le m le_rfl)]
  rw [e _ a]; refine (congrArg _ ?_).mp (key _ _ fun _ => a)
  rw [p.euler_eq, p.euler_eq, ← sum_congr (inter_eq_right.2 l) fun _ _ => rfl, ← sum_ite_mem, ← sum_sub_distrib, smul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split <;> module

theorem point (h : V.Regular Y Y') (n : V.New F w) (o : On F.sitesᶜ Y) (o' : On F.sitesᶜ Y') (g : y.General) (s : Smooth φ)
    (l : mass φ < w) : ∃ χ, n.vars.Exact (Y ⊓ (F.T w).pow ι ⊔ Y' ⊓ (F.value y φ ⊓ F.T w).pow ι) χ ∧
      n.vars.Exact (Y' ⊓ (F.T w).pow ι) (χ + (mass φ / F.width) • (V.euler Y' - V.euler Y)) := by
  simpa using h.between (Q := F.T w) (μ := 0) n o o' ⟨y, 0, g, n.vars.fits_zero.1 (mem_insert_self ..), n.pos, by simp, by simp [F.value_zero g.fine]⟩
    ⟨y, φ, g, s, l, rfl, rfl⟩ inf_le_right

end Regular
end GaussianFoundations.Points.Construction.Vars
