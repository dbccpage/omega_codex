import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.NeutralFactor
import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Extensions

noncomputable section
namespace GaussianFoundations.Points.Construction
open Finset Lin.Sub Construction.Regular Function Filter Vars
open Rules (mass comass)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {ι : Type} [Finite ι]
  {V : Vars c} {A B M Y Y' : L.Sub ι} {J Q : L.Sub Unit} {F : Axis c} {w : ℝ} {y : c.Point} {φ ψ : Z → ℝ} {D : Axis c → Z → ℝ} {x : Axis c → c.spectrum.N}
  {χ χ' χ₀ : (Axis c → c.spectrum.N) → (Axis c → c.spectrum.N) → ℝ}

namespace Regular

theorem sup_inf_pow_eq (i : Indep A J) (j : Indep A Q) : (J.pow ι ⊔ A) ⊓ Q.pow ι = A ⊓ Q.pow ι ⊔ (J ⊓ Q).pow ι := by
  refine (eq_of_le_of_rk_le (by rw [Lin.Sub.pow_inf]; order) ?_).symm
  have h := rk_sup_add_inf (A ⊔ J.pow ι) (Q.pow ι)
  rw [sup_assoc, ← Lin.Sub.pow_sup, rk_sup_pow i, rk_sup_pow (i.sup_right j), rk_pow, sup_comm A] at h
  rw [sup_comm (A ⊓ _), rk_layer_pow j (i.inf_right j) inf_le_right]
  linarith [congr((Nat.card ι - rk A) * $(rk_sup_add_inf J Q))]

theorem corner_eq (i : Indep A J) (j : Indep A Q) (l : A ≤ B) : (J.pow ι ⊔ A) ⊓ (B ⊓ Q.pow ι) = A ⊓ Q.pow ι ⊔ B ⊓ (J ⊓ Q).pow ι := by
  rw [inf_comm B, ← inf_assoc, sup_inf_pow_eq i j, sup_inf_assoc_of_le _ (inf_le_left.trans l), inf_comm B]

namespace Vanishing
variable {μ μ' : ℝ} (h : Vanishing F w Q μ) (n : V.New F w)
include h n

theorem rk_eq : F.width * rk Q = w - μ := by
  obtain ⟨y, φ, g, s, l, rfl, rfl⟩ := h
  simpa [l.le] using (F.ideal_value g.fine s.profile).rk_eq (A := (⊤ : L.Sub Unit)) (Class.top _) .zero n.lt.le

theorem sh : n.vars.SubsheafClass Q := by
  obtain ⟨y, φ, g, s, -, -, rfl⟩ := h; simpa using sh_value (V := n.vars) g (mem_insert_self ..) s.profile

theorem neutral (d : n.vars.Lifts x D) : IsSubbundlePair (n.vars.ev D Q) (n.vars.ev D (F.T w)) ∧ SlopesLe 0 (n.vars.ev D Q) (n.vars.ev D (F.T w)) (-comass (D F)) ∧
    ht (n.vars.ev D Q) - ht (n.vars.ev D (F.T w)) = -comass (D F) * (μ / F.width) := by
  obtain ⟨y, φ, g, s, l, rfl, rfl⟩ := h
  have m : F ∈ n.vars.axes := mem_insert_self ..
  have e : n.vars.w F = w := by simp
  obtain ⟨q, k⟩ := h0_value F g s (d.fits.smooth m) (by linarith) (d.lt m)
  rw [← d.fits.ev_value g m s, ← d.fits.ev_T m, e] at q k
  generalize n.vars.ev D (F.value y φ ⊓ F.T w) = A, n.vars.ev D (F.T w) = B at q k ⊢
  have k a : h0 A B (a + comass (D F)) = mass φ / F.width * max a 0 := by have := F.width_pos; field_simp; linarith [k a]
  refine ⟨q, (slopesLe_iff q).2 (by simpa using (k 0).le), ?_⟩
  have t := ((tendsto_h1 q).comp (tendsto_atTop_add_const_right _ (comass (D F)) tendsto_id)).congr'
    (f₂ := fun a => a * (mass φ / F.width - (rk B - rk A)) - (ht A - ht B + comass (D F) * (rk B - rk A))) <|
    (eventually_ge_atTop 0).mono fun a p => by
      have := h0_sub_h1 A B (a + comass (D F)); rw [k, max_eq_left p] at this; simp only [comp_apply, id]; linarith
  have r : rk B - rk A = mass φ / F.width := by
    have := ((t.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)).sub t).congr (f₂ := fun _ => mass φ / F.width - (rk B - rk A)) fun _ => by simp; ring
    linarith [tendsto_const_nhds_iff.1 this]
  simp [r] at t; linarith

variable (h' : Vanishing F w J μ') (l : J ≤ Q) (o : On F.sitesᶜ A) (o' : On F.sitesᶜ B)

omit h in
theorem extend (a : V.SubsheafClass A) (o : On F.sitesᶜ A) : n.vars.SubsheafClass A ∧ ∀ {D}, n.vars.Fits D → n.vars.ev D A = V.ev D A :=
  have o : On (n.vars.sites \ V.sites)ᶜ A := On.mono o (by rw [n.vars_sites]; grind)
  ⟨sh_extend n.le a o, fun f => f.ev_extend n.le (moving_of_subsheaf a) o⟩

omit h in
theorem lifts (d : n.vars.Lifts x D) : V.Lifts x D := ⟨fun m => d.1 (n.le m).1, fun m => d.2 (n.le m).1, fun m => (n.le m).2 ▸ d.3 (n.le m).1⟩

include h' l o o'

theorem adds (d : n.vars.Lifts x D) (q : V.IsFiniteDegreeSubquotient x A B) :
    Adds (V.ev D A) (V.ev D B) (n.vars.ev D J) (n.vars.ev D Q) (n.vars.ev D (A ⊓ Q.pow ι ⊔ B ⊓ J.pow ι)) (n.vars.ev D (B ⊓ Q.pow ι)) := by
  have a := moving_of_subsheaf (extend n q.1.1 o).1
  have b := moving_of_subsheaf (extend n q.2.1 o').1
  have j := moving_of_subsheaf (h'.sh n)
  have k := moving_of_subsheaf (h.sh n)
  simp (disch := in_class) only [PHom.map_sup, PHom.map_inf, PHom.map_pow, (extend n q.1.1 o).2 d.fits, (extend n q.2.1 o').2 d.fits]
  have e {Q μ} (h : Vanishing F w Q μ) : On F.sites (n.vars.ev D Q) := by
    obtain ⟨y, φ, g, s, -, -, rfl⟩ := h
    have := d.fits.ev_value g (mem_insert_self ..) s
    simp only [New.vars_w, update_self] at this; rw [this]; in_class
  have f := (lifts n d).fits
  exact adds_pow ((lifts n d).isFiniteDegreeSubquotient_eval q) ⟨(h'.neutral n d).1.1, (h.neutral n d).1.1, PHom.mono _ j k l⟩ (On.indep_compl (Class.prod _ (e h') (e h))
    (Class.prod _ (f.on_ev q.1.2.1 n.1.subset_compl_right o) (f.on_ev q.2.2.1 n.1.subset_compl_right o'))).symm

theorem deg_eq (q : V.IsFiniteDegreeSubquotient x A B) :
    n.vars.deg x (B ⊓ Q.pow ι) - n.vars.deg x (A ⊓ Q.pow ι ⊔ B ⊓ J.pow ι) = (μ' - μ) / F.width * (V.deg x B - V.deg x A) := by
  have d := n.vars.lifts x
  have a := moving_of_subsheaf (extend n q.1.1 o).1
  have b := moving_of_subsheaf (extend n q.2.1 o').1
  have j := moving_of_subsheaf (h'.sh n)
  have k := moving_of_subsheaf (h.sh n)
  have p := h.adds n h' l o o' d q
  have e := p.ht_eq
  have r := p.rk_eq
  have ρ : rk Q - rk J = (μ' - μ) / F.width := by have := F.width_pos; field_simp; linarith [h.rk_eq n, h'.rk_eq n]
  simp (disch := in_class) only [PartialRankEmbedding.rk_eq (n.vars.ev _), PartialRankEmbedding.rk_eq _ q.1.2.1, PartialRankEmbedding.rk_eq _ q.2.2.1, ρ] at e r
  rw [(lifts n d).deg_eq q.1 (q.3.trans q.4), (lifts n d).deg_eq q.2 q.4, Vars.deg, Vars.deg,
    show n.vars.ν (n.vars.lift x) = comass (n.vars.lift x F) + V.ν (n.vars.lift x) from sum_insert n.2]
  linear_combination e + (comass (n.vars.lift x F) + V.ν (n.vars.lift x)) * r + (rk B - rk A) * ((h'.neutral n d).2.2 - (h.neutral n d).2.2)

end Vanishing

variable {g : Grid c} {s : Finset ℕ} {k : ℕ}

theorem vanishing_grid (good : g.Good) (l : #s * g.ε < w) {t} (u : t ⊆ s) : Vanishing F w (t.inf (g.J · F) ⊓ F.T w) (#t * g.ε) :=
  ⟨g.y, ∑ k ∈ t, g.point k, good.general, Smooth.sum fun k _ => good.smooth_point k, lt_of_le_of_lt (by gcongr; exact good.pos.le) l,
    by simp only [mass, Finset.sum_apply]; exact (MeasureTheory.integral_finsetSum _ fun k _ => (good.smooth_point k).profile.integrable).trans
         ((sum_congr rfl fun k _ => g.mass_point k).trans (by simp)), by rw [good.inf_J]⟩

theorem exact_corner {μ μ'} (h : V.Regular Y Y') (f : V.Fits D) (n : f.wide.New F w) (o : On F.sitesᶜ Y) (o' : On F.sitesᶜ Y') (g : y.General)
    (a : Vanishing F w Q μ) (b : Vanishing F w J μ') (l : J ≤ Q) : ∃ χ, n.vars.Exact (V.tr y D Y ⊓ Q.pow ι ⊔ V.tr y D Y' ⊓ J.pow ι) χ ∧
      n.vars.Exact (V.tr y D Y' ⊓ Q.pow ι) (χ + ((μ' - μ) / F.width) • (V.euler Y' - V.euler Y)) := by
  have n' : V.New F w := ⟨n.1, n.2, n.3, n.4⟩
  obtain ⟨χ, i, j⟩ := h.between n' o o' a b l
  have all {P : Axis c → Prop} (a : P F) (b : ∀ G ∈ V.axes, G ≠ F → P G) : ∀ G ∈ n'.vars.axes, P G :=
    forall_mem_insert .. |>.2 ⟨a, fun G m => b G m (ne_of_mem_of_not_mem m n'.2)⟩
  have f' : n'.vars.Fits (update D F 0) := by
    constructor <;> refine @all _ ?_ fun G m e => ?_
    exacts [by simpa using n'.vars.fits_zero.1 (mem_insert_self ..), by simpa [e] using f.1 m, by simpa using n.4, by simpa [e] using f.2 m]
  have e : f'.wide = n.vars := Vars.ext rfl fun G m => (f'.wide_w m).trans <| by revert G; exact all (by simp) fun G m e => by simp [e, f.wide_w m]
  have m : F ∈ n'.vars.axes := mem_insert_self ..
  have t {Y : L.Sub ι} (h : V.SubsheafClass Y) (o : On F.sitesᶜ Y) : n'.vars.tr y (update D F 0) Y = V.tr y D Y := by
    rw [f'.tr_extend g n'.le (moving_of_subsheaf h) (On.mono o (by rw [n'.vars_sites]; grind)), tr_congr fun G m => update_of_ne (ne_of_mem_of_not_mem m n'.2) ..]
  have u {Q μ} (a : Vanishing F w Q μ) : n'.vars.tr y (update D F 0) Q = Q := by
    rw [f'.tr_freeze g n'.le (all (by simp) (by tauto)) (moving_of_subsheaf (a.sh n')), tr_rat ⟨alg_of_moving (moving_of_subsheaf (a.sh n')), On.compl a.on_sites n'.1⟩]
  have := moving_of_subsheaf (Vanishing.extend n' h.left.sh o).1
  have := moving_of_subsheaf (Vanishing.extend n' h.right.sh o').1
  have := moving_of_subsheaf (a.sh n')
  have := moving_of_subsheaf (b.sh n')
  have r := And.intro (i.tr f' g) (j.tr f' g)
  simp (disch := in_class) only [PHom.map_sup, PHom.map_inf, PHom.map_pow, e, t h.left.sh o, t h.right.sh o', u a, u b] at r
  exact ⟨χ, r⟩

section
variable (n : V.New F w) (good : g.Good) (l : #s * g.ε < w)
include good l

theorem above_point (m : k ∈ s) (h : V.BoundedAbove A) (o : On F.sitesᶜ A) : n.vars.BoundedAbove (((g.J k F).pow ι ⊔ A) ⊓ n.vars.amb.pow ι) := by
  have a := vanishing_grid (F := F) good l (empty_subset s)
  have b := vanishing_grid (F := F) good l (singleton_subset_iff.2 m)
  simp only [inf_empty, top_inf_eq, inf_singleton] at a b
  have o' : On F.sitesᶜ (V.amb.pow ι) := Class.pow _ (On.compl V.on_ambient n.1.symm)
  have e : n.vars.amb.pow ι = V.amb.pow ι ⊓ (F.T w).pow ι := by rw [n.newVars_ambient, inf_comm, Lin.Sub.pow_inf]
  have q := corner_eq (J := g.J k F) (Q := F.T w) (On.indep_compl (F.on_value le_rfl) o).symm (On.indep_compl (F.on_T le_rfl) o).symm (h.subq 0).3
  have p {x D} (d : n.vars.Lifts x D) := a.adds n b inf_le_right o o' d (h.subq x)
  have sh := n.vars.SubsheafClass.sup (Class.inf _ (Vanishing.extend n (h.subq 0).1.1 o).1 (Class.pow _ (a.sh n)))
    (Class.inf _ (Vanishing.extend n (h.subq 0).2.1 o').1 (Class.pow _ (b.sh n)))
  rw [← q, ← e] at p sh
  exact ⟨fun x => ⟨⟨sh, moving_of_subsheaf sh, (p (lifts _ x)).isSubbundlePair_tensor.1⟩, Class.pow _ finite_ambient, inf_le_right, le_rfl⟩,
    fun d => (h.slopes (Vanishing.lifts n d)).elim fun _ k => ⟨_, (p d).le k (b.neutral n d).2.1⟩⟩

theorem above_grid {A : ℕ → L.Sub ι} (h : ∀ k, V.BoundedAbove (A k)) (o : ∀ k, On F.sitesᶜ (A k)) {t} (u : t ⊆ s) :
    n.vars.BoundedAbove (n.vars.amb.pow ι ⊓ t.inf fun k => (g.J k F).pow ι ⊔ A k) :=
  inf_induction (p := fun X => n.vars.BoundedAbove (n.vars.amb.pow ι ⊓ X)) (by simpa using exact_ambient.boundedAbove)
    (fun _ a _ b => inf_inf_distrib_left (α := L.Sub ι) .. ▸ a.inf b) fun k m => inf_comm (α := L.Sub ι) .. ▸ above_point n good l (u m) (h k) (o k)

theorem relax (m : k ∈ s) (q : ∀ x, V.IsFiniteDegreeSubquotient x A B) (h : V.BoundedAbove A) (h' : V.BoundedAbove B) (o : On F.sitesᶜ A) (o' : On F.sitesᶜ B)
    (e : Q = (s.erase k).inf (g.J · F) ⊓ F.T w) (r : n.vars.BoundedAbove M) (le : B ⊓ Q.pow ι ≤ M) :
    ((g.J k F).pow ι ⊔ A) ⊓ M ⊔ B ⊓ Q.pow ι = ((g.J k F).pow ι ⊔ B) ⊓ M ∧
      ((g.J k F).pow ι ⊔ A) ⊓ M ⊓ (B ⊓ Q.pow ι) = A ⊓ Q.pow ι ⊔ B ⊓ (s.inf (g.J · F) ⊓ F.T w).pow ι ∧ ∀ x,
      n.vars.deg x (((g.J k F).pow ι ⊔ B) ⊓ M) + n.vars.deg x (A ⊓ Q.pow ι ⊔ B ⊓ (s.inf (g.J · F) ⊓ F.T w).pow ι) ≤
        n.vars.deg x (((g.J k F).pow ι ⊔ A) ⊓ M) + n.vars.deg x (B ⊓ Q.pow ι) := by
  have v₀ := vanishing_grid (F := F) good l (empty_subset s)
  have v₁ := vanishing_grid (F := F) good l (singleton_subset_iff.2 m)
  have v₂ := vanishing_grid (F := F) good l (erase_subset k s)
  have v₃ := vanishing_grid (F := F) good l (Subset.refl s)
  have e' : s.inf (g.J · F) ⊓ F.T w = g.J k F ⊓ Q := by rw [e, ← inf_assoc, ← inf_insert (f := (g.J · F)), insert_erase m]
  simp only [inf_empty, top_inf_eq, inf_singleton, card_empty, card_singleton, Nat.cast_zero, Nat.cast_one] at v₀ v₁
  rw [← e, cast_card_erase_of_mem m] at v₂; rw [e'] at v₃ ⊢
  have oj : On F.sites (g.J k F) := F.on_value le_rfl
  have above {A : L.Sub ι} := above_point (A := A) n good l m
  generalize g.J k F = J at *
  have i {A : L.Sub ι} {Q : L.Sub Unit} (o : On F.sitesᶜ A) (q : On F.sites Q) := (On.indep_compl q o).symm
  have t : Q ≤ F.T w := e.le.trans inf_le_right
  have span : J ⊓ F.T w ⊔ Q = F.T w := F.eq_of_le (_root_.sup_le inf_le_right t) <| by
    have := rk_sup_add_inf (J ⊓ F.T w) Q
    rw [inf_assoc, inf_eq_right.2 t] at this
    linarith [congr(F.width * $this), v₀.rk_eq n, v₁.rk_eq n, v₂.rk_eq n, v₃.rk_eq n]
  have a : n.vars.amb.pow ι = V.amb.pow ι ⊓ (F.T w).pow ι := by rw [n.newVars_ambient, inf_comm, Lin.Sub.pow_inf]
  have sup {M} (u : B ⊓ Q.pow ι ≤ M) (v : M ≤ n.vars.amb.pow ι) : (J.pow ι ⊔ A) ⊓ M ⊔ B ⊓ Q.pow ι = (J.pow ι ⊔ B) ⊓ M := by
    have := sup_inf_pow_eq (i o' oj) (i o' v₀.on_sites)
    have b := inf_pow_sup (i o' v₁.on_sites) (i o' v₂.on_sites)
    rw [span] at b; rw [b, Lin.Sub.pow_inf] at this
    rw [inf_comm _ M, inf_sup_assoc_of_le _ u, inf_comm]
    refine le_antisymm (inf_le_inf_right _ (by have := (q 0).3; clear * - this; order)) (le_inf ?_ inf_le_right)
    refine (inf_le_inf_left _ (v.trans (a.le.trans inf_le_right))).trans (this.le.trans ?_)
    clear * -; order
  have M' := (r.subq 0).3
  refine ⟨sup le M', by rw [inf_assoc, inf_eq_right.2 le, corner_eq (i o oj) (i o v₂.on_sites) (q 0).3], fun x => ?_⟩
  have fin {A : L.Sub ι} (h : V.BoundedAbove A) (o : On F.sitesᶜ A) : n.vars.Fin x ((J.pow ι ⊔ A) ⊓ n.vars.amb.pow ι) ∧
      n.vars.deg x (n.vars.amb.pow ι) - n.vars.deg x ((J.pow ι ⊔ A) ⊓ n.vars.amb.pow ι) = g.ε / F.width * (V.deg x (V.amb.pow ι) - V.deg x A) := by
    have o' : On F.sitesᶜ (V.amb.pow ι) := Class.pow _ (On.compl V.on_ambient n.1.symm)
    refine ⟨((above h o).subq x).1, ?_⟩
    rw [a, corner_eq (i o oj) (i o v₀.on_sites) (h.subq 0).3, v₀.deg_eq n v₁ inf_le_right o o' (h.subq x)]; ring
  have u := deg_super (fin h o).1 (Class.inf _ (fin h' o').1 (r.subq x).1)
  have mono := sup_le_sup_left (q 0).3 (J.pow ι)
  rw [inf_assoc (J.pow ι ⊔ B), inf_eq_right.2 M', inf_inf_inf_comm, inf_eq_left.2 mono, inf_eq_right.2 M',
    le_antisymm (_root_.sup_le (inf_le_inf_right _ mono) (inf_le_inf_left _ M'))
      ((sup (le.trans M') le_rfl).ge.trans (sup_le_sup_left (le_inf (inf_le_left.trans le_sup_right) le) _))] at u
  linear_combination u + (fin h o).2 - (fin h' o').2 - v₂.deg_eq n v₃ inf_le_right o o' (q x)

end

theorem relax_all {Y Y' : ℕ → L.Sub ι} (h : ∀ k, V.Regular (Y k) (Y' k)) (f : V.Fits D) (n : f.wide.New F w) (o : ∀ k, On F.sitesᶜ (Y k))
    (o' : ∀ k, On F.sitesᶜ (Y' k)) (good : g.Good) (l : #s * g.ε < w) :
    let X (Y : ℕ → L.Sub ι) := n.vars.amb.pow ι ⊓ s.inf fun k => (g.J k F).pow ι ⊔ V.tr g.y (Grid.list k D) (Y k)
    n.vars.BoundedBelow (X Y) → n.vars.BoundedBelow (X Y') ∧ n.vars.Roch (X Y) (X Y') ((g.ε / F.width) • ∑ k ∈ s, (V.euler (Y' k) - V.euler (Y k))) := by
  intro X b
  have gen := good.general
  have above {A : L.Sub ι} {χ} (h : V.Exact A χ) k : f.wide.BoundedAbove (V.tr g.y (Grid.list k D) A) :=
    f.wide_shift (Grid.offset Z k) ▸ (h.tr (f.list k) gen).boundedAbove
  have off {A : L.Sub ι} {χ} (h : V.Exact A χ) (o : On F.sitesᶜ A) k := (f.list k).on_tr gen (moving_of_subsheaf h.sh) n.1.subset_compl_right o
  have all (t : Finset ℕ) {u} (i : u ⊆ s) := above_grid n good l (A := fun k => V.tr g.y (Grid.list k D) (t.piecewise Y' Y k))
    (fun k => by unfold piecewise; split; exacts [above (h k).right k, above (h k).left k])
    (fun k => by unfold piecewise; split; exacts [off (h k).right (o' k) k, off (h k).left (o k) k]) i
  suffices ∀ t ⊆ s, n.vars.BoundedBelow (X (t.piecewise Y' Y)) ∧
      n.vars.Roch (X Y) (X (t.piecewise Y' Y)) ((g.ε / F.width) • ∑ k ∈ t, (V.euler (Y' k) - V.euler (Y k))) by
    rw [show X Y' = X (s.piecewise Y' Y) from congrArg (_ ⊓ ·) (inf_congr rfl fun k m => by simp [m])]; exact this s le_rfl
  intro t
  induction t using Finset.induction with
  | empty =>
    have a := b.bounded (by simpa using all ∅ le_rfl)
    exact fun _ => by simpa using ⟨b, le_rfl, a, a, fun _ _ _ p => .of_forall (by simp [p.le])⟩
  | insert k t nm ih =>
    intro u
    obtain ⟨m, u⟩ := insert_subset_iff.1 u
    obtain ⟨b, r⟩ := ih u
    have e Y : X Y = ((g.J k F).pow ι ⊔ V.tr g.y (Grid.list k D) (Y k)) ⊓
        (n.vars.amb.pow ι ⊓ (s.erase k).inf fun k => (g.J k F).pow ι ⊔ V.tr g.y (Grid.list k D) (Y k)) := by
      conv_lhs => simp only [X]; rw [← insert_erase m, inf_insert, inf_left_comm]
    have p := above (h k).left k
    have p' := above (h k).right k
    obtain ⟨sup, inf, deg⟩ := relax n good l m (fun x => ⟨(p.subq x).1, (p'.subq x).1,
      PHom.mono _ (moving_of_subsheaf (h k).left.sh) (moving_of_subsheaf (h k).right.sh) (h k).le, (p'.subq x).3⟩) p p' (off (h k).left (o k) k) (off (h k).right (o' k) k) rfl
      (all t (erase_subset k s)) (le_inf (by rw [n.newVars_ambient, inf_comm (F.T w), Lin.Sub.pow_inf (Q := amb _)]; exact inf_le_inf (p'.subq 0).3 (pow_mono inf_le_right))
        (Finset.le_inf fun j m => inf_le_right.trans (le_sup_of_le_left (pow_mono (inf_le_left.trans (inf_le m))))))
    have e₁ := e (t.piecewise Y' Y)
    have e₂ := e ((insert k t).piecewise Y' Y)
    rw [piecewise_eq_of_notMem _ _ _ nm] at e₁
    rw [piecewise_insert_self, inf_congr rfl fun j m => by rw [piecewise_insert_of_ne _ _ _ (ne_of_mem_erase m)]] at e₂
    rw [← e₁] at sup inf deg; rw [← e₂] at sup deg
    have n' : (f.list k).wide.New F w := ⟨n.1, n.2, n.3, n.4⟩
    obtain ⟨χ, i, j⟩ := exact_corner (h k) (f.list k) n' (o k) (o' k) gen (vanishing_grid good l (erase_subset k s))
      (vanishing_grid good l le_rfl) (inf_le_inf_right _ (inf_mono (erase_subset k s)))
    have v {V V' : Vars c} (n : V.New F w) (n' : V'.New F w) (e : V = V') : n.vars = n'.vars := by subst e; rfl
    rw [v n' n (f.wide_shift (Grid.offset Z k))] at i j
    rw [← inf] at i deg; rw [← sup] at deg ⊢
    refine ⟨b.sup j.boundedBelow, (congrArg _ ?_).mp
      (r.sup_exact b i j (sup ▸ all (insert k t) le_rfl) fun x => (deg x).antisymm (deg_super (b.fin x) (j.fin x)))⟩
    rw [sum_insert nm, cast_card_erase_of_mem m]; module

end Regular

theorem Vars.Regular.roch_grid {Y Y' : ℕ → L.Sub ι} (h : ∀ k, V.Regular (Y k) (Y' k)) {D F w} (f : V.Fits D) (n : f.wide.New F w) (o : ∀ k, On F.sitesᶜ (Y k))
    (o' : ∀ k, On F.sitesᶜ (Y' k)) {g : Grid c} (good : g.Good) {s : Finset ℕ} (l : #s * g.ε < w) :
    n.vars.Roch (n.vars.amb.pow ι ⊓ s.inf fun k => (g.J k F).pow ι ⊔ V.tr g.y (Grid.list k D) (Y k))
      (n.vars.amb.pow ι ⊓ s.inf fun k => (g.J k F).pow ι ⊔ V.tr g.y (Grid.list k D) (Y' k))
      ((g.ε / F.width) • ∑ k ∈ s, (V.euler (Y' k) - V.euler (Y k))) := by
  refine (relax_all h f n o o' good l (relax_all (fun k => (h k).bot_left) f n (fun _ => Class.bot _) o good l ?_).1).2
  have v := vanishing_grid (F := F) good l le_rfl
  obtain ⟨χ, -, e⟩ := (f.wide.isRegularSubobject_ambient.regular (ι := ι)).between n (Class.bot _) (Class.pow _ (On.compl (on_ambient _) n.1.symm)) v v le_rfl
  refine (congrArg _ ?_).mp e.boundedBelow
  simp only [PHom.map_bot, sup_bot_eq, n.newVars_ambient, Lin.Sub.pow_inf, pow_finsetInf]; ac_rfl

end GaussianFoundations.Points.Construction
