import Gln.GaussianModel.RationalPoints.Construction.Reading.ReadingHeight
import Gln.GaussianModel.RationalPoints.Construction.Reading.SplitFlagLabel
import Gln.GaussianModel.RationalPoints.Construction.Reading.HermitianPolarization
import Gln.GaussianModel.RationalPoints.Isotropic.Labels

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub MeasureTheory Galois Topology
open Filter hiding mem_bot mem_top mem_map mem_comap mem_sup map comap pi ker
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {k : Type} [Field k] [Ground k] {ι κ σ τ E U X : Type} [Finite ι] [Finite κ] [Fintype σ] [Fintype τ] [Variety k X]
  [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] [AddCommGroup U] [Module ℝ U] [ShiftRightModule S U] {K : Lin} [Ranked K] [Module k K.M] [Linear k K]

namespace FlatSheafReading
open Set Herm ComplexConjugate
variable {W : FlatSheaf k (Fin 2 → E) K} {y : FlatSheafReading σ W} {H : ℕ+} {a : σ → GaussianInt} {u : E} {G : K.Sub Unit} {g g' : Label K (Matrix σ σ ℂ)}
  {T : Type} [MeasurableSpace T] {w : Label K T} {B : Set T}

variable (y) in
theorem closed_invariant : IsClosed {G | y.Invariant G} := by
  have : {G | y.Invariant G} = (⋂ x, {G | W.Neutral x G}) ∩ ⋂ (H) (j), {G | rk ((y.div H).lines j ⊓ G.pow _) = rk G} :=
    Set.ext fun _ => by simp only [mem_inter_iff, mem_iInter]; exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  exact this ▸ (isClosed_iInter fun _ => W.closed_neutral _).inter (isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_rk)

variable [Uncountable k]

variable (y) in
theorem isLat : Flag.IsLat y.Invariant := ⟨.bot, .top, .inf, .sup⟩

theorem scale_of_label {η : Label K ℝ} (p : ∀ B, y.Invariant (η B)) (h : ∀ s, W.IsStep (Pi.single 0 u) (y.point H 0 a pencil) s (η (Iic s))) :
    Scale y.Invariant (y.eta H a · u) fun s => η (Iic s) := by
  refine ⟨y.isLat, Invariant.eta_modular, Invariant.eta_mono, fun _ => p _, fun _ _ l => η.mono (by simp) (by gcongr), fun {s} l => ?_, Scale.tendsto_right η,
    Scale.tendsto_top η, fun {t s N} _ n l l' => ⟨?_, ?_⟩⟩
  · have := (W.le_h1 (W.isBundleQuotientAlong_bot (p _).fin_inf) (Class.bot _) le_rfl bot_le s).trans (h s).1.le
    simp only [(p _).ht_pencil, (p _).rk_pencil, W.ht_bot, rk_bot, Pi.single_eq_same] at this
    exact rk_eq_zero.1 (by nlinarith [y.eta_nonneg (H := H) (a := a) (G := η (Iic s)) (u := u), rk_nonneg (η (Iic s))])
  · have := (W.le_h0 ⟨(p _).fin_inf, y.fin_point, inf_le_left⟩ n.fin_inf (inf_le_inf_left _ (pow_mono l)) inf_le_left t).trans (h t).3.le
    simp only [(p _).ht_pencil, (p _).rk_pencil, n.ht_pencil, n.rk_pencil, Pi.single_eq_same] at this; linarith
  · have c := n.inf (p (Iic t)ᶜ)
    have i := η.isCompl (measurableSet_Iic (a := t))
    have q : W.IsBundleQuotientAlong (Pi.single 0 u) (y.point H 0 a pencil ⊓ _) _ := ⟨c.fin_inf, Class.pow _ (c.fin _), inf_le_right⟩
    have z := (W.h0_inf_le ⟨(p _).fin_inf, Class.pow _ ((p _).fin _), inf_le_right⟩ q.2 _).trans (h s).2.le
    rw [inf_assoc, inf_of_le_right (pow_mono (κ := Fin 2) (inf_le_left.trans l'))] at z
    replace z := (W.le_h0 q q.2 q.3 le_rfl _).trans z
    have e := (p (Iic t)).eta_modular (H := H) (a := a) (u := u) c
    have r := congr(s * $(rk_sup_add_inf (η (Iic t)) (N ⊓ η (Iic t)ᶜ)))
    rw [(i.1.mono_right inf_le_right).eq_bot, show η (Iic t) ⊔ N ⊓ η (Iic t)ᶜ = N by rw [inf_comm, ← sup_inf_assoc_of_le _ l, i.sup_eq_top, top_inf_eq]] at e r
    rw [c.ht_pencil, c.rk_pencil, W.ht_of_neutral (Class.pow _ (c.1 _))] at z
    simp [-mul_eq_mul_left_iff] at z e r; linarith

theorem eta_eq_integral {f : T → ℝ} (p : ∀ B, y.Invariant (w B)) (m : Measurable f) (h : Scale y.Invariant (y.eta H a · u) fun s => w (f ⁻¹' Iic s)) :
    0 ≤ᵐ[w.law] f ∧ Integrable f w.law ∧ ∀ B, MeasurableSet B → y.eta H a (w B) u = ∫ t in B, f t ∂w.law := by
  refine h.integral_eq (by simp) (fun N n C l => ?_) p m fun _ => rfl
  have c : Continuous fun G : K.Sub Unit => y.point H 0 a pencil ⊓ (N ⊓ G).pow _ := by fun_prop
  simpa [n.ht_pencil] using (W.fin_of_tendsto (x := fun _ => u) ((c.tendsto _).comp h.top) tendsto_const_nhds
    (.of_forall fun t => ⟨(n.inf (p _)).fin_inf, (n.inf (p _)).ht_pencil.trans_le (l t)⟩)).2

theorem Invariant.degree_eq (h : y.Invariant G) {m : Matrix σ σ ℂ} (e : ∀ a, y.eta 1 a G u = rowHeight a m) (ξ : Fin 2 → ℝ) (N : Herm (Fin 2 × σ)) :
    h.degree H (ξ · • u) N = (∑ j, ∑ l, ξ j.1 * ξ l.1 * (N j l : ℂ) * m j.2 l.2).re / (H : ℝ) ^ 2 := by
  let d : Herm (Fin 2 × σ) →+ ℝ := .mk' (fun N => (∑ j, ∑ l, ξ j.1 * ξ l.1 * (N j l : ℂ) * m j.2 l.2).re / (H : ℝ) ^ 2)
    (by simp [mul_add, add_mul, Finset.sum_add_distrib, add_div, -Complex.re_sum])
  refine DFunLike.congr_fun (Herm.hom_ext (g := d) fun c => ?_) N
  obtain ⟨a, b, rfl⟩ : ∃ a b, c = onAxis 0 a + onAxis 1 b := ⟨fun j => c (0, j), fun j => c (1, j), by simp [funext_iff, onAxis]⟩
  obtain ⟨F, f⟩ : ∃ F : Form _, ∀ x, F x = h.degree H x (square (onAxis 0 a + onAxis 1 b)) :=
    ⟨_, fun x => (W.form_eq ((h.exact H x).fin.mem _)).trans (h.degree_square _).symm⟩
  have n {x i} (z : x i = 0) a := h.degree_null (H := H) (x := x) (y.point_apply .pencil ▸ y.neutral_point (a := a) z)
  have p : F ![u, 0] = y.eta H a G u := by rw [f, n rfl, h.degree_onAxis]; rfl
  have q : F ![0, u] = y.eta H b G u := by rw [f, add_comm (onAxis 0 a), n rfl, h.degree_onAxis]; rfl
  have r : F (![u, 0] + ![0, u]) = y.eta H (a + b) G u := by
    rw [f, ← h.degree_null (y.neutral_diag (a := b) (by simp)), add_add_sub_cancel, ← map_add, h.degree_onAxis]; simp
  have s : F (ξ · • u) = ξ 0 * (ξ 0 - ξ 1) * F ![u, 0] + ξ 1 * (ξ 1 - ξ 0) * F ![0, u] + ξ 0 * ξ 1 * F (![u, 0] + ![0, u]) := by
    rw [show (ξ · • u) = ξ 0 • ![u, 0] + ξ 1 • ![0, u] by simp [funext_iff]]
    simp only [Form.apply_add, Form.apply_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring
  have t a : y.eta H a G u = rowHeight a m / (H : ℝ) ^ 2 := by rw [← e, h.eta_one H]; field
  simp only [← f, s, p, q, r, t, ← mul_div_assoc, ← add_div, d, AddMonoidHom.mk'_apply, rowHeight, ← Complex.re_ofReal_mul, ← Complex.add_re,
    Fintype.sum_prod_type_right, Fin.sum_univ_two, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr! 4; simp [onAxis]; ring

namespace Labelled
section
variable (h : y.Labelled u g)
include h

theorem invariant_map {f : _ → T} {c} (B) : y.Invariant (g.map f c B) := by
  by_cases m : MeasurableSet B
  exacts [g.map_apply m ▸ h.invariant _, (g.map f c).junk m ▸ .bot]

theorem scale (a) : Scale y.Invariant (y.eta 1 a · u) fun s => g.map (rowHeight a) (by fun_prop) (Iic s) :=
  scale_of_label h.invariant_map fun s => by simpa [preimage] using h.step 1 0 a s

theorem integrable (j l) : Integrable (· j l) g.law := by
  classical
  exact (integral_polar (fun a => (eta_eq_integral h.invariant (measurable_rowHeight a) (by simpa using h.scale a)).2.1) j l).1.congr
    (h.posSemidef.mono fun m p => by simp only [polar_rowHeight p.1])

theorem unique [Complete K] (h' : y.Labelled u g') : g = g' := ext_rows (h.2.mono fun _ p => p.1) (h'.2.mono fun _ p => p.1) fun a =>
  (h.scale a).label_unique h.invariant_map h'.invariant_map (fun _ => rfl) (congrFun ((h'.scale a).unique (h.scale a)))

end

section
variable {f : T → Matrix σ σ ℂ} {c} (h : y.Labelled u (w.map f c)) (p : ∀ B, y.Invariant (w B)) (b : MeasurableSet B)
include h

theorem integrable_comp (j l) : Integrable (f · j l) w.law := (h.integrable j l).comp_measurable c

private theorem integral_eq (e : τ → σ) (r : τ → τ → ℂ) :
    ∫ t in B, (∑ j, ∑ l, r j l * f t (e j) (e l)).re ∂w.law = (∑ j, ∑ l, r j l * ∫ t in B, f t (e j) (e l) ∂w.law).re := by
  have i j l := (h.integrable_comp (e j) (e l)).restrict (s := B)
  rw [← integral_form i]; exact integral_re (𝕜 := ℂ) (by fun_prop)

include p b

theorem eta_eq (a) : y.eta 1 a (w B) u = rowHeight a (.of fun j l => ∫ t in B, f t j l ∂w.law) :=
  ((eta_eq_integral p ((measurable_rowHeight a).comp c) (by simpa [Function.comp_def] using h.scale a)).2.2 B b).trans (h.integral_eq id _)

theorem deg_eq_of_map {V : QuotientVectorBundle (Fin 2 × σ → M k)} {n : ℕ} {N : Herm (Fin 2 × σ)} (e : V.cls = n * Vect.L k N) (H) (ξ : Fin 2 → ℝ) :
    W.ht (ξ · • u) (y.div H V.bot ⊓ (w B).pow _) - W.ht (ξ · • u) (y.div H V.top ⊓ (w B).pow _) =
      n * (∫ t in B, (∑ j, ∑ l, ξ j.1 * ξ l.1 * (N j l : ℂ) * f t j.2 l.2).re ∂w.law) / (H : ℝ) ^ 2 := by
  rw [h.integral_eq, mul_div_assoc]
  exact (((p B).exact H _).degree_eq ((p B).1 _) e).trans (congrArg _ ((p B).degree_eq (h.eta_eq p b) ξ N))

end

variable (h : y.Labelled u g)
include h

theorem deg_eq {B} (b : MeasurableSet B) {V : QuotientVectorBundle (Fin 2 × σ → M k)} {n : ℕ} {N : Herm (Fin 2 × σ)} (e : V.cls = n * Vect.L k N) (H) (ξ : Fin 2 → ℝ) :
    W.ht (ξ · • u) (y.div H V.bot ⊓ (g B).pow _) - W.ht (ξ · • u) (y.div H V.top ⊓ (g B).pow _) =
      n * (∫ m in B, (∑ j, ∑ l, ξ j.1 * ξ l.1 * (N j l : ℂ) * m j.2 l.2).re ∂g.law) / (H : ℝ) ^ 2 :=
  deg_eq_of_map (f := fun m => m) (c := measurable_id) (by rwa [g.map_id]) h.invariant b e H ξ

theorem eta_top [DecidableEq σ] (j) : y.eta 1 (Pi.single j 1) ⊤ u = ∫ m, (m j j).re ∂g.law := by
  simpa using (eta_eq_integral h.invariant (measurable_rowHeight (Pi.single j 1)) (by simpa using h.scale _)).2.2 _ .univ

theorem exists_pairing [Complete K] [DecidableEq σ] (j l : σ) {v : Label K Prop} (p : ∀ B, y.Invariant (v B)) (com : v.Commute g) :
    let ht x a := W.ht x (y.point 1 0 a line ⊓ (v {p | p}).pow _)
    ∃ β₁ β₂ : Form (Fin 2 → E), (∀ x (c : GaussianInt), ht x (Pi.single j 1 + Pi.single l c) =
        ht x (Pi.single j 1) + c.norm * ht x (Pi.single l 1) + 4 * ((c : ℂ) * (β₁ x + β₂ x * .I)).re) ∧
      (∀ x, ht x (Pi.single j 1) = 0 ∨ ht x (Pi.single l 1) = 0 → β₁ x = 0 ∧ β₂ x = 0) ∧
      β₁ (Pi.single 0 u) + β₂ (Pi.single 0 u) * .I = ∫ t, t ∂(Isotropic.entry g j l).lawOn (v {p | p}) := by
  let q a := Form.comap (.proj (M := fun _ : Fin 2 => E) 0) (y.eta 1 a (v {p | p}))
  let β c := (2⁻¹ : ℝ) • (q (Pi.single j 1 + Pi.single l c) - q (Pi.single j 1) - q (Pi.single l 1))
  have s (c : GaussianInt) : (Pi.single l c : σ → _) = c • Pi.single l 1 := by simp [← Pi.single_smul']
  simp only [(p _).ht_line]
  refine ⟨β 1, -β ⟨0, 1⟩, fun x c => ?_, fun x => ?_, ?_⟩
  · obtain ⟨d, e⟩ := (p {p | p}).exists_hom 1 (x 0)
    have r (a b : σ → GaussianInt) : square (a + c • b) = square a + c.norm • square b + c.re • (square (a + b) - square a - square b) +
        c.im • (square (a + (⟨0, 1⟩ : GaussianInt) • b) - square a - square b) := Herm.ext' fun _ _ => by
      ext <;> simp [Zsqrtd.norm] <;> ring
    have := congrArg d (r (Pi.single j 1) (Pi.single l 1))
    simp [← s, β, q, e] at this ⊢; linarith
  · obtain ⟨d, e⟩ := (p {p | p}).exists_hom 1 (x 0)
    have n := @square_add_null _ _ d fun a => e a ▸ y.eta_nonneg
    have key (c : GaussianInt) (o : c.norm = 1) (z : d (square (Pi.single j 1)) = 0 ∨ d (square (Pi.single l 1)) = 0) : β c x = 0 := by
      have r : square (Pi.single l c) = square (Pi.single l 1) := by rw [s, sq_smul, o, one_smul]
      obtain z | z := z
      · simp [β, q, e, add_comm (Pi.single j 1 : σ → GaussianInt), n z, z, r]
      · simp [β, q, e, n (r ▸ z), z]
    exact fun z => ⟨key 1 rfl (by simpa [e] using z), neg_eq_zero.2 (key _ rfl (by simpa [e] using z))⟩
  have : StandardBorelSpace (Matrix σ σ ℂ) := inferInstanceAs (StandardBorelSpace (σ → σ → ℂ))
  obtain ⟨w, rfl, rfl⟩ := com.exists_pair
  have all := w.induction₂ w generateFrom_prod.symm (fun a _ => y.Invariant a) (y.closed_invariant.preimage continuous_fst) .bot .top .sup .inf <| by
    rintro _ ⟨V, (m : MeasurableSet V), V', (n : MeasurableSet V'), rfl⟩
    have a {V : Set Prop} (m : MeasurableSet V) : y.Invariant (w (Prod.fst ⁻¹' V)) := w.map_apply m ▸ p V
    have b {V : Set (Matrix σ σ ℂ)} (m : MeasurableSet V) : y.Invariant (w (Prod.snd ⁻¹' V)) := w.map_apply m ▸ h.invariant V
    dsimp only; rw [Set.prod_eq, compl_inter, w.inter (measurable_fst m) (measurable_snd n), w.union (measurable_fst m).compl (measurable_snd n).compl]
    exact ⟨(a m).inf (b n), (a m.compl).sup (b n.compl)⟩
  have herm : Matrix.IsHermitian (.of fun j l => ∫ t in Prod.fst ⁻¹' {p | p}, t.2 j l ∂w.law) := .ext fun j l =>
    integral_conj.symm.trans (integral_congr_ae (ae_restrict_of_ae ((Label.ae_of_map rfl h.2).mono fun _ p => p.1.apply j l)))
  have r : MeasurableSet {p : Prop | p} := trivial
  simp only [β, q, Isotropic.entry, Label.map_map, w.map_apply r, w.lawOn_map (measurable_fst r), Form.neg_apply, Form.smul_apply, Form.sub_apply, Form.comap_apply,
    ShiftEquivariantMap.proj_apply, Pi.single_eq_same, h.eta_eq all (measurable_fst r), rowHeight_pair herm, rowHeight_single]
  rw [integral_map (f := fun t => t) (h.integrable_comp j l).restrict.aemeasurable aestronglyMeasurable_id]
  apply Complex.ext <;> simp [GaussianInt.toComplex_def'] <;> ring

end Labelled
end FlatSheafReading
end GaussianFoundations.Points.Construction
