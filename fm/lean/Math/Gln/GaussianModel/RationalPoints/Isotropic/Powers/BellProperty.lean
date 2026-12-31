import Gln.GaussianModel.RationalPoints.Isotropic.Powers.SiteLabels
import Gln.GaussianModel.RationalPoints.Isotropic.Powers.Polarisation
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.Defs

noncomputable section
namespace GaussianFoundations.Points.Isotropic
open Lin.Sub Filter Topology Galois Construction Construction.Flat MeasureTheory Equiv
open Function (Bijective Injective injective_of_subsingleton curry uncurry)
variable {Z : Flow} {k : Type} [Field k] [Ground k] {ι α β E : Type} [Finite ι] [Fintype α] [Fintype β] [AddCommGroup E] [Module ℝ E] {L L' : Lin} [World L]
  [World L'] [Sheaves L] [Places L] [Module k L.M] [Scalars k L] {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] [c.Equipped k]
  [ShiftRightModule c.spectrum E] [FiniteDimensional ℝ E] {I : Type} {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {W : Stages c (Fin 2 → E) I} {u : E}
  (Λ : CopyLimit 𝒰 L L') [Uncountable k] {S : Source k 𝒰 W u} {e : c.spectrum.N} {ρ : ℝ}
open scoped ComplexOrder

theorem piece_copy_one (P : Piece c E) : P.copy 1 = P := by
  have q := Product.copy_moved P.vars 1
  have a : P.vars = Product.moved P.vars 1 := Vars.ext (by simp [q.axes]) fun F m => by simpa using (q.w_eq m).symm
  have b : Product.relabel 1 P.probe = P.probe := ShiftEquivariantMap.ext fun _ => funext fun _ => by simp
  simp [Piece.copy, ← a, b]

theorem Source.Reads.mean {P : W.Power Unit k 𝒰} (R : S.Reads P) : ∫ m, m () () ∂(R.g.law) = (∫ m, (m () ()).re ∂S.g.law : ℝ) := by
  have : R.g.map id = _ := Keeps.label (π := Pi.evalAddMonoidHom _ ()) ((S.keeps_factor P ()).comap _) R.labelled S.labelled (R.factor ())
  rw [← integral_complex_ofReal, show R.g.law = S.g.law by simpa using congr(($this).law)]
  exact integral_congr_ae (S.labelled.posSemidef.mono fun m h => (h.1.coe_re_apply_self ()).symm)

section
variable {K K' : Lin} [Ranked K] [Module k K.M] [Linear k K] [Ranked K'] [Module k K'.M] [Linear k K'] {F : FlatSheaf k (Fin 2 → E) K} {y : FlatSheafReading α F}

theorem rows_line (A : Matrix β α GaussianInt) (H i j) :
    ((y.rows A).div H fun p => line (p (i, j))) = y.div H fun p => line (M.row (A j) fun l => p (i, l)) := by
  show ((y.rows A).div H).lines (i, j) = _
  rw [FlatSheafReading.rows, Divisible.map_div, LPoint.map_lines]; rfl

theorem invariant_rows {G} (h : y.Invariant G) (A : Matrix β α GaussianInt) : (y.rows A).Invariant G := ⟨h.1, fun H j =>
  congr(rk ($(rows_line (y := y) A H j.1 j.2) ⊓ _)).trans <|
    rk_line_eq ((y.div H).restrict (h.2 H)) fun p => M.row (A j.2) fun l => p (j.1, l)⟩

end

theorem lintegral_sq {T : Type} [MeasurableSpace T] {μ : Measure T} {N : T → Matrix (Fin 2) (Fin 2) ℂ} {C} (m : Measurable N) (i : Integrable (N · 0 0) μ)
    (h : ∀ᵐ t ∂μ, (N t).PosSemidef ∧ (N t 1 1).re ≤ C) : ∫⁻ t, .ofReal (‖N t 0 1‖ ^ 2) ∂μ = .ofReal (∫ t, ‖N t 0 1‖ ^ 2 ∂μ) := by
  refine (ofReal_integral_eq_lintegral_ofReal ((i.re.mul_const C).mono' (((measurable_entry ..).comp m).norm.pow_const 2).aestronglyMeasurable
    (h.mono fun t ⟨p, l⟩ => ?_)) (.of_forall fun _ => by simp)).symm
  have := p.det_nonneg.1
  rw [Matrix.det_fin_two, ← p.1.apply 1 0, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
    ← p.diag_nonneg.2] at this
  exact le_trans (by simpa using this) (mul_le_mul_of_nonneg_left l (p.diag_nonneg (i := 0)).1)

variable (bell : S.limit.Spreads S.y e u ρ) (unit : Probe.mul u e = u)
include bell unit

theorem Source.spreads_pair {n} (P : W.Power (Fin (n + 1)) k 𝒰) (Q : W.Power (Fin n) k 𝒰) (one : P.g 0 = 1) (q : Q.g = fun a => P.g (Fin.succEmb n a))
    {y : FlatSheafReading Unit (Q.sheaf.comap (swap (S := c.spectrum) _ E))} {g} {b : Label Q.lin Prop} (l : y.Labelled (fun _ => u) g) (i : ∀ B, y.Invariant (b B))
    {z : FlatSheafReading (Fin 2) (P.sheaf.comap (swap (S := c.spectrum) _ E))} {J : Label P.lin (Matrix (Fin 2) (Fin 2) ℂ × Prop)} :
    z.Extends S.y (P.factor S.limit 0) (fun _ => 0) → z.Extends y (Q.emb P (Fin.succEmb n)) (fun _ => 1) → z.Labelled (fun _ => u) (J.map Prod.fst) →
      J.map Prod.snd = b.image (Q.emb P (Fin.succEmb n)) → (∃ C, ∀ᵐ m ∂J.law, m.2 → (m.1 1 1).re ≤ C) →
        ∫ m in {m | m.2}, ‖m.1 0 1‖ ^ 2 ∂J.law = ρ * ∫ m in {m | m.2}, (m.1 1 1).re ∂J.law := by
  have f := Q.factors_emb P (Fin.succEmb n) (h := 1) fun _ _ _ => by rw [q]; rfl
  obtain ⟨_, cp, size, K, Γ, F, G⟩ := Q
  dsimp only at q; subst q
  let p := Stages.piSplit _ P.copies 0 (Fin.succEmb _) ⟨.sumElim (injective_of_subsingleton _) (Fin.succ_injective _) fun _ b => b.succ_ne_zero.symm,
    Fin.cases ⟨.inl (), rfl⟩ fun b => ⟨.inr b, rfl⟩⟩
  let p' : P.copies.stages.Prod W cp.stages (.proj 0) (Product.select (c := c) _ (Fin.succEmb n)) :=
    ⟨fun _ j => j 0, p.snd, p.bijective, by simpa [one] using p.disjoint, by simpa [one] using p.left, p.right,
      fun n j => by
        convert p.piece n j using 1; exact ((congrArg (W n (j 0)).copy one).trans (piece_copy_one _)).symm, p.weight⟩
  have plain : p'.Plain := fun t j => by
    show Finset.univ.inf (fun a => perm (P.g a) (W t (j a)).hi) = (W t (j 0)).hi ⊓ Finset.univ.inf fun a : Fin n => perm (P.g a.succ) (W t (j a.succ)).hi
    rw [Fin.univ_succ, Finset.inf_cons, Finset.inf_map, one, perm_one]; rfl
  exact bell p' plain (S.flat.flattens_copies (by simp) cp) P.gives G (one ▸ P.factors_factor S.limit 0) f (s := swap (S := c.spectrum) _ E)
    (s₂ := swap (S := c.spectrum) _ E) (.proj 0) (Product.select (c := c) E Fin.succ) (fun x => ⟨Function.swap x, rfl⟩) (fun _ _ => rfl) (fun _ => rfl)
    (u := fun _ => u) rfl (funext fun _ => unit) l i (z := z) (J := J)

theorem Source.Reads.spreads {n} {P₀ : W.Power (Fin (n + 2)) k 𝒰} (R₀ : S.Reads P₀) (a : Fin (n + 1) → GaussianInt) {B C} (m : MeasurableSet B)
    (b : ∀ m ∈ B, rowHeight a m ≤ C) : ∫⁻ A in {A | A.submatrix Fin.succ Fin.succ ∈ B}, .ofReal (‖∑ l, (a l : ℂ) * A 0 l.succ‖ ^ 2) ∂(R₀.g.law) =
      .ofReal (ρ * ∫ A in {A | A.submatrix Fin.succ Fin.succ ∈ B}, rowHeight a (A.submatrix Fin.succ Fin.succ) ∂(R₀.g.law)) := by
  obtain ⟨P, one⟩ := S.flat.exists_power k (g := fun a => (P₀.g 0)⁻¹ * P₀.g a) (by simp) S.swaps fun _ _ n => by
    simpa only [Perm.coe_mul, Set.image_comp, Set.disjoint_image_iff (Equiv.injective _)] using P₀.copies n
  obtain ⟨R⟩ := S.nonempty_reads P
  rw [show R₀.g.law = R.g.law from congr(($(R₀.label R (.refl _))).law).symm.trans Measure.map_id]
  obtain ⟨Q, q⟩ := S.flat.exists_power k (by simp) S.swaps (P.copies_comp (Fin.succEmb _))
  obtain ⟨R₂⟩ := S.nonempty_reads Q
  let A : Matrix (Fin 2) (Fin (n + 2)) GaussianInt := .of ![Fin.cons 1 0, Fin.cons 0 a]
  obtain ⟨N, mN, l, eN⟩ : ∃ N mN, (R.y.rows A).Labelled (fun _ => u) (R.g.map N mN) ∧
      ∀ M, N M 0 0 = M 0 0 ∧ N M 0 1 = ∑ l, (a l : ℂ) * M 0 l.succ ∧ (N M 1 1).re = rowHeight a (M.submatrix Fin.succ Fin.succ) :=
    let ⟨m, l⟩ := R.labelled.rows A; ⟨_, m, l, by simp [A, Fin.sum_univ_succ (n := n + 1), rowHeight]⟩
  obtain ⟨_, l₂⟩ := R₂.labelled.rows (.of fun _ : Unit => a)
  have mB : Measurable fun M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ => M.submatrix Fin.succ Fin.succ ∈ B := m.mem.comp (measurable_submatrix ..)
  have mS : MeasurableSet {m : Matrix (Fin 2) (Fin 2) ℂ × Prop | m.2} := measurable_snd.setOf
  have := Source.spreads_pair bell unit P Q (by simp [one]) q (b := R₂.g.map (· ∈ B) m.mem) l₂ (fun V => invariant_rows (R₂.labelled.invariant_map V) _)
    (z := R.y.rows A) (J := R.g.map _ (mN.prodMk mB)) (fun H i j => by rw [rows_line, ← R.factor 0 H i j]; simp [A, M.row, Fin.sum_univ_succ (n := n + 1)])
    (fun H i j => by rw [rows_line, rows_line, ← (R₂.extend R _).apply H (Subbundle.line.comp _)]; simp [A, M.row, Fin.sum_univ_succ (n := n + 1)])
    (by rwa [Label.map_map]) (by rw [Label.image_map, ← R₂.label R, Label.map_map, Label.map_map]; rfl)
    ⟨C, (ae_map_iff (mN.prodMk mB).aemeasurable (measurable_snd.imp (by fun_prop)).setOf).2 (.of_forall fun M h => (eN M).2.2.trans_le (b _ h))⟩
  rw [Label.law_map, setIntegral_map mS (Measurable.aestronglyMeasurable (by fun_prop)) (mN.prodMk mB).aemeasurable,
    setIntegral_map mS (Measurable.aestronglyMeasurable (by fun_prop)) (mN.prodMk mB).aemeasurable] at this
  simpa only [eN, Set.preimage_ofPred_eq] using (lintegral_sq mN (by simp only [eN]; exact (R.labelled.integrable 0 0).integrableOn)
    ((ae_restrict_of_ae (Label.ae_of_map rfl l.posSemidef)).and (ae_restrict_of_forall_mem mB.setOf fun M h => (eN M).2.2.trans_le (b _ h)))).trans
      (congrArg _ this)

theorem Joins.spread {T : Setting 𝒰 W u} {g} (h : Joins Λ S T g) {D} {d : ℕ} (mean : ∫ m, (m () ()).re ∂S.g.law = D) (p : 0 < D) (p' : 0 < d) (r : ρ = D / d) :
    Spread g.law D d := by
  have law {α : Type} [Fintype α] {e : α → Slot} (A : At S T e) : A.R.g.law = g.law.map (·.submatrix e e) := (A.sends Λ).law.symm.trans congr(($(h.list A)).law).symm
  refine .of_rows p p' (fun {n} e i => ?_) (fun o => ?_) (fun a b => ?_) fun e o i n a B C m b => ?_
  · cases n
    · exact .of_forall fun A => Subsingleton.elim 0 (A.submatrix e e) ▸ .zero
    have A := someAt S T i
    exact ae_of_ae_map (measurable_submatrix e e).aemeasurable (law A ▸ A.R.labelled.posSemidef)
  · have A := someAt S T (injective_of_subsingleton fun _ : Unit => o)
    rw [← mean, ← A.R.mean, law A, integral_map (by fun_prop) (measurable_entry ..).aestronglyMeasurable]; rfl
  · obtain ⟨A⟩ := exists_at_finset S T {a, b} (a := a) (by simp)
    exact (law A ▸ A.R.labelled.integrable ⟨a, by simp⟩ ⟨b, by simp⟩).comp_measurable (measurable_submatrix ..)
  have A := someAt S T (Fin.cons_injective_iff.2 ⟨n, i⟩)
  have := A.R.spreads bell unit a m b
  have m : MeasurableSet {A : Matrix (Fin _) (Fin _) ℂ | A.submatrix Fin.succ Fin.succ ∈ B} := measurable_submatrix _ _ m
  rwa [law A, setLIntegral_map m (by fun_prop) (by fun_prop), setIntegral_map m (Measurable.aestronglyMeasurable (by fun_prop)) (by fun_prop), r] at this

end GaussianFoundations.Points.Isotropic
