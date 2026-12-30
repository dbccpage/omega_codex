import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.PairOfReadings
import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.FinitelyManyClasses

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub MeasureTheory Galois Poincare
variable {Z : Flow} {S : Zeros.Spectrum Z} {k : Type} [Field k] [Ground k] [Uncountable k] {ι κ E E₁ E₂ : Type} [Finite ι] [Finite κ]
  [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] [AddCommGroup E₁] [Module ℝ E₁] [ShiftRightModule S E₁] [AddCommGroup E₂] [Module ℝ E₂] [ShiftRightModule S E₂]
  {K K₁ K₂ K' K₁' : Lin} [Ranked K] [Complete K] [Module k K.M] [Linear k K] [Ranked K₁] [Module k K₁.M] [Linear k K₁] [Ranked K₂] [Module k K₂.M] [Linear k K₂]
  [Ranked K'] [Module k K'.M] [Linear k K'] [Ranked K₁'] [Module k K₁'.M] [Linear k K₁'] {F : FlatSheaf k (Fin 2 → E) K} {F₁ : FlatSheaf k (Fin 2 → E₁) K₁}
  {F₂ : FlatSheaf k (Fin 2 → E₂) K₂} {F' : FlatSheaf k (Fin 2 → E) K'} {F₁' : FlatSheaf k (Fin 2 → E₁) K₁'} {y₁ : FlatSheafReading Unit F₁} {y₂ : FlatSheafReading Unit F₂}
  {y' : FlatSheafReading Unit F₁'} {l : Emb K₁ K} {r : Emb K₂ K} {l' : Emb K₁' K'} {r' : Emb K₂ K'} {f₁ : ShiftEquivariantMap (Fin 2 → E) (Fin 2 → E₁)}
  {f₂ : ShiftEquivariantMap (Fin 2 → E) (Fin 2 → E₂)}

theorem FlatSheafReading.neutral_pull (y : FlatSheafReading Unit F₁) {P : _ → Submodule k (ι → k)} (b : Subbundle P) (e : ∀ p q : Fin 2 → M k, p 1 = q 1 → P p = P q) (H)
    {x : Fin 2 → E₁} (z : x 1 = 0) : F₁.Neutral x (y.pull H P) := by
  have : ((y.div H).map fun p (j : Fin 2) => p (1, ())).In (F₁.Neutral x) := ⟨by simp, fun j => by rw [LPoint.map_lines]; exact y.axis H 1 () z⟩
  have := this.mem P
  rw [LPoint.map_apply _ _ b] at this
  rwa [pull, funext fun p : Fin 2 × Unit → M k => e (fun i => p (i, ())) (fun _ => p (1, ())) rfl]

theorem h0_neutral_tens (p : F'.IsProduct F₁' F₂ f₁ f₂ l' r') {X : K₁'.Sub ι} {T : K₂.Sub κ} {x} (n : F₁'.Neutral (f₁ x) X)
    (t : F₂.Fin (f₂ x) T) (s) : F'.h0 x ⊥ ((l' X).tens (r' T)) s = rk X * F₂.h0 (f₂ x) ⊥ T s := by
  have q : F₁'.IsBundleQuotientAlong (f₁ x) ⊥ X := ⟨Class.bot _, n.1, bot_le⟩
  have a := (F₁'.h0_eq_zero_iff (a := 0) q).1 (by simp [FlatSheaf.h0, GaussianFoundations.h0_neutral (Class.bot _) n.2])
  rw [neg_zero] at a
  have z : ∀ᵐ σ ∂F₁'.slopes (f₁ x) ⊥ X, σ = 0 := (integral_eq_iff_of_ae_le (F₁'.integrable_slopes q) (integrable_const 0) a).1
    (by simpa [F₁'.integral_slopes q, FlatSheaf.ht] using n.2.2)
  have := p.h0_tens q ⟨Class.bot _, t, bot_le⟩ s
  rw [integral_congr_ae (g := fun _ => F₂.h0 (f₂ x) ⊥ T s) (z.mono fun _ e => by simp [e]), integral_const, F₁'.slopes_univ q] at this
  simpa [tens] using this

theorem spec_inf_event (φ : Spec K₁' K₁) {g' : Label K₁' Chern} {g : Label K₁ Chern} {X : K₁'.Sub ι} {B} (m : MeasurableSet B) (i : g'.Inv X)
    (e : φ (g' B) = g B) (e' : φ (g' Bᶜ) = g Bᶜ) : φ (X ⊓ (g' B).pow ι) = φ X ⊓ (g B).pow ι := by
  have l {B} (e : φ (g' B) = g B) : φ (X ⊓ (g' B).pow ι) ≤ φ X ⊓ (g B).pow ι := (φ.inf_le ..).trans (by rw [φ.map_pow, e])
  refine eq_of_le_of_rk_le (l e) ?_
  have a := rk_sup_add_inf (φ X ⊓ (g B).pow ι) (φ X ⊓ (g Bᶜ).pow ι)
  rw [((g.isCompl_pow m).disjoint.mono inf_le_right inf_le_right).eq_bot, rk_bot] at a
  have b := rk_mono (sup_le (inf_le_left (b := (g B).pow ι)) (inf_le_left (a := φ X) (b := (g Bᶜ).pow ι)))
  have c := rk_mono (l e')
  rw [φ.rk_eq] at b c ⊢; linarith [(rk_mono (Label.inv_iff.1 i B m)).trans (rk_sup_le ..)]

def FlatSheafReading.seconds (y : FlatSheafReading Unit F₂) (G : K₂.Sub Unit) (a : Fin 2 → GaussianInt) (i : Fin 2) : K₂.Sub (Fin 2) :=
  y.pull 1 (![fun _ => ⊤, fun p => pencil (M.row a p)] i) ⊓ G.pow _

variable {u : E} {η₁ : Label K₁ ℝ} {η₂ : Label K₂ ℝ} {b : Label K₂ Prop} {A : Factored F y₁ y₂ l r u η₁ η₂ b} {g : Label K₁ Chern} {g' : Label K₁' Chern}
  {e : S.N} {N : Submodule ℝ S.N} [IsProbeSpace N] {gr : Spec K' K} {gr₁ : Spec K₁' K₁}

theorem Factored.Joint.rounded (j : A.Joint g) (flat mul) (mem : e ∈ N) (G i₁ i₂ C a) (p : F.IsProduct F₁ F₂ f₁ f₂ l r) (p' : F'.IsProduct F₁' F₂ f₁ f₂ l' r')
    (axis : f₁ (Pi.single 0 u) 1 = 0) (inv : y₂.Invariant (b {p | p})) (ind : y'.Induces gr₁.toLax y₁) (gl : ∀ X : K₁'.Sub ι, gr (l' X) = l (gr₁ X))
    (gr' : ∀ T : K₂.Sub (Fin 2), gr (r' T) = r T) (whole : ∀ X : K₁'.Sub ι, g'.Inv X) {B} (m : MeasurableSet B) (e₁ : gr₁ (g' B) = g B) (e₂ : gr₁ (g' Bᶜ) = g Bᶜ)
    (n : ∀ x, F₁.Neutral x (g B)) (n' : ∀ x, F₁'.Neutral x (g' B)) {Y : Fin 2 → K₁'.Sub ι} {t w c δ} (pos : 0 < δ) (h : y'.Rounded (g' B) Y t w c δ) :
    (j.pair flat mul mem G i₁ i₂).Rounded F' gr (l' (g' B)) (Space.event C) (Prod.snd ⁻¹' B)
      (fun i => (l' (Y i)).tens (r' (y₂.seconds (b {p | p} ⊓ η₂ (.Iic C)) a i))) t a w c (3 * δ) := by
  obtain ⟨P, H, θ, bundles, bij, neutral, rank, right, h⟩ := h
  set T := y₂.seconds (b {p | p} ⊓ η₂ (.Iic C)) a
  have fin (x) : F₂.Fin x (T 1) := Class.inf _ ((y₂.fin 1 x).mem _) (Class.pow _ ((inv.inf (i₂ _)).neutral x).1)
  have one (i) : gr₁ (y'.pull H (P i) ⊓ (g' B).pow ι) = y₁.pull H (P i) ⊓ (g B).pow ι := by
    rw [spec_inf_event gr₁ m (whole _) e₁ e₂, FlatSheafReading.pull, ← ind]; rfl
  have two (i) := p'.spec_tens (p.rk_tens ..) (gl (y'.pull H (P i) ⊓ (g' B).pow ι)) (gr' (T i))
  have z := Class.inf _ (y₁.neutral_pull bundles.snd right H axis) (Class.pow _ (n _))
  have z' := Class.inf _ (y'.neutral_pull bundles.snd right H axis) (Class.pow _ (n' _))
  refine ⟨P 0, P 1, H, (l'.onMap θ).left _, fun i => (l' (y'.pull H (P i) ⊓ (g' B).pow ι)).tens (r' (T i)), bundles, rank, ?_,
    p'.neutral_graph neutral, p'.fin_tens z'.1 (fin _), fun s => ?_, fun i => ?_⟩
  · exact Function.bijective_iff_has_inverse.2 ⟨((l'.onMap θ).inv (l'.onMap_bijective bij)).left _, fun x => by simp, fun x => by simp⟩
  · rw [two, h0_neutral_tens p' z' (fin _), ← gr₁.rk_eq, one, h0_neutral_tens p z (fin _)]
  have : (l' (Y i)).tens (r' (T i)) ⊓ (l' (g' B)).pow _ = (l' (Y i ⊓ (g' B).pow ι)).tens (r' (T i)) := by
    simp only [Hom.map_inf, Lax.map_pow, tens, left_inf, pow_left]; order
  simp only [this]
  refine ⟨(p'.image_factor_le ..).trans (inf_le_inf_right _ (left_mono (l'.mono (h i).1))), ?_, ?_⟩
  · rw [two, one]; fin_cases i
    exacts [(j.sheaf_eq _ _ _ _ _ _ _ _ m bundles.fst (.const _)).symm, (j.sheaf_eq _ _ _ _ _ _ _ _ m bundles.snd (Subbundle.pencil.comp _)).symm]
  · have k : rk (T i) ≤ 2 := by simpa using rk_le_card (T i)
    have : j.Λ.law.real (Prod.snd ⁻¹' B) = rk (g' B) := (j.Λ.rk_eq (measurable_snd m)).symm.trans (by rw [← gr₁.rk_eq, e₁, ← l.rk_eq, ← j.apply_chern m])
    rw [p'.rk_tens, p'.rk_tens, this]
    nlinarith [mul_le_mul_of_nonneg_right (h i).2 (rk_nonneg (T i)), mul_nonneg pos.le (rk_nonneg (g' B))]

end GaussianFoundations.Points.Construction
