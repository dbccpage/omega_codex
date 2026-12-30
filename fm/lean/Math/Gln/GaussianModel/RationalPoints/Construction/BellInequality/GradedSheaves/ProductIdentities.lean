import Gln.GaussianModel.RationalPoints.Construction.BellInequality.GradedSheaves.RoundedTest

noncomputable section
namespace GaussianFoundations.Points.Construction
open Lin.Sub MeasureTheory Galois Poincare Filter
variable {Z : Flow} {S : Zeros.Spectrum Z} {k : Type} [Field k] [Ground k] [Uncountable k] {E E₁ E₂ : Type}
  [AddCommGroup E] [Module ℝ E] [ShiftRightModule S E] [AddCommGroup E₁] [Module ℝ E₁] [ShiftRightModule S E₁] [AddCommGroup E₂] [Module ℝ E₂] [ShiftRightModule S E₂]
  {K K₁ K₂ K' K₁' K₀ K₁₀ : Lin} [Ranked K] [Complete K] [Module k K.M] [Linear k K] [Ranked K₁] [Module k K₁.M] [Linear k K₁]
  [Ranked K₂] [Module k K₂.M] [Linear k K₂] [Ranked K'] [Module k K'.M] [Linear k K'] [Ranked K₁'] [Module k K₁'.M] [Linear k K₁']
  [Ranked K₀] [Complete K₀] [Module k K₀.M] [Linear k K₀] [Ranked K₁₀] [Module k K₁₀.M] [Linear k K₁₀]
  {F : FlatSheaf k (Fin 2 → E) K} {F₁ : FlatSheaf k (Fin 2 → E₁) K₁} {F₂ : FlatSheaf k (Fin 2 → E₂) K₂} {F' : FlatSheaf k (Fin 2 → E) K'}
  {F₁' : FlatSheaf k (Fin 2 → E₁) K₁'} {F₀ : FlatSheaf k (Fin 2 → E) K₀} {F₁₀ : FlatSheaf k (Fin 2 → E₁) K₁₀}
  {y₁ : FlatSheafReading Unit F₁} {y₂ : FlatSheafReading Unit F₂} {y' : FlatSheafReading Unit F₁'} {y₀ : FlatSheafReading Unit F₁₀} {l : Emb K₁ K} {r : Emb K₂ K} {l' : Emb K₁' K'} {r' : Emb K₂ K'}
  {l₀ : Emb K₁₀ K₀} {r₀ : Emb K₂ K₀} {f₁ : ShiftEquivariantMap (Fin 2 → E) (Fin 2 → E₁)} {f₂ : ShiftEquivariantMap (Fin 2 → E) (Fin 2 → E₂)}

structure OnFirst (gr : Spec K' K) (gr₁ : Spec K₁' K₁) (l' : Emb K₁' K') (r' : Emb K₂ K') (l : Emb K₁ K) (r : Emb K₂ K) : Prop where
  left {ι : Type} [Finite ι] (X : K₁'.Sub ι) : gr (l' X) = l (gr₁ X)
  right {ι : Type} [Finite ι] (T : K₂.Sub ι) : gr (r' T) = r T

structure Piecewise (F : FlatSheaf k (Fin 2 → E₁) K₁) (g : Label K₁ Chern) : Prop where
  neutral (B x) : F.Neutral x (g B)
  inv {ι : Type} [Finite ι] (X : K₁.Sub ι) : g.Inv X

variable {u : E} {η₁ : Label K₁ ℝ} {η₀ : Label K₁₀ ℝ} {η₂ : Label K₂ ℝ} {b : Label K₂ Prop} {A : Factored F y₁ y₂ l r u η₁ η₂ b}
  {A₀ : Factored F₀ y₀ y₂ l₀ r₀ u η₀ η₂ b} {g : Label K₁ Chern} {g' : Label K₁' Chern} {γ : Label K₁₀ Chern} {e : S.N} {N : Submodule ℝ S.N} [IsProbeSpace N]
  {φ : Spec K₀ K'} {φ₁ : Spec K₁₀ K₁'} {ψ : Spec K' K} {ψ₁ : Spec K₁' K₁}

theorem Factored.Joint.degenerates (j : A.Joint g) (j₀ : A₀.Joint γ) (flat flat₀ mul) (mem : e ∈ N) (G G₀) (G' : F'.AllSections (Pi.single 0 u) N) (i₀ i₁ i₂ C)
    (p : F.IsProduct F₁ F₂ f₁ f₂ l r) (p' : F'.IsProduct F₁' F₂ f₁ f₂ l' r') (p₀ : F₀.IsProduct F₁₀ F₂ f₁ f₂ l₀ r₀) (axis : f₁ (Pi.single 0 u) 1 = 0)
    (inv : y₂.Invariant (b {p | p})) (ind : y'.Induces ψ₁.toLax y₁) (first : OnFirst φ φ₁ l₀ r₀ l' r') (second : OnFirst ψ ψ₁ l' r' l r)
    (w : Piecewise F₁ g) (w' : Piecewise F₁' g') (w₀ : Piecewise F₁₀ γ) (law : g'.law = g.law)
    (events : ∀ B, MeasurableSet B → g'.law (frontier B) = 0 → ψ₁ (g' B) = g B) (tests : y₀.Testable y' γ g' φ₁ (‖e‖ ^ 2)) :
    let P := j.pair flat mul mem G i₁ i₂
    let P₀ := j₀.pair flat₀ mul mem G₀ i₀ i₂
    (∃ μ, ∀ A (p : 0 < A), ∃ gr, Compares (G₀.on A p).toValues (G'.on A p).toValues A μ (Pi.single 1 u) mem mem (γ.image l₀) (g'.image l') φ gr) →
    (∀ A (p : 0 < A), ∃ gr, (G'.on A p).Refines (G.on A p).toValues A ψ gr) →
      P.Degenerates P₀ (Space.event C) (Space.event C) measurable_snd measurable_snd G' (g'.image l') φ ψ := by
  intro P P₀ compares refines
  have e₀ : P₀.Λ.map Prod.snd = γ.image l₀ := j₀.snd
  refine ⟨rfl, law.trans congr($(j.snd).law).symm, fun _ => p'.neutral_left (w'.neutral ..), e₀ ▸ compares, refines,
    fun v => (tests v).imp fun c h => ⟨2, h.mono fun ε h => ?_⟩⟩
  refine (h.and_eventually (eventually_ge_atTop 1)).mono fun n ⟨h, one⟩ D t a δ pos => ?_
  obtain ⟨δ, rfl⟩ : ∃ d, δ = 3 * d := ⟨δ / 3, by ring⟩
  replace pos : 0 < δ := by linarith
  obtain ⟨ι, _, s, ρ, Y₀, Y, ps, pρ, card, near, h⟩ := h δ pos
  obtain ⟨C₀, rest₀, k₀⟩ := FlatSheafReading.exists_cells pρ pos fun x l => (h x l).imp fun _ => .imp_right fun h B s m => (h D t B s m).1
  obtain ⟨C₁, rest₁, k₁⟩ := FlatSheafReading.exists_cells pρ pos fun x l => (h x l).imp fun _ => .imp_right fun h B s m => (h D t B s m).2
  let T := y₂.seconds (b {p | p} ⊓ η₂ (.Iic C)) a
  rw [e₀]
  refine ⟨ι, ‹_›, s, fun i => (l₀ (Y₀ i)).tens (r₀ (T i)), fun i => (l' (Y i)).tens (r' (T i)), C₀, C₁, ps, card, fun i => ?_,
    fun x m => m.elim (rest₀ x) (rest₁ x), fun x m => (k₀ x m).imp_right ?_, fun x m => (k₁ x m).imp_right ?_⟩
  · have k : rk (T i) ≤ 2 := by simpa using rk_le_card (T i)
    have one : (1 : ℝ) ≤ n := mod_cast one
    simp only [p₀.spec_tens (p'.rk_tens ..) (first.left _) (first.right _), p'.excess_one_factor, ← mul_assoc]
    refine (mul_le_mul (near i) k (rk_nonneg _) (by positivity)).trans ?_
    field_simp; exact one
  · exact j₀.rounded (gr := (Emb.id _).toSpec) (gr₁ := (Emb.id _).toSpec) _ _ _ _ _ _ _ _ p₀ p₀ axis inv (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ => rfl) w₀.inv
      (C₀.measurable x) rfl rfl (w₀.neutral _) (w₀.neutral _) pos
  · have b := C₁.measurable x
    exact j.rounded _ _ _ _ _ _ _ _ p p' axis inv ind second.left second.right w'.inv b (events _ b (C₁.frontier x m))
      (events _ b.compl (by simpa using C₁.frontier x m)) (w.neutral _) (w'.neutral _) pos

end GaussianFoundations.Points.Construction
