import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Product.Frame

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Lin.Sub Filter Topology Product MeasureTheory
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] {U U₁ U₂ I ι κ : Type} [Finite ι] [Finite κ]
  [AddCommGroup U] [Module ℝ U] [ShiftRightModule c.spectrum U] [AddCommGroup U₁] [Module ℝ U₁] [ShiftRightModule c.spectrum U₁]
  [AddCommGroup U₂] [Module ℝ U₂] [ShiftRightModule c.spectrum U₂] [c.spectrum.Growth] {α : Type} [Fintype α] {𝒰 : Ultrafilter I}

namespace Product

theorem ambient_empty : (∅ : Vars c).amb = ⊤ := rfl

theorem ae_empty (x) : ∀ᵐ σ ∂(∅ : Vars c).slopes x (⊥ : L.Sub Unit) ⊤, σ = 0 := by
  have s : IsSubbundlePair (⊥ : L.Sub Unit) ⊤ := isSubbundlePair_bot (Class.top _)
  rw [Vars.slopes, PHom.map_bot, PHom.map_top, ae_map_iff (by fun_prop) measurableSet_eq]
  filter_upwards [(slopesLe_iff_ae s).1 (slopesLe_bot _), (slopesGe_iff_ae s).1 (slopesGe_top _)] with σ a b
  exact (add_zero σ).trans (a.antisymm b)

variable (c U) in
@[reducible] def unit : Member c U Unit where
  vars := ∅
  probe := 0
  bot := ⊥
  top := ⊤
  T := Unit
  lo _ := ⊥
  hi _ := ⊤
  chern _ := 0
  χ _ _ := 0
  fills := .single ..
  subq _ _ := ⟨Class.bot _, Class.top _, le_top, by simp [ambient_empty]⟩
  deg_eq _ _ := by simp [Vars.deg]; rfl
  memLp _ _ := (memLp_congr_ae (ae_empty _)).2 (memLp_const 0)

theorem regular_unit [FiniteDimensional ℝ U] : (unit c U).Regular := by
  have p : (∅ : Vars c).Presents (∅ : Finset Empty) Empty.elim ⟨0, 0, (·.elim), (·.elim)⟩ ⊤ :=
    ⟨rfl, by simp, by simp, by constructor <;> simp, by simp [WeightedConfiguration.states, ambient_empty]⟩
  exact ⟨⟨⟨Unit, fun _ => ⊤, fun _ => ⊤, fun _ => Class.top _, fun _ => ⟨_, _, _, _, p⟩, by simp⟩, ∅, .univ, by simp [Vars.RegularDirectSum.sum]⟩,
    fun x v => by simp [p.euler_eq, Vars.Exact.bot.euler_eq, WeightedConfiguration.chi, WeightedConfiguration.DeterminantCycleExpansion.der₂]⟩

end Product

namespace Stages
variable (W : α → Stages c U I) (d : Pairwise fun a b => Disjoint (W a).sites (W b).sites)

theorem size_empty [IsEmpty α] (n) : (pi W d n).size = 1 := by simp [Stage.size, Stage.sum, Piece.size, Piece.pi]

variable [FiniteDimensional ℝ U]

theorem isFlat_empty [IsEmpty α] : (pi W d).IsFlat 𝒰 1 := by
  refine ⟨tendsto_const_nhds.congr fun n => (size_empty W d n).symm, 0, fun q p => .of_forall fun n => ?_⟩
  refine ⟨⟨⟨Unit, fun _ => unit c _, fun _ => 1, fun _ => zero_le_one⟩, ⟨fun _ => ⟨(), ()⟩, fun _ _ _ => funext isEmptyElim⟩, fun j => ?_, fun _ => .inr (by simp)⟩,
    ⟨⟨fun x => ?_, fun x v => ?_⟩, fun _ => regular_unit, fun _ => ⟨Set.iUnion₂_subset nofun, Class.bot _, Class.top _, fun _ => Class.bot _, fun _ => Class.top _⟩,
      fun x => by simp [Piece.pi, Stage.Cover.chern, sq_nonneg]⟩, by simp [Ensemble.size, Member.size], 0, fun x => by simp [Piece.pi]⟩
  · have e : (separate W d n j).vars.axes = ∅ := by simp [Piece.Separate.axes]
    exact (Piece.mk.injEq ..).mpr ⟨Vars.ext e (by simp [e]), by simp [Piece.productShiftEquivariantMap], by simp, by simp, rfl⟩
  · have : (unit c _).var x () = 0 := integral_eq_zero_of_ae ((ae_empty _).mono fun σ e => by simp [e])
    simp [Ensemble.var, this, sq_nonneg]
  · simpa [Ensemble.disc, Member.disc, Form.chernForm_apply] using mul_nonneg (p.nonneg x) (p.nonneg v)

theorem tendsto_size_pi (h : ∀ a, Tendsto (fun n => (W a n).size) 𝒰 (𝓝 1)) : Tendsto (fun n => (pi W d n).size) 𝒰 (𝓝 1) :=
  pi_induction W d (fun V => Tendsto (fun n => (V n).size) 𝒰 (𝓝 1)) (fun _ _ _ W d => tendsto_const_nhds.congr fun n => (size_empty W d n).symm)
    fun a _ _ _ _ p _ t => by simpa only [p.size_eq, mul_one] using (h a).mul t

def Flattens (W : Stages c U I) (𝒰 : Ultrafilter I) : Prop := ∃ (φ : W.Frame) (B : ℝ), φ.Flat 𝒰 B

theorem Prod.Plain.flattens [FiniteDimensional ℝ U₁] [FiniteDimensional ℝ U₂] {W : Stages c U I} {W₁ : Stages c U₁ I} {W₂ : Stages c U₂ I} {f₁ f₂}
    {p : W.Prod W₁ W₂ f₁ f₂} (h : p.Plain) : W₁.Flattens 𝒰 → W₂.Flattens 𝒰 → W.Flattens 𝒰 := fun ⟨_, _, a⟩ ⟨_, _, b⟩ => ⟨_, _, h.flat a b⟩

variable [Unbounded (𝒰 : Filter I)]

theorem IsFlat.flattens {W : Stages c U I} {B} (h : W.IsFlat 𝒰 B) (b : B ≠ ∞) : W.Flattens 𝒰 := let ⟨_, _, _, f⟩ := h.exists_frame b; ⟨_, _, f⟩

theorem flattens_pi (h : ∀ a, (W a).Flattens 𝒰) : (pi W d).Flattens 𝒰 :=
  pi_induction W d (fun V => V.Flattens 𝒰) (fun _ _ _ W d => (isFlat_empty W d).flattens ENNReal.one_ne_top) fun a _ _ _ _ _ p => p.flattens (h a)

end Stages
end GaussianFoundations.Points.Construction.Flat
