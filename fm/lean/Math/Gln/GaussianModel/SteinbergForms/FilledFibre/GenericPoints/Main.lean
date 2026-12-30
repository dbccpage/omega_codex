import Gln.GaussianModel.SteinbergForms.FilledFibre.GenericPoints.GenericRank
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.Main

noncomputable section
namespace SteinbergForms.Cover.Points
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Set Theta MeasureTheory
open Filling (Filled)
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Leaf (Roots Shtuka)
open scoped MatrixGroups
variable [Datum] [SteinbergRankThree.Datum] {c : Local.Choice} {I O : Type} {𝒰 : Ultrafilter I} {k L K : Lin} [Tensor k] [Tensor L] [Complete L] [Tensor K] [ValuedField K]
  {σ : Scale} [SteinbergRankThree.AdicField σ K] {V : ValuedPow 𝒰 1 K} {out : I → O} {y : O → Roots Cl} {Y : Filled (leafLattice c.𝔭) V out y} [Local.Unbounded 𝒰]
  {j : SitedFieldEmbedding k K} {j' : SitedFieldEmbedding k L} {X : CM.Label → Family L Local.Address} [MeasurableSpace SL(n, ℚ_[ℓ])] [BorelSpace SL(n, ℚ_[ℓ])]

theorem exists_rational {γ} (m : γ ∈ leafLattice c.𝔭) : ∃ δ, c.𝔭.unitAddr δ = γ.1.1 ∧ (Local.contra.comp c.𝔭.unitMat δ).1 = γ.2.1 := by
  obtain ⟨γ, rfl⟩ := m
  exact ⟨γ, rfl, by rw [MonoidHom.comp_apply Local.contra, ← toGL_toSL, Local.val_contra, ← map_inv]; rfl⟩

theorem ae_good (h : Y.Typical) (small : RankTwoForms.IsPart (⊤ : SubField k)) (cont : Family.Continuous j' X) {𝒱 : Ultrafilter ℕ} [Local.Unbounded 𝒱] (W : ValuedPow 𝒱 1 K)
    (dense : ∀ z ∈ Local.offGraphs n, ∀ U ∈ Local.Kummer.near z, ∃ y : ℕ → Shtuka Cl n, range y ⊆ U ∧ Local.Tame (range y) ∧
      ∀ g : c.𝔭.G, HaveSameType j' ((W.diag one_pos).comp j) X (c.family W (fun _ => g.1) y))
    (μ : Measure SL(n, ℚ_[ℓ])) [μ.IsHaarMeasure] (most : ∀ᵐ s ∂μ, ∀ g, fixed Y (g, s) ∈ good Y ((V.diag one_pos).comp j) j' X) (b) (r : Fin 2 → Fin n → ℚ) (u) :
    ∀ᶠ x in (Y.toric.vertex b (r · ·)).mean.ae, Y.toric.move u x ∈ good Y ((V.diag one_pos).comp j) j' X := by
  obtain ⟨𝒯, count, tests⟩ := Local.exists_countable_dense_tests small
  let e (l) : Local.ConfigurationLabel n c.𝔭.Addrˣ := (u.1.1 * (c.label l).1, u.2.toGL * (c.label l).2.1, (c.label l).2.2)
  have eq {I : Type} {𝒰 : Ultrafilter I} (V : ValuedPow 𝒰 1 K) (x : I → c.𝔭.G × Shtuka Cl n) : Filling.Typical.families (c.tame σ) (Subgroup.subtype _) e V x =
      c.family V (fun i => ((x i).1 * u.1).1) fun i => (x i).2.translate u.2.1 := funext fun _ => ((c.tame σ).family_translate V _ _ u.1.1 u.2.toGL _).symm
  have back (z : Shtuka Cl n) (s : SL(n, ℚ_[ℓ])) : (z.translate s⁻¹.1).translate s.1 = z := by
    rw [← Shtuka.translate_mul, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]; simp
  have := c.continuous_label
  refine (Filling.Typical.ae_generic (𝒮 := c.tame σ) (φ := Subgroup.subtype _) (e := e) (j := j) (W := W) continuous_subtype_val cont (fun _ => exists_rational) (fun g z o r p => ?_) h
    ((this.fst.const_mul _).prodMk ((this.snd.fst.const_mul _).prodMk this.snd.snd)) count tests ?_ b r).mono fun x ⟨⟨B, t, a⟩, good⟩ => ⟨⟨_, t.translate u.2.toGL.det_ne_zero, a.mono fun i m => ⟨_, m, by simp [Y.pt_move]⟩⟩, ?_⟩
  · obtain ⟨τ, q, near⟩ := Filling.Chow.exists_apart_translate u.2⁻¹.1 p
    obtain ⟨y, l, -, good⟩ := dense (z.translate u.2.1) (by simpa [Local.offGraphs, Shtuka.base_translate] using o) _ (preimage_mem_comap (Metric.closedBall_mem_nhds _ q))
    refine ⟨fun i => (y i).translate u.2⁻¹.1, fun i => ?_, by simpa only [Filling.Typical.generic, mem_ofPred, eq, back] using good (g * u.1)⟩
    have := near (z.translate u.2⁻¹⁻¹.1) (y i) (by rw [inv_inv]; exact mem_closedBall_iff_norm.1 (l ⟨i, rfl⟩))
    rwa [back] at this
  · obtain ⟨s, good⟩ := most.exists
    obtain ⟨B, t, a⟩ := (good 1).1
    refine ⟨fun i => (Shtuka.diag 0 (y (out i))).translate u.2⁻¹.1, _,
      Filling.Chow.bounded_of_tame ((t.smul s⁻¹.toGL.det_ne_zero).translate u.2⁻¹.toGL.det_ne_zero), a.mono fun i m => ⟨⟨_, ⟨_, m, ?_⟩, rfl⟩, ?_⟩,
      _, ‹_›, μ, ‹_›, most.mono fun s h g => ?_⟩
    · simp only [fixed, Equiv.apply_symm_apply]; exact inv_smul_smul s _
    · simpa [Shtuka.base_translate, u.2⁻¹.2, -Matrix.SpecialLinearGroup.coe_inv] using Y.mem_disc i
    · simpa only [Filling.Typical.generic, mem_ofPred, eq, families, fixed, Equiv.apply_symm_apply, Shtuka.sl_smul, Shtuka.translate_smul, back] using (h (g * u.1)).2
  · simpa only [Filling.Typical.generic, mem_ofPred, eq, families, Y.pt_move] using good

end SteinbergForms.Cover.Points
