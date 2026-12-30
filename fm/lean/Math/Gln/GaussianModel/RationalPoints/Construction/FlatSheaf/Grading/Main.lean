import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Grading.NeutralChain
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Grading.Limit
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Grading.Subquotient
import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sheaf

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat.Stages.Limit.Gives
open Lin.Sub Filter Topology FlatSheaf
open scoped NNReal ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U]
  [Module ℝ U] [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k]
  {W : Stages c U I} {𝒰 : Ultrafilter I} {K : Lin} [Ranked K] [Module k K.M] [Linear k K] {Λ : W.Limit 𝒰 k K} {F : FlatSheaf k U K} {x : U}
  [Unbounded (𝒰 : Filter I)] {M : Type} {B : ℝ≥0∞} (g : Λ.Gives F) (sw : c.C.HasSwaps)
include g sw

theorem exists_tends {G : ℕ → K.Sub Unit} (m : Monotone G) (n : ∀ l x, F.Neutral x (G l)) : ∃ C : W.Chain, C.Keeps 𝒰 ∧ C.Tends Λ F G :=
  (g.exists_neutral_chain sw m n).imp fun _ h => ⟨h.1, g, n, fun l => (h.2.2 l).1, fun l => (h.2.2 l).2⟩

theorem exists_exact (G : F.Grading) : ∃ C : W.Chain, C.Keeps 𝒰 ∧ C.Tends Λ F G.step ∧ ∀ n j, C.step 0 n j = (W n j).lo ∧ C.step G.n n j = (W n j).hi :=
  (g.exists_neutral_chain sw G.mono G.neutral).imp fun _ h =>
    ⟨h.1, ⟨g, G.neutral, fun l => (h.2.2 l).1, fun l => (h.2.2 l).2⟩, by simp [(h.2.1 _).1 G.zero, (h.2.1 _).2 G.last]⟩

theorem exists_subquot (h : W.IsWeaklyFlat 𝒰) (Q : Subquot K Unit) (bot : ∀ x, F.Neutral x Q.bot) (top : ∀ x, F.Neutral x Q.top) :
    ∃ (W' : Stages c U I) (Λ' : W'.Limit 𝒰 k Q.lin) (F' : _), Λ'.Gives F' ∧ F.IsSubquot Q F' ∧ W'.sites = W.sites ∧ W'.IsWeaklyFlat 𝒰 ∧
      ∀ B, W.IsFlat 𝒰 B → W'.IsFlat 𝒰 (.ofReal Q.size⁻¹ * B) := by
  obtain ⟨C, keeps, t⟩ := g.exists_tends sw (G := fun l => if l = 0 then Q.bot else Q.top)
    (monotone_nat_of_le_succ fun l => by cases l <;> simp [Q.lt.le]) fun l x => by split <;> simp [bot, top]
  have r : Q.size⁻¹.toNNReal * Q.size = 1 := by simp [Q.size_pos.le, Q.size_pos.ne']
  obtain ⟨Λ', e⟩ := t.exists_limit r
  obtain ⟨F', g'⟩ := (keeps.isWeaklyFlat_chain_stages Λ'.tendsto_size h).exists_gives sw Λ'
  exact ⟨_, Λ', F', g', t.isSubquot r g' e, rfl, keeps.isWeaklyFlat_chain_stages Λ'.tendsto_size h, fun _ => keeps.isFlat Λ'.tendsto_size⟩

theorem exists_graded (h : W.IsFlat 𝒰 B) (G : M → F.Grading) (𝒱 : Ultrafilter M) : ∃ C : M → W.Chain, (∀ m, (C m).Tends Λ F (G m).step) ∧
    (W.graded C fun m => (G m).n).IsFlat (iterated 𝒱 𝒰) B ∧ ∃ (K' : Lin) (_ : Ranked K') (_ : Complete K') (_ : Module k K'.M) (_ : Linear k K')
      (Λ' : (W.graded C fun m => (G m).n).Limit (iterated 𝒱 𝒰) k K') (F' : FlatSheaf k U K') (γ : Graded G 𝒱 F'), Λ'.Gives F' ∧
        ∀ {ι : Type} [Finite ι] {R : M → ℕ → W.Family ι} {X}, (∀ m l, Λ.To (R m l) (X m l)) → Λ'.To (induced C _ R) (γ.lim X) := by
  choose C keeps t using fun m => g.exists_tends sw (G m).mono (G m).neutral
  have flat : (W.graded C fun m => (G m).n).IsFlat (iterated 𝒱 𝒰) B := by
    refine ⟨(tendsto_iterated fun m => ?_).2 tendsto_const_nhds, h.moments.elim fun q k =>
      ⟨(1 + (1 : ℝ≥0) : ℝ) • q, fun q d => eventually_iterated.2 (.of_forall fun m => ?_)⟩⟩
    · simpa [Chain.size_eq, (G m).zero, (G m).last] using ((t m).lim (G m).n).tendsto_excess₂ ((t m).lim 0)
    · simpa only [ENNReal.coe_one, one_mul] using (keeps m).moments (G m).n 1 k q d
  obtain ⟨K', _, _, _, _, Λ', F', g'⟩ := flat.isWeaklyFlat_of_isFlat.exists_sheaf k sw
  obtain ⟨γ, e⟩ := Stages.exists_graded t g'
  exact ⟨C, t, flat, K', ‹_›, ‹_›, ‹_›, ‹_›, Λ', F', γ, g', e⟩

end GaussianFoundations.Points.Construction.Flat.Stages.Limit.Gives
