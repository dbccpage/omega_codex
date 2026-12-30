import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.Ulrich.Monomials
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.Ulrich.Relations
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.ModuleLength.Realisation
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Ulrich
open GaussianFoundations Lin.Sub Filter Topology
variable {K : Lin} [Ranked K] {S I : Type} [Ring S] [Algebra ℂ S] [HasDim S] {X M U : I → Type}
  [∀ n, AddCommGroup (M n)] [∀ n, Module S (M n)] [∀ n, Module ℂ (M n)] [∀ n, IsScalarTower ℂ S (M n)]
  [∀ n, AddCommGroup (U n)] [∀ n, Module S (U n)] [∀ n, Module ℂ (U n)] [∀ n, IsScalarTower ℂ S (U n)] [∀ n, FinMod S (U n)]

theorem exists_relations (h : RealisesAll K S) {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] (f : ∀ n, U n →ₗ[S] X n → M n) {κ : I → ℝ}
    (t : Tendsto (fun n => realDim (⊤ : Submodule S (U n)) / κ n) 𝒰 (𝓝 1)) :
    ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : Scalars L), HasCompl L ∧ Derived K L ∧ ∃ Z : Relations L (∀ n, X n → ℂ),
      ∀ {α β : Type} [Fintype α] [Fintype β] (g : β → α → ∀ n, X n → ℂ),
        Tendsto (fun n => realDim (⨅ b, (comb (f n) (g b · n)).ker) / κ n) 𝒰 (𝓝 (rk (inter fun b => Z.sub (g b)))) := by
  have p : ∀ᶠ n in 𝒰, 0 < realDim (⊤ : Submodule S (U n)) :=
    (t.eventually_ne one_ne_zero).mono fun n e => (realDim_nonneg _).lt_of_ne' (left_ne_zero_of_mul e)
  have (n : I) : ∃ m, 0 < realDim (⊤ : Submodule S (U m)) ∧ (0 < realDim (⊤ : Submodule S (U n)) → m = n) := by
    by_cases q : 0 < realDim (⊤ : Submodule S (U n)); exacts [⟨n, q, fun _ => rfl⟩, p.exists.imp fun _ h => ⟨h, (absurd · q)⟩]
  choose π pos eq using this
  have ρ n := (h _ (pos n)).some
  have Λ := ultra 𝒰 fun n => (ρ n).L
  obtain ⟨_, k⟩ := exists_keepsScalars Λ
  refine ⟨_, _, Λ.complete, ‹_›, hasCompl_lim Λ fun n => (ρ n).hasCompl, .ultra (fun n => (ρ n).derived) Λ,
    ⟨fun g => Λ.lim fun n => (ρ n).sub (comb (f (π n)) (g · (π n))).ker, fun g A => ?_, fun g r => ?_⟩, fun g => ?_⟩
  · simp only [← k.lim_comapC, ← Realisation.sub_comapC, ← LinearMap.ker_comp]; congr! 4
    refine LinearMap.ext fun u => funext fun x => ?_
    simpa [Finset.sum_smul, Finset.smul_sum, smul_smul, mul_comm] using Finset.sum_comm
  · refine Λ.lim_mono (.of_forall fun n => (ρ n).sub_mono fun u m => funext fun x => ?_)
    simpa [mul_smul, Finset.smul_sum] using congr(r _ x • $(LinearMap.mem_ker.1 m) x)
  · have := (Λ.tendsto_rk fun n => (ρ n).sub (⨅ b, (comb (f (π n)) (g b · (π n))).ker)).mul t
    refine .congr' (f₁ := fun n => rk ((ρ n).sub (⨅ b, (comb (f (π n)) (g b · (π n))).ker)) * (realDim (⊤ : Submodule S (U n)) / κ n))
      (p.mono fun n p => ?_) (by simpa [Realisation.sub_iInf] using this)
    dsimp only; rw [Realisation.rk_sub, eq n p, div_mul_div_cancel₀ p.ne']
