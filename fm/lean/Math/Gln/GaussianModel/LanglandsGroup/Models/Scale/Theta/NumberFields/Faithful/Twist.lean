import Gln.GaussianModel.Foundations.Motives.NumberFields.Faithful.Conjugation
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.NumberFields.Defs
import Gln.GaussianModel.LanglandsGroup.Models.Scale.Theta.TestFunctions

noncomputable section
open GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Fields GaussianFoundations.Motives.Fields.Faithful
namespace LanglandsGroupTheory.AnyScale.Fields.Faithful
open NumberField IsDedekindDomain HeightOneSpectrum Filter GaussianFoundations.Theta
open Ideles (Place pnorm)
variable {K : Type} [Field K] [NumberField K] (g : K ≃ₐ[ℚ] K)

theorem admissible_map {ι κ : ℕ → Type} {a : ∀ n, Matrix (ι n) (κ n) K} (h : Admissible a) : Admissible fun n => (a n).map g :=
  let ⟨D, h⟩ := h
  ⟨D.equivMapDomain (conjPrime g).optionCongr, (conjPrime g).optionCongr.surjective.forall.2 fun v n i j => by
    simpa only [Matrix.map_apply, abs_conjPrime, Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply] using h v n i j⟩

def conjLarge : AnyScale.Large K →+* AnyScale.Large K where
  toFun a := ⟨_, admissible_map g a.2⟩
  map_one' := Subtype.ext (funext fun _ => g.toRingHom.mapMatrix.map_one)
  map_zero' := Subtype.ext (funext fun _ => g.toRingHom.mapMatrix.map_zero)
  map_mul' _ _ := Subtype.ext (funext fun _ => g.toRingHom.mapMatrix.map_mul ..)
  map_add' _ _ := Subtype.ext (funext fun _ => g.toRingHom.mapMatrix.map_add ..)

variable {L : Lin} [World L] {𝓜 : LargeMatrices K L}

variable (𝓜) in
def twist : LargeMatrices K L where
  div v := 𝓜.div ((conjPrime g).optionCongr v)
  div_nonneg _ := 𝓜.div_nonneg _
  divisorDegree_div _ := 𝓜.divisorDegree_div _
  div_inf n := 𝓜.div_inf ((Equiv.injective _).ne n)
  sites := 𝓜.sites
  act := 𝓜.act.comp (conjLarge g)
  graph a := 𝓜.graph (conjLarge g a)
  mem_graph _ := 𝓜.mem_graph _
  on_graph _ := 𝓜.on_graph _
  isBundleGraph₂ _ := 𝓜.isBundleGraph₂ _
  deg_graph {a D} h := by
    have := 𝓜.deg_graph (a := conjLarge g a) (D := D.equivMapDomain (conjPrime g).optionCongr) <|
      (conjPrime g).optionCongr.surjective.forall.2 fun v c l =>
        (h v c (by simpa only [Finsupp.equivMapDomain_apply, Equiv.symm_apply_apply] using l)).mono fun n h i j => (abs_conjPrime ..).trans_le (h i j)
    rwa [Finsupp.linearCombination_equivMapDomain] at this

theorem op_twist {ι κ : Type} [Fintype ι] (a : Big K κ ι) : op (twist g 𝓜) a = op 𝓜 fun n => (a n).map g := by
  have e k i : conjLarge g (block a k i) = block (fun n => (a n).map g) k i := by
    unfold block; split_ifs with h n n
    · rfl
    · exact (n (admissible_map g h)).elim
    · refine (h ?_).elim; convert! admissible_map g.symm n using 0; exact iff_of_eq (congrArg Admissible (by ext; simp))
    · exact map_zero _
  exact AddMonoidHom.ext fun x => funext fun k => Finset.sum_congr rfl fun i _ => congr(𝓜.act $(e k i) (x i))

def twistLine (X : Line 𝓜) : Line (twist g 𝓜) := ⟨X.pts, X.mark, X.off, X.neutral, X.mark_eq_top⟩
def twistTest (T : Test 𝓜) : Test (twist g 𝓜) := ⟨T.N, T.y, T.isTest, T.off, T.neutral, T.eq_top⟩

theorem twistTest_line (T : Test 𝓜) (x z) : (twistTest g T).line x z = twistLine g (T.line x z) := rfl

theorem value_twistLine (X : Line 𝓜) (m) : (twistLine g X).value m 0 = (conjLine g X).value m 0 := by
  have e b m D : op (twist g 𝓜) (AnyScale.taylor b m D) = op 𝓜 (AnyScale.taylor (g b) m D) := by rw [op_twist]; congr; ext; simp [AnyScale.taylor]
  have s D : (twistLine g X).sections m D = (conjLine g X).sections m D := by
    simp only [Line.sections, conjLine_pts, Finset.inf_map]
    exact Finset.inf_congr rfl fun b _ => by ext; simp [e, twistLine]
  have t D : (twistLine g X).step m 0 D = (conjLine g X).step m 0 D := by unfold Line.step; congr 1; ext; simp [e, s]
  funext i; simp only [Line.value, t]; simp [twistLine]

end LanglandsGroupTheory.AnyScale.Fields.Faithful
