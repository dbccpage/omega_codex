import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.CoefficientFields
import Gln.GaussianModel.MaassForms.AdicConstants.Calculus
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Saturation

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations Maass RankTwoForms ValuedField Half Filter

variable [Datum] {σ : Scale} {ι κ : σ → Type}

structure Ordinary (a : ∀ i, Matrix (ι i) (κ i) Cl) : Prop where
  bounded : Adic.Bounded a
  coef : ∃ 𝕜 : Coef, ∀ᶠ i in σ.𝒰, ∀ u v, a i u v ∈ 𝕜

def ordRank [∀ i, Fintype (κ i)] (a : ∀ i, Matrix (ι i) (κ i) Cl) : ℝ := 1 - Adic.share (Adic.Kills a)

class AdicAction (σ : outParam Scale) (K : Lin) [Sited K] where
  matrices : Matrices σ Cl Ordinary K
  act_null {ι : σ → Type} (R : Chart ι) {a : ∀ i, Matrix (ι i) (ι i) Cl} :
    Ordinary a → (Adic.Null fun i (p : ι i × ι i) => a i p.1 p.2) → matrices.act (R.kernel a) = 0

open Classical in
def ordMap (K : Lin) [Sited K] [AdicAction σ K] (R : Chart ι) (a : ∀ i, Matrix (ι i) (ι i) Cl) : K.Map Unit Unit :=
  if Ordinary a then AdicAction.matrices.act (R.kernel a) else 0

theorem Ordinary.of_bounded {𝕜 : Coef} {a : ∀ i, Matrix (ι i) (κ i) 𝕜.field} (h : Adic.Bounded a) :
    Ordinary fun i => (a i).map (algebraMap 𝕜.field Cl) := ⟨h, 𝕜, .of_forall fun i u v => (a i u v).2⟩

def adic (K : Lin) [Sited K] [AdicAction σ K] (𝕜 : Coef) : Adic σ 𝕜.field K :=
  have e {ι : σ → Type} (R : Chart ι) (a : ∀ i, Matrix (ι i) (ι i) 𝕜.field) :=
    (R.kernel_map a (fun _ => algebraMap 𝕜.field Cl) fun _ => map_zero _).symm
  let 𝓜 := AdicAction.matrices (K := K)
  { act k := 𝓜.act fun i x y => algebraMap 𝕜.field Cl (k i x y)
    act_unit := by rw [e, ← 𝓜.act_unit]; congr 2
    act_congr R a b h k c := by rw [e, e]; exact 𝓜.act_congr R (.of_bounded h) (.of_bounded k) (c.mono fun _ h => by rw [h])
    act_add R a b h k := by rw [e, e, e, ← 𝓜.act_add R (.of_bounded h) (.of_bounded k)]; rfl
    act_mul R a b h k := by rw [e, e, e, ← 𝓜.act_mul R (.of_bounded h) (.of_bounded k)]; simp only [Matrix.map_mul]
    act_tens R R' d a b h k := by rw [e, e, e, ← 𝓜.act_tens R R' d (.of_bounded h) (.of_bounded k)]; rfl
    perm_act R g a h := by rw [e, e]; exact 𝓜.perm_act R g (.of_bounded h)
    act_null R a h := by
      rw [e]; exact AdicAction.act_null R (.of_bounded (Adic.bounded_iff.2 h.moderate)) h }

class AdicField (σ : outParam Scale) (K : Lin) [Tensor K] [ValuedField K] extends AdicAction σ K, SaturatedField K where
  dvd (n : ℕ+) : ∀ᶠ i in σ.𝒰, (n : ℕ) ∣ σ.N i
  act_le {ι : σ → Type} (R : Chart ι) {a : ∀ i, Matrix (ι i) (ι i) Cl} {t : ℝ} :
    Ordinary a → (∀ᶠ i in σ.𝒰, ∀ u v, ‖a i u v‖ ≤ (ℓ : ℝ) ^ (-t * σ.N i)) → (matrices.act (R.kernel a)).act (ball 0) ≤ ball t

end SteinbergRankThree
