import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.GaloisAction
import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.Twist
import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.NormPullbackCode

noncomputable section
namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Motives Maass Maass.Adic Filter

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L}

theorem Weil.eventually_isTrue (G : RayClassTheory.Ground W) : ∀ᶠ N in Legs.covers G.Θ, ∃ 𝒲 : Weil N.1,
    ∀ (F : Type) [Field F] [NumberField F] (i : F →+* Qbar), (𝒲.artin i).IsTrue N.2 (RayClassTheory.primeDiv W i) := by
  filter_upwards [eventually_countable_forall.2 fun n => eventually_hasCodes (algebraMap (Fields.layer n) Qbar) G] with N h
  have H {F : Type} [Field F] [NumberField F] (i : F →+* Qbar) : HasCodes (RayClassTheory.primeDiv W i) N.2 :=
    let ⟨n, f, e⟩ := (Fields.NumberFieldEmbedding.eventually_factors i).exists; e ▸ (h n).comp f
  exact ⟨Maps.weil ⟨fun i => (H i).artin (G.factors i) G.hasNumberFields, fun i => (H i).sharp _ _, fun i => ((H i).isTrue _ _).index,
    fun f => (H _).norm f⟩, fun _ _ _ i => (H i).isTrue (G.factors i) G.hasNumberFields⟩

end SteinbergRankThree
