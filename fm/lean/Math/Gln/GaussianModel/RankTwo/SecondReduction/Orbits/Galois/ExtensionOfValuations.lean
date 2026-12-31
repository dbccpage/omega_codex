import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.ValuationsArePlaces
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.RestrictionToSubfield
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.CountableParts
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.Place.Main
import Gln.GaussianModel.RankTwo.SecondReduction.Eigenvalues.Defs
import Gln.GaussianModel.Foundations.Galois.Compositum
import Gln.GaussianModel.MaassForms.RichFields.DirectIntegral
import Gln.GaussianModel.Foundations.Motives.Arithmetic.GaloisFrobenius

noncomputable section
namespace RankTwoForms.Leaf
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology ValuedField Integers.Orbits.Galois
open GaussianFoundations.Motives (Qbar)
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable {τ : Scale} {Ω : Lin} [Tensor Ω] {𝒜 : Line τ Ω} {E N : SubField Ω}

theorem Line.Within.mono (h : 𝒜.Within E) (l : E ≤ N) : 𝒜.Within N := ⟨fun _ _ _ => l (h.zeros ..), fun _ _ => l (h.polys ..), fun _ _ _ _ => l (h.mulBy ..)⟩

theorem Line.Within.exists_part (h : 𝒜.Within N) (f : 𝒜.sites.Finite) : ∃ E ≤ N, IsPart E ∧ 𝒜.Within E := by
  refine ⟨⨆ (v) (α), .gen (𝒜.zeros v α) ⊔ .gen (𝒜.polys v) ⊔ ⨆ w, .gen fun ε => (𝒜.mulBy v w α ε).graph,
    by simp [SubField.gen_le, h.zeros, h.polys, h.mulBy], .iSup fun v => .iSup fun α => .sup (.sup ?_ ?_) (.iSup fun _ => .gen fun _ => ⟨_, f, 𝒜.on_mulBy ..⟩), ?_⟩
  · exact .of_separable (Antitone.stronglyMeasurable fun _ _ => 𝒜.zeros_anti).isSeparable_range fun _ => ⟨_, f, 𝒜.on_zeros ..⟩
  · exact .of_separable (Monotone.stronglyMeasurable fun _ _ => 𝒜.polys_mono).isSeparable_range fun _ => ⟨_, f, 𝒜.on_polys ..⟩
  suffices ∀ E : SubField Ω, _ ≤ E → 𝒜.Within E from this _ le_rfl
  intro E l
  simp only [iSup_le_iff, sup_le_iff, SubField.gen_le] at l
  exact ⟨fun v α => (l v α).1.1, fun v => (l v 0).1.2, fun v w α => (l v α).2 w⟩

variable [Complete Ω] [GaloisValuations] [LabelClaim] (g : IsGaloisExt E N) (rich : E.Rich)
include g rich

omit [GaloisValuations] [LabelClaim] in
theorem isRich_lin_of_galois : IsRich N.lin := (g.rich_of_intermediate rich g.le le_rfl).isRich_lin

theorem exists_place {L K : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] [Tensor K] [ValuedField K] {W : AllFields τ L} {p v} {x : GaussianFoundations.Galois.Point L K}
    (h : IsPlace W p v x) (o : 0 < ord (power W p 1) v) (s : 𝒜.Within E) (𝓕 : Functions (s.mono g.le).line) (σ : PartialFieldEmb E K) (Φ : Frame W (.N τ))
    (sites : Φ.sites = 𝒜.sites) (zeros : ∀ v α ε, σ (𝒜.zeros v α ε) = x (Φ.kernel (Fin v) v α ε)) (polys : ∀ v c, σ (𝒜.polys v c) = x (Φ.polys (Fin v) c))
    (mulBy : ∀ v w α (ε : ℚ), σ (𝒜.mulBy v w α ε).graph = x (Φ.oper (Fin v) (Fin w) fun i p => (Width.N τ).root α ε i * p).graph) :
    ∃ (K' : ValuedExt K) (V : Place 𝓕 K'.Ω), V.p = p ∧ V.abs = placeAbs o ∧ Carries (K'.emb.toPoint.comp x).toSpec Φ.toActs V.polys.toActs ∧
      ∀ {ι : Type} [Finite ι] {X : Ω.Sub ι}, E X → V.emb (N.toLin X) = K'.emb (σ X) := by
  have := isRich_lin_of_galois g rich
  obtain ⟨K', ρ, e⟩ := GaloisValuations.extend σ g rich
  obtain ⟨P, t, c, a⟩ := IsPlace.exists_polys (IsPlace.valuedExt @h K') o Φ
  have k {ι : Type} [Finite ι] {X : N.lin.Sub ι} {Y} (i : N.incl X = Y) (m : E Y) : ρ.toSitedFieldEmbedding X = K'.emb (σ Y) := (congrArg (fun Y : Ω.Sub ι => ρ Y) i).trans (e m)
  refine ⟨K', Valuation.place 𝓕 ⟨p, ρ.toSitedFieldEmbedding, P, ⟨t.trans sites, fun v α ε => ?_, fun v y => ?_, fun v w α ε => ?_⟩, _, a.ultra, a.abs_p, placeAbs_ideal o, a.integral⟩,
    rfl, rfl, c, fun m => k (N.incl_toLin (g.le m)) m⟩
  · rw [k ((s.mono g.le).incl_zeros v α ε) (s.zeros v α ε), zeros]; exact c.kernel _ _ _
  · rw [k ((s.mono g.le).incl_polys v y) (s.polys v y), polys]; exact c.polys _
  · rw [k ((s.mono g.le).incl_mulBy v w α ε) (s.mulBy v w α ε), mulBy]; exact c.oper (.mul (.root (.adm α)))

theorem liouville_of_ground {ℬ : Line τ N.lin} {𝓕 : Functions ℬ} {I : Type} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] (V : ∀ i, Place 𝓕 (K i))
    {l : Filter I} (h : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : Ω.Sub ι}, E X → ∀ s > 0,
      Tendsto (fun i => test s f ((V i).emb (N.toLin X))) l (𝓝 (rk (X.map f)))) : Liouville V l := by
  have := isRich_lin_of_galois g rich
  intro _ _ _ _ _
  refine liouville V fun f X s p => Metric.tendsto_nhds.2 fun ε q => ?_
  obtain ⟨_, _, _, _, Y, f', C, y, -, e⟩ := GaloisValuations.loss f g rich (N.incl_mem X) (half_pos q)
  have := ((h f' y s p).const_sub (rk (Y.map f'))).const_mul C
  rw [sub_self, mul_zero] at this
  filter_upwards [this.eventually_lt_const (half_pos q)] with i b
  have a := e (.ofLin (V i).emb) s p; have c := test_le_rk_map f ((V i).emb X) p
  simp only [PartialFieldEmb.ofLin_apply, SubField.toLin_incl, ← Hom.map_map, Emb.rk_eq] at a c
  exact abs_lt.2 (by constructor <;> linarith)

end RankTwoForms.Leaf
