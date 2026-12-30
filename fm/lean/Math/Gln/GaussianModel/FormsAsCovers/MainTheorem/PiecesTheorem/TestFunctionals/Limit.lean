import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.SubspaceLimits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.ModuleExtension
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.NearlyRegularQuotient
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Limit.Main

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Filter Topology GenericFibreTheory.Rational Tests.Limit
open Transport.Frame (points toPoints rowModuleFunctor length_points_obj erank_points)
open Language.Thick (coh len_coh rank_eq_erank)
open FormsAsCovers.Rate.Fast FormsAsCovers.Summit.Diagonal
open scoped NNReal ENNReal
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} {𝔸 : Axes 𝒜 r}
  {I : Type} {R : I → Type} [∀ i, Ring (R i)] [∀ i, BigLength (R i)] {U : Ultrafilter I} {c : I → ℝ≥0} {L : Lim R U c}

variable (L) in
structure Sees (X : Fam R) : Prop where
  small : Diagonal.PartialClassEmbedding.Sees L X
  bounded : ∃ m : ℝ≥0, ∀ᶠ i in U, c i * elen (X i) ≤ m

theorem Sees.finite {X : Fam R} : Sees L X → elen (L.Φ.obj X) ≠ ∞ := fun ⟨s, _, l⟩ =>
  ne_top_of_le_ne_top ENNReal.coe_ne_top (le_of_tendsto (L.tendsto s ENNReal.coe_ne_top l) l)

theorem Sees.tendsto {X Y : Fam R} (h : Sees L Y) (f : X ⟶ Y) : Tendsto (fun i => c i * (erank (f i)).toReal) U (𝓝 (erank (L.Φ.map f)).toReal) := by
  obtain ⟨m, l⟩ := h.bounded
  have := h.small.tendsto (Z := fun i => (f i).hom.range) (Z' := fun _ => ⊥) (x := m) (l.mono fun i l => by grw [← Diagonal.PartialClassEmbedding.erank_eq, imageLength_le_tgt, l])
  simp only [Diagonal.PartialClassEmbedding.lim_range, Diagonal.PartialClassEmbedding.lim_bot, ← Diagonal.PartialClassEmbedding.erank_eq] at this
  simpa [Function.comp_def] using (ENNReal.tendsto_toReal (ne_top_of_le_ne_top h.finite (imageLength_le_tgt _))).comp this

variable {M M' : ∀ i, GrMod 𝒜 (Spaces (R i))}

variable (M) in
abbrev family : GrMod 𝒜 (Fam R) := piMod fun i => (rowModuleFunctor (R i) 𝒜).obj (M i)

variable (L M) in
def Measures : Prop := ∀ a, Sees L ((family M).obj a)

theorem eventually_measures (b : ∀ a, ∃ m : ℝ, ∀ᶠ i in U, c i * len ((M i).obj a) ≤ m) : ∀ᶠ L in big R U c, Measures L M :=
  (Diagonal.PartialClassEmbedding.eventually_sees (family M).obj).mono fun _ s a => let ⟨m, l⟩ := b a; ⟨s a, m.toNNReal, l.mono fun i l => le_of_eq_of_le
    (by rw [ENNReal.ofReal_mul (c i).coe_nonneg, ENNReal.ofReal_coe_nnreal]; exact congrArg _ (length_points_obj _)) (ENNReal.ofReal_le_ofReal l)⟩

namespace Measures
variable (h : Measures L M) (k : Measures L M')

def mod : GrMod 𝒜 (Spaces L.S) := toSpaces.obj ⟨(family M).map L.Φ, fun a => (h a).finite⟩

def map (f : ∀ i, M i ⟶ M' i) : h.mod ⟶ k.mod := toSpaces.map <| ObjectProperty.homMk <| (GrMod.mapCoefficientsFunctor 𝒜 L.Φ).map (X := family M) (Y := family M')
  ⟨fun a i => ((rowModuleFunctor (R i) 𝒜).map (f i)).app a, fun a b x => funext fun i => ((rowModuleFunctor (R i) 𝒜).map (f i)).comm a b x⟩

theorem tendsto_act (a b s) : Tendsto (fun i => c i * rank ((M i).act a b s)) U (𝓝 (rank (h.mod.act a b s))) := by
  rw [rank_eq_erank (h.mod.act a b s) (L.Φ.map ((family M).act a b s)) (.refl _)]
  exact ((h b).tendsto _).congr fun i => congrArg _ ((congrArg _ (erank_points ((M i).act a b s))).trans (ENNReal.toReal_ofReal (len_nonneg _)))

theorem tendsto_map (f : ∀ i, M i ⟶ M' i) (a) : Tendsto (fun i => c i * rank ((f i).app a)) U (𝓝 (rank ((h.map k f).app a))) := by
  rw [rank_eq_erank ((h.map k f).app a) (L.Φ.map (X := (family M).obj a) (Y := (family M').obj a) fun i => ((rowModuleFunctor (R i) 𝒜).map (f i)).app a) (.refl _)]
  exact ((k a).tendsto _).congr fun i => congrArg _ ((congrArg _ (erank_points ((f i).app a))).trans (ENNReal.toReal_ofReal (len_nonneg _)))

theorem tendsto_len (a) : Tendsto (fun i => c i * len ((M i).obj a)) U (𝓝 (len (h.mod.obj a))) := by simpa using h.tendsto_act a a 1

theorem tendsto_loss (a b s) : Tendsto (fun i => c i * isoError ((M i).act a b s)) U (𝓝 (isoError (h.mod.act a b s))) := by
  simp only [isoError_eq]; exact (((h.tendsto_len a).add (h.tendsto_len b)).sub ((h.tendsto_act a b s).const_mul 2)).congr fun _ => by ring

theorem tendsto_error (f : ∀ i, M i ⟶ M' i) (a) : Tendsto (fun i => c i * isoError ((f i).app a)) U (𝓝 (isoError ((h.map k f).app a))) := by
  simp only [isoError_eq]; exact (((h.tendsto_len a).add (k.tendsto_len a)).sub ((h.tendsto_map k f a).const_mul 2)).congr fun _ => by ring

end Measures

theorem eventually_coh {E : ∀ i, 𝔸.Mod (R i)} {N : ∀ L : Lim R U c, 𝔸.Large L.S} (h : Tends (fun i => (E i).obj) N) (j : ℤ) :
    ∀ᶠ L in big R U c, ∀ fin (k : Measures L fun i => coh j (E i)), Nonempty (coh j (⟨N L, fin⟩ : 𝔸.Mod L.S) ≅ k.mod) := by
  obtain ⟨X, l, e, n⟩ := h
  filter_upwards [n, Diagonal.PartialClassEmbedding.eventually_sees (X.as.homology j).obj] with L ⟨n⟩ small fin k
  have rows {S : Type} [Ring S] [BigLength S] (F : Fam R ⥤ ModuleCat.{0} S) [F.Additive] [F.PreservesHomology] (Q : 𝔸.Mod S) (e : (Tests.Limit.value 𝔸 F).obj X ≅ Q.obj) :
      ∃ u, Nonempty (coh j Q ≅ toSpaces.obj ⟨(X.as.homology j).map F, u⟩) := by
    have := F.preservesFiniteLimits_of_preservesHomology; have := F.preservesFiniteColimits_of_preservesHomology
    obtain ⟨u, ⟨e⟩⟩ := Models.rows (X := Q) ⟨⟨e.symm⟩, l F⟩ j
    have i := (X.as.sc j).mapHomologyIso (GrMod.mapCoefficientsFunctor 𝒜 F)
    exact ⟨fun a => (objectLength_congr ((GrMod.eval _ _ a).mapIso i)).symm.trans_ne (u a), ⟨e ≪≫ toSpaces.mapIso (ObjectProperty.isoMk _ i)⟩⟩
  obtain ⟨u, e⟩ := Classical.skolem.1 fun i => rows (Tests.Limit.ev R i) (E i) (e i).some
  obtain ⟨v, ⟨n⟩⟩ := rows L.Φ ⟨_, fin⟩ n
  let p (i) : (X.as.homology j).map (Tests.Limit.ev R i) ⟶ (rowModuleFunctor (R i) 𝒜).obj (toSpaces.obj ⟨_, u i⟩) :=
    ⟨fun _ => (toPoints (R i)).app _, fun _ _ _ => (toPoints (R i)).naturality _⟩
  let q : X.as.homology j ⟶ family fun i => coh j (E i) :=
    ⟨fun a i => (p i ≫ (rowModuleFunctor _ 𝒜).map (e i).some.inv).app a, fun a b x => funext fun i => (p i ≫ (rowModuleFunctor _ 𝒜).map (e i).some.inv).comm a b x⟩
  let φ : toSpaces.obj ⟨_, v⟩ ⟶ k.mod := toSpaces.map (ObjectProperty.homMk ((GrMod.mapCoefficientsFunctor 𝒜 L.Φ).map q))
  have : IsIso φ := (GrMod.isIso_iff _).2 fun a => isoError_eq_zero_iff.1 <| by
    have x (i) : erank (q.app a i) = elen ((X.as.homology j).obj a i) := (imageLength_comp_mono ((p i).app a) _).trans <| by
      let p := (toPoints (R i)).app ((X.as.homology j).obj a i)
      have k := Frame.elen_kernel_add_erank p
      rwa [show elen (kernel p) = 0 from ((ObjectProperty.SerreClassLocalization.isIso_map_iff (toQuot _) (BigLength.null _) p).1 inferInstance).1, zero_add] at k
    have y (i) : len ((coh j (E i)).obj a) = (elen ((X.as.homology j).obj a i)).toReal := len_congr ((GrMod.eval _ _ a).mapIso (e i).some)
    have s : Sees L ((X.as.homology j).obj a) := ⟨small a, (k a).2.imp fun _ l => l.mono fun i => le_of_eq_of_le
      (congrArg _ ((length_points_obj _).trans ((congrArg _ (y i)).trans (ENNReal.ofReal_toReal (u i a)))).symm)⟩
    have t := (k a).tendsto (q.app a)
    simp only [x] at t
    rw [isoError_eq, rank_eq_erank (φ.app a) (L.Φ.map (q.app a)) (.refl _), two_mul, sub_eq_zero]
    exact congrArg₂ _ (tendsto_nhds_unique (a := (elen (L.Φ.obj _)).toReal) (by simpa [imageLength_of_epi] using s.tendsto (𝟙 _)) t)
      (tendsto_nhds_unique (by simpa only [y] using k.tendsto_len a) t)
  exact ⟨n ≪≫ asIso φ⟩

end FormsAsCovers.Summit.Generic
