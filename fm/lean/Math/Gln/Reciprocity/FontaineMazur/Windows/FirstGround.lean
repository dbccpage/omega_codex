import Gln.Reciprocity.FontaineMazur.Model.Main
import Gln.Reciprocity.FontaineMazur.Registers.EntropyCone

open Filter Topology NumberField IsDedekindDomain Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Window

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ α β : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P F}

structure _root_.FontaineMazurTheory.Receives.KeepsRegisters (R : Receives G.toBundle V X) : Prop where
  perm : ∀ (g : LocalPerm) (x : X) [IsCentered x], R.point (g • x) = g • R.point x
  const : ∀ z, R.point (EntropyCone.point X z) = Registers.point z
  onSites : ∀ (x : X) [IsCentered x] {I}, DependsOnVar x (pattern I) → G.OnSites (R.point x)

open ParabolicBundle EuclideanCone.Ultralimit in
theorem eventually_smul_eq_rename [X.toGaussianModel.IsGenerated] (f : ℕ ↪ ℕ) {x : ℝ≥0 → X}
    (hx : IsGeneratedPath (fun z => (ofConst _ (X.filtration z) : X)) x) :
    ∀ᶠ g in relabelFilter f, g • x 1 = (x 1).map fun _ => (Model.rename X.toGaussianModel f).mapFiltration := by
  have rep {y} {ξ : X} (h : Represents y ξ) := h.map (K := 1) (f := fun _ => (Model.rename X.toGaussianModel f).mapFiltration)
    (fun _ => RealFiltration.lipschitzWith_map _) fun _ => RealFiltration.map_zero _
  induction hx with
  | ray z =>
    obtain ⟨p, ξ, rfl⟩ := z.exists_eq
    filter_upwards [Model.eventually_smul_frame f p ξ] with g eq
    simp only [one_smul]
    exact ((Represents.const _).group_smul g).unique (rep (.const _)) fun _ => RealFiltration.ext fun a =>
      (Model.smul_step _ g _ a).trans (eq ▸ (Model.rename_step _ f p ξ a).symm)
  | smul b _ ih =>
    filter_upwards [ih] with g eq
    rw [Pi.smul_apply, smul_comm, eq]
    exact ((rep (represents_out _)).smul b).unique (rep ((represents_out _).smul b)) fun _ => (RealFiltration.map_smul ..).symm
  | fibre _ _ ih =>
    filter_upwards [eventually_all.2 ih] with g eq
    simp only [smul_harderNarasimhanFibre, eq]
    simp only [harderNarasimhanFibre, LimitBundleFiltration.fibre_eq_limitFibre]
    exact limitFibre_harderNarasimhanFiltration₂_eq_map _ _ _ (Model.rename X.toGaussianModel f) rfl fun _ => rfl

open Model in
theorem _root_.FontaineMazurTheory.Model.Realises.keepsRegisters {T : Tower} {G : Ground Λ} [G.Perms] {φ : DepthHom T.Λ Λ} (J : Realises T G φ)
    {K : Type} [Field K] [NumberField K] {τ : K →+* AlgebraicClosure ℚ} {Y : AdelicModel K} (R₀ : TowerReading T τ Y)
    {σ : F →+* AlgebraicClosure ℚ} (R : TowerReading T σ X.toAdelicModel) :
    letI := J.registers R₀; (J.families R).toReceives.KeepsRegisters := by
  let _ := J.registers R₀
  have perm (g : LocalPerm) (x : X) [IsCentered x] : (J.families R).point (g • x) = g • (J.families R).point x :=
    (J.families R).point_smul (e := G.perm g) (fun _ _ => J.families_smul R g) x
  refine ⟨perm, fun z => (J.families R).point_ofConst fun a => ⟨(J.families_const R _).1, congrArg J.sub (T.lim_congr ?_)⟩, fun x hx _ _ => ?_⟩
  · filter_upwards [R.eventually, R₀.eventually] with k ⟨_, e, _, h⟩ ⟨_, e', _, h'⟩
    rw [h, h']
    simpa only [GaussianModel.step, neg_neg] using (e.app_step (z, -a)).trans (e'.app_step (z, -a)).symm
  refine Ground.isClosed_onSites.closure_subset (Metric.mem_closure_iff.2 fun ε pos => ?_)
  obtain ⟨_, ⟨y, hy, rfl⟩, near⟩ := Metric.mem_closure_iff.1 hx.mem ε pos
  have : IsCentered (y 1) := ⟨hy.mem_centeredPoints⟩
  refine ⟨(J.families R).point (y 1), Ground.onSites_of_eventually fun f => ?_, ((J.families R).toReceives.dist_eq x (y 1)).trans_lt near⟩
  filter_upwards [eventually_smul_eq_rename f hy] with g eq
  rw [← perm, eq]
  refine (((J.families R).converges (y 1)).map (f := (G.rename f).hom) ?_).point_eq
  exact fun _ _ => J.families_rename R f

theorem exists_firstGround_keepsRegisters : ∃ (Λ : DepthSpace) (G : Ground Λ) (V : Places Λ) (_ : Registers G),
    ∀ (F : Type) [Field F] [NumberField F] (σ : F →+* AlgebraicClosure ℚ),
      ∃ (X : FiltrationCone F) (R : Receives G.toBundle (V.field σ) X), R.KeepsRegisters := by
  obtain ⟨T⟩ := Model.nonempty_tower
  obtain ⟨Λ, G, _, φ, ⟨J⟩⟩ := T.exists_realises
  obtain ⟨_, -, ⟨R₀⟩⟩ := T.exists_isGood_towerReading (Rat.castHom _)
  refine ⟨Λ, G, T.places.map φ, J.registers R₀, fun F _ _ σ => ?_⟩
  obtain ⟨X, -, ⟨R⟩⟩ := T.exists_isGood_towerReading σ
  exact ⟨⟨X⟩, _, J.keepsRegisters (X := ⟨X⟩) R₀ R⟩

end FontaineMazurTheory.Window
