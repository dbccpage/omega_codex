import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.Twist
import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.Diagonal
import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.SpecialPointApproximation
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.PositionLaw
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Fibre.Main

noncomputable section
namespace SteinbergForms.Canonical.Approach
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology
open SteinbergRankThree.Datum (ℓ)
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E']
  [Tensor Fn] [Complete Fn] {𝔰 : Scope C E} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜₀ : Model 𝔰} {𝓜 : 𝓕.Framed} {T : Legs.Tower C.N}
  {X : Base 𝓜₀ 𝓜 T} {𝒱 : Ultrafilter ℕ} [SteinbergRankThree.Datum] (A : Approach X 𝒱) {ι κ : Type} [Finite ι] [Finite κ] {s : Φ}

abbrev frob : C.Z := (A.γ * A.G.z * A.γ⁻¹) ^ A.kind

abbrev pos (i) (y : (A.fibre i).Y.Pt) : Position := Types.place A.G.c (Graph.position A.kind (A.fibre i).Y (A.M i) y)

theorem M_pos (i) : 0 < A.M i := one_pos.trans_le (A.one_le i)

theorem onCircle (i) : Graph.Circle (uiter (hyperfilter ℕ) (A.fibre i).P.inner) (fun k => (SteinbergRankThree.Datum.ℓ : ℚ_[SteinbergRankThree.Datum.ℓ])⁻¹ ^ A.kind • (A.fibre i).pt ((A.fibre i).out k)) (A.M i) :=
  have h := (A.circle i).circle (out := id) fun _ => tendsto_id
  ⟨(h.1.and (A.fibre i).pt_out).mono fun _ h => by simpa [h.2, NeZero.ne] using h.1, fun x => ((h.2 x).and (A.fibre i).pt_out).mono fun _ h => by simpa [h.2, NeZero.ne] using h.1⟩

@[irreducible] def field : ValuedProd 𝒱 (fun i => (A.fibre i).P.V.K) A.M :=
  have : Unbounded (𝒱 : Filter ℕ) := .of_tendsto A.big; (exists_valuedProd 𝒱 _ (.of_forall A.M_pos)).choose

def emb : SitedFieldEmbedding T.K A.field.K := (A.diagonal A.field).choose

theorem isDiagonal : Sheets.IsDiagonal T.second T.first.old A.emb := (A.diagonal A.field).choose_spec.1

theorem emb_eq (B : T.K.Sub ι) : A.emb B = A.field.lim fun i => (A.fibre i).b.emb B := (A.diagonal A.field).choose_spec.2 B

def Aims (s : Φ) : Prop := (X.L.proj s).1.1.2 * A.frob = (X.L.proj s).1.1.1

variable {A} in
theorem Aims.exists_emb (h : A.Aims s) : ∃ g : SitedFieldEmbedding T.K T.K, Sheets.IsDiagonal T.second T.first.old (A.emb.comp g) ∧
    g.comp T.scalars = T.scalars ∧ ∀ {ι : Type} [Finite ι] (B : E'.Sub ι), T.second.act A.frob (X.u (𝓕.base s B)) = g (X.u B) := by
  obtain ⟨g, e, c, o⟩ := X.base s
  replace c {ι : Type} [Finite ι] (B : T.K₁.Sub ι) : g (T.second.const B) = _ := congr($c B)
  exact ⟨.comp (T.second.act A.frob) g, A.isDiagonal.both (a := T.first.act (X.L.proj s).1.1.1) (SitedFieldEmbedding.ext (by simp [c])) fun m =>
    ⟨by rw [SitedFieldEmbedding.comp_apply, o m, T.second.act_original _ (C.N.act.mem _ m), ← C.N.act.mul_apply _ _ m, h], T.first.act_original _ m⟩, SitedFieldEmbedding.ext (by simp [c]),
    fun B => by rw [X.ext.base_eq]; exact congrArg _ congr($e B)⟩

structure Limit where
  {I : Type}
  [countable : Countable I]
  {𝒰 : Ultrafilter I}
  π : I → ℕ
  tendsto : Tendsto π 𝒰 𝒱
  large (i) : 4 ≤ A.M (π i)
  c : ℝ
  c_pos : 0 < c
  V : ValuedProd 𝒰 (fun i => (A.fibre (π i)).P.V.K) fun i => c * A.M (π i)
  scaled : SteinbergRankThree.Limit.Scaled V

namespace Limit
attribute [instance] countable
variable {A} (L : A.Limit)

instance : Unbounded (L.𝒰 : Filter L.I) := .of_tendsto (A.big.comp L.tendsto)

abbrev sequence : Sequence n L.V := ⟨L.scaled, fun i => (A.fibre (L.π i)).Y.toFibre, 1, fun _ => Filling.Filled.unit_eq _, _, fun _ => funext (Filling.Filled.dim_eq _)⟩

@[irreducible] def fibre : L.sequence.Limit := L.sequence.limit

def emb : SitedFieldEmbedding T.K L.V.K := (Sheets.exists_emb_lim A.emb_eq L.tendsto L.c_pos L.V).choose

theorem emb_eq (B : T.K.Sub ι) : L.emb B = L.V.lim fun i => (A.fibre (L.π i)).b.emb B := ((Sheets.exists_emb_lim A.emb_eq L.tendsto L.c_pos L.V).choose_spec B).1

theorem test_emb (B) (f : GaussianFoundations.Mat ι κ) {θ} (p : 0 < θ) : test θ f (L.emb B) = test (θ * L.c) f (A.emb B) :=
  ((Sheets.exists_emb_lim A.emb_eq L.tendsto L.c_pos L.V).choose_spec B).2 f θ p

@[simps emb mean] def gauss : Gauss L.V.K Position L.fibre.Pt 𝓕.const where
  emb := (L.emb.comp (T.second.act A.frob)).comp X.u
  mean := L.fibre.gauss.mean
  pos x := (L.𝒰.map fun i => A.pos _ (L.fibre.pt x i)).lim
  val x := L.V.point.comp (SitedFieldEmbedding.ulim L.𝒰 fun i => (A.fibre (L.π i)).map (L.fibre.pt x i)).toPoint
  val_const x _ _ B := .trans (b := L.V.lim fun i => (A.fibre (L.π i)).map (L.fibre.pt x i) (𝓕.const B)) (by simp [ValuedLimit.lim])
    ((congrArg L.V.lim (funext fun _ => congr($(FilledFibreOverMultiple.map_const ..) B))).trans (L.emb_eq _).symm)

theorem val_eq (x) (B : Fn.Sub ι) : L.gauss.val x B = L.V.lim fun i => (A.fibre (L.π i)).map (L.fibre.pt x i) B := by simp [gauss, ValuedLimit.lim]

theorem tendsto_pos (x) : Tendsto (fun i => A.pos _ (L.fibre.pt x i)) L.𝒰 (𝓝 (L.gauss.pos x)) := Ultrafilter.le_nhds_lim (L.𝒰.map _)

theorem law (f : C(Position, ℝ)) : L.fibre.gauss.mean (f <| L.gauss.pos ·) = ∫ q, f q ∂Position.haar :=
  Types.law (Y := fun i => (A.fibre (L.π i)).Y) (A.fibre 0).tubular.big (A.big.comp L.tendsto) (fun _ => (A.fibre _).tubular.bumps) (fun _ => A.onCircle _)
    L.fibre.mean_eq L.tendsto_pos f

theorem rk_val (x) (B : Fn.Sub ι) : rk (L.gauss.val x B) = rk B := by
  rw [val_eq]; exact tendsto_nhds_unique (L.V.tendsto_rk _) (by simpa only [Emb.rk_eq] using tendsto_const_nhds)

end Limit

variable [𝓜.S.Generating]

theorem exists_mapping (i) : ∃ f : Mapping 𝓜 (A.fibre i).Y.toric A.width, (∀ y, f.map y = (A.fibre i).map y) ∧ f.φ.act = Filling.Map.toModel A.G.c := by
  obtain ⟨_, ⟨φ, σ, e, a, rfl⟩, p, w⟩ := A.pulls i
  exact ⟨⟨φ, σ, _, (A.fibre i).flags, p, w⟩, e, a⟩

abbrev widths (s : Φ) : Width →L[ℝ] Width := A.width.comp (.mul ℝ _ (𝓕.scaling s).scale)

variable [IsRich Fn]

def mapping (s i) : Mapping 𝓜 (A.fibre i).Y.toric (A.widths s) := have := X.smooth; (A.exists_mapping i).choose.twist rfl X.dense s

@[simp] theorem map_mapping (s i y) : (A.mapping s i).map y = ((A.fibre i).map y).comp (𝓕.act s) :=
  (Functions.Point.emb_twist ..).trans (congrArg (SitedFieldEmbedding.comp · _) ((A.exists_mapping i).choose_spec.1 y))

theorem act_mapping (s i g) : (A.mapping s i).φ.act g = (𝓕.scaling s).aut.symm (Filling.Map.toModel A.G.c g) :=
  congrArg (𝓕.scaling s).aut.symm congr($((A.exists_mapping i).choose_spec.2) g)

omit [𝓜.S.Generating] [IsRich Fn] in
theorem continuous_toModel : Continuous (Filling.Map.toModel A.G.c) := Full.isOpenQuotientMap_toGc.continuous.comp A.G.c.continuous_lift

end SteinbergForms.Canonical.Approach
