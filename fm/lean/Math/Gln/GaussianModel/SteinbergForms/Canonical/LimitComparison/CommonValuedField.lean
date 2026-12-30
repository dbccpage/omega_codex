import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.SmallOrderIdeals
import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.LimitSymmetry
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.DistinctResidues

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology MeasureTheory
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E']
  [Tensor Fn] [Complete Fn] {𝔰 : Scope C E} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜₀ : Model 𝔰} {𝓜 : 𝓕.Framed} {T : Legs.Tower C.N}
  {X : Base 𝓜₀ 𝓜 T} {𝒱 : Ultrafilter ℕ} {ι κ : Type} [Finite ι] [Finite κ]

namespace Approach
variable [SteinbergRankThree.Datum] (A : Approach X 𝒱)

theorem exists_limit {S} (m : S ∈ 𝒱) {c} (p : 0 < c) : ∃ L : A.Limit, L.c = c ∧ ∀ i, L.π i ∈ S := by
  classical
  have h := (A.big.eventually_ge_atTop 4).and m
  obtain ⟨k, good⟩ := h.exists
  let π (i) := if 4 ≤ A.M i ∧ i ∈ S then i else k
  have all (i) : 4 ≤ A.M (π i) ∧ π i ∈ S := by unfold π; split; exacts [‹_›, good]
  have : Unbounded (𝒱 : Filter ℕ) := .of_tendsto A.big
  have pos (i) := mul_pos p (A.M_pos (π i))
  obtain ⟨V, s⟩ := exists_valuedProd 𝒱 (fun i => (A.fibre (π i)).P.V.K) (.of_forall pos)
  exact ⟨⟨π, tendsto_id.congr' (h.mono fun _ h => (ite_eq_left h).symm), (all · |>.1), c, p, V, pos, s⟩, rfl, (all · |>.2)⟩

variable {A} (L : A.Limit) (W : ValuedPow (hyperfilter ℕ) 1 L.V.K) [w : Filling.IsScaled W]

abbrev Limit.again : A.Limit :=
  .mk (𝒰 := uiter (hyperfilter ℕ) fun _ => L.𝒰) (L.π ·.2) (fun S m => (eventually_uiter (p := (L.π ·.2 ∈ S))).2 (.of_forall fun _ => L.tendsto m)) (fun _ => L.large _) L.c L.c_pos
    (Types.again L.V W) (Types.scaled_again L.scaled w.out)

theorem Limit.emb_again (B : T.K.Sub ι) : (L.again W).emb B = W.diag one_pos (L.emb B) := by rw [emb_eq, emb_eq]; exact Types.again_lim ..

theorem Limit.spread : Types.Spread (Types.Big T.K) L.V.K :=
  (Types.Residues.lim (fun i => (Types.residues_adic A.𝔊.K (A.S.τ.outer A.𝒲)).pow _ (A.fibre (L.π i)).regular.choose_spec) L.scaled).spread

end Approach

variable (X 𝒱) in
structure TransportedApproach where
  [datum : SteinbergRankThree.Datum]
  A : Approach X 𝒱
  s : Φ
  f : Position ≃ₜ Position
  law : MeasurePreserving f Position.haar Position.haar
  shift : ∃ δ y, ∀ g, f (.of g) = .of (G.conj (Alg.unitOf FullAdeleRing δ) g * y)

namespace TransportedApproach
variable (R : TransportedApproach X 𝒱)

abbrev twist (r : Φ) : TransportedApproach X 𝒱 := { R with s := r * R.s }

abbrev Limit := letI := R.datum; R.A.Limit

abbrev Sees {α : Sort*} (f : Position → α) : Prop := letI := R.datum; R.A.Sees (f <| R.f.symm ·)

variable {R} (L : R.Limit)

abbrev Limit.chart : Chart n := letI := R.datum; Approach.Limit.chart L R.s

abbrev Limit.gauss : Gauss L.chart.K Position L.chart.Pt 𝓕.const := letI := R.datum; (Approach.Limit.gauss L).twist R.s R.f

abbrev Limit.In (S : Set ℕ) : Prop := letI := R.datum; ∀ i, L.π i ∈ S

theorem Limit.law (f : C(Position, ℝ)) : L.gauss.mean (f <| L.gauss.pos ·) = ∫ q, f q ∂Position.haar := letI := R.datum
  (Approach.Limit.law L (f.comp R.f.symm)).trans ((R.law.symm R.f.toMeasurableEquiv).integral_comp' _)

variable (R : Bool → TransportedApproach X 𝒱)

structure Linked : Prop where
  aims : ∃ r, ∀ p, letI := (R p).datum; (R p).A.Aims (r * (R p).s)
  sampled (L : ∀ p, (R p).Limit) : Sampled X.coord (L · |>.gauss)
  form : ∃ f : C(Position, ℂ), (∀ p, (R p).Sees f) ∧ ∃ a b, f a ≠ f b

variable {R}

theorem Linked.twist (h : Linked R) (r) : Linked (R · |>.twist r) :=
  ⟨let ⟨t, k⟩ := h.aims; ⟨t * r⁻¹, by simpa [mul_assoc] using k⟩, fun L => X.sampled (h.sampled L) r (.refl _), h.form⟩

structure Ground (L : ∀ p, (R p).Limit) where
  F : Lin
  [tensor : Tensor F]
  [valued : ValuedField F]
  incl : SitedFieldEmbedding E' F
  emb (p) : SitedFieldEmbedding F (L p).chart.K
  comm (p) : (emb p).comp incl = (L p).gauss.emb
  scales (p) : IsScalingEmbedding (emb p) 1
  flips : Flips 𝓕.const incl

attribute [instance] Ground.tensor Ground.valued

set_option maxHeartbeats 600000 in
theorem Linked.exists_ground [IsRich E'] [IsRich Fn] (h : Linked R) {S : Bool → _} (m : ∀ p, S p ∈ 𝒱) :
    ∃ L : ∀ p, (R p).Limit, (∀ p, (L p).In (S p)) ∧ (letI := (R true).datum; (L true).c) = 1 ∧ Nonempty (Ground L) := by
  obtain ⟨r, aims⟩ := h.aims
  choose g diag fix eq using fun p => letI := (R p).datum; (aims p).exists_emb
  have this (p) : ∃ c > 0, (p = true → c = 1) ∧ ∀ ⦃θ : ℝ⦄, 0 < θ → ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) B,
      (letI := (R true).datum; test θ f ((R true).A.emb (g true B))) = letI := (R p).datum; test (θ * c) f ((R p).A.emb (g p B)) := by
    cases p; exacts [((diag false).proportional (diag true)).imp fun _ h => ⟨h.1, nofun, h.2⟩, ⟨1, by simp⟩]
  choose c pos one same using this
  choose L e sub using fun p => letI := (R p).datum; (R p).A.exists_limit (m p) (pos p)
  choose W w using fun p => letI := (R p).datum; Filling.exists_isScaled (𝒰 := hyperfilter ℕ) (K := (L p).V.K)
  let x (p) := letI := (R p).datum; (L p).emb.comp (g p)
  have tests (p) {ι κ : Type} [Finite ι] [Finite κ] (f : GaussianFoundations.Mat ι κ) (B) {θ} (z : 0 < θ) : test θ f (x p B) = _ :=
    letI := (R p).datum; ((L p).test_emb _ f z).trans (e p ▸ (same p z f B).symm)
  let := (R true).datum
  obtain ⟨i, res⟩ := Sheets.Valuations.exists_residue (j := (x true).comp T.scalars) fun θ z _ _ _ _ f B =>
    (tests true f _ z).trans (((diag true).1 z f (T.first.const B)).trans (by simp only [← Hom.map_map, Emb.rk_eq]))
  obtain ⟨F, _, _, j, y, const, k⟩ := Types.exists_common (e := x) (o := true) (fun f B _ z p q => (tests p f B z).trans (tests q f B z).symm)
    (fun p => letI := (R p).datum; (L p).spread) (fun δ z => by
      obtain ⟨d, p, k⟩ := (R true).A.isDiagonal.proportional (diag true)
      obtain ⟨f, B, a, pa, l⟩ := (R true).A.exists_jump (mul_pos z p)
      refine ⟨_, inferInstance, f, B, exists_lead (div_pos pa p) z ?_⟩
      rwa [tests _ _ _ z, tests _ _ _ (div_pos pa p), ← SitedFieldEmbedding.comp_apply, k z, k (div_pos pa p), div_mul_cancel₀ _ p.ne'])
    T.scalars.rich_range T.top_le_fieldPart_scalars (by
      rintro _ _ _ _ ⟨A, -, rfl⟩ ⟨B, -, rfl⟩
      exact (congrArg (red ·) (((x true).comp T.scalars).map_sup A B).symm).trans ((res _).trans ((i.map_sup A B).trans (congrArg₂ _ (res A) (res B)).symm))) W
  refine ⟨fun p => letI := (R p).datum; (L p).again (W p), fun p _ => sub p _, (e _).trans (one _ rfl), F, (j.comp X.u).comp (𝓕.base r⁻¹), y, fun p => SitedFieldEmbedding.ext fun _ _ B => ?_,
    (k · |>.1), ?_⟩
  · let := (R p).datum
    refine congr($((k p).2) _).trans (((L p).emb_again (W p) _).symm.trans (congrArg _ ((eq p _).symm.trans ?_)))
    rw [𝓕.base.mul_apply, show 𝓕.base r (𝓕.base r⁻¹ B) = B by simp]
  obtain ⟨k, le, rich, old⟩ := X.old
  refine ⟨k, rich, le_trans ?_ const, (𝓜.field_eq.ge.trans 𝓜.v.field_le_overfield_const).trans (Nullstellensatz.Constants.auxiliary_comparison <| 𝓜.const_eq.trans_le <|
    (SitedFieldEmbedding.range_le _).2 fun _ _ B => (rich.exchangeable_image_iff _).2 (old (X := B) trivial))⟩
  rintro _ _ _ ⟨B, m, rfl⟩
  obtain ⟨⟨Y, -, e⟩, g, a, b, -⟩ := And.intro (le m) (X.base r⁻¹)
  refine ⟨_, T.scalars.range_self Y, congrArg (j ·) (Eq.symm ?_)⟩
  rw [X.ext.base_eq]; exact congr($a B).trans ((congrArg (g ·) e.symm).trans (congr($b _).trans (by simp)))

end TransportedApproach
end SteinbergForms.Canonical
