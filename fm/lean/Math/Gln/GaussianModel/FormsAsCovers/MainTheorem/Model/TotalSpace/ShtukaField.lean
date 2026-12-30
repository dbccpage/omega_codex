import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.TotalSpace.CompositumCharts
import Gln.GaussianModel.FormsAsCovers.Cover.Model.Main

noncomputable section
namespace FormsAsCovers.Summit.Total
open GaussianFoundations GaussianFoundations.Galois Maass Filter Grand Grand.𝔸 FormsAsCovers.Graph FormsAsCovers.Powers FormsAsCovers.Period FormsAsCovers.Cover.Model NumberField
open GaussianFoundations.Laurent (Op OpHom)
open Grand.Variety (late)
open Over (Wide)
open scoped Grand.Volume

variable (L : Lin) [World L] [Arith L] (n : ℕ) [HasField n] [NeZero n]

structure Ground where
  B : Shtuka.Base
  x : B.Point L n
  y : B.Point L (base n)
  rational_x : IsRational x
  rational_y : IsRational y
  det : Joint.IsDet x y

instance : Nonempty (Ground L n) := let ⟨_, _, _, a, b, c⟩ := exists_rational L n; ⟨_, _, _, a, b, c⟩

structure Surface where
  F : CoverField L
  moderate : F.Moderate
  two : F.Two
  imitates : Imitates (.mk0 (2 : Fld n) two_ne_zero) atTop fun i => InvertibleMatrixClass.emb F.incl (two.x i)
  unit : (ℕ →₀ ℝ) → ℕ → InvertibleMatrixClass F.Sq
  isUnits : Volume.IsUnits F.sqScaling F.sqSizes late unit
  cauchy : ∀ h ∈ F.sqSizes, ∀ χ, h.matrixSizes.Agree (late.toFilter ×ˢ late.toFilter) (unit χ ·.1) (unit χ ·.2)
  steady : Over.IsSteady ((moderate.sqFactor two).adjoin (u := unit) isUnits cauchy) (.inr ..)

variable {L n} (𝓖 : Grand.Setting L n) (𝓗 : Grand.Setting L (base n)) (S : Surface L n)

abbrev Surface.factor : Powers.Factor := (S.moderate.sqFactor S.two).adjoin (u := S.unit) S.isUnits S.cauchy

structure Core where
  rank : 2 ≤ frank n
  uses : ∃ m, ∀ s ∈ 𝓖.sights, s.UsesOnly m
  ground : Ground L n
  count : (has 𝓖 𝓗 S.moderate S.imitates (u := S.unit) ground.x ground.y S.isUnits S.cauchy).Count

abbrev Exponents : Type := ∀ j, (Over.factors 𝓖 𝓗 S.factor j).E

abbrev exponent : Wide n →+ Exponents 𝓖 𝓗 S := Over.exponents 𝓖 𝓗 S.factor (.inr ..)

variable (n) in
def legs : (Fin 2 → ℚ) →ₗ[ℚ] Exponent n := Fintype.linearCombination ℚ ![anomalyExponent (JointVariety.two n), (anomalyExponent (JointVariety.two n)).exponentFieldMirror]

def parts : Exponents 𝓖 𝓗 S →ₗ[ℚ] Exponent n × Exponent (base n) × (Fin 2 → ℚ) × (ℕ →₀ ℝ) :=
  ⟨⟨fun v => (v (some true), v (some false), v none), fun _ _ => rfl⟩, fun _ _ => rfl⟩

def back : Exponents 𝓖 𝓗 S →+ Wide n :=
  (AddMonoidHom.mk' (fun w : Exponent n × Exponent (base n) × (Fin 2 → ℚ) × (ℕ →₀ ℝ) => (-((w.1 + legs n w.2.2.1, w.2.1), w.2.2.2) : Wide n)) fun a b => by
    rw [← neg_add, Prod.snd_add, Prod.snd_add, Prod.fst_add, Prod.fst_add, map_add, add_add_add_comm]; rfl).comp (parts 𝓖 𝓗 S).toAddMonoidHom

variable {𝓖 𝓗 S}

theorem parts_injective : Function.Injective (parts 𝓖 𝓗 S) := fun _ _ e =>
  funext fun | some true => congrArg (·.1) e | some false => congrArg (·.2.1) e | none => congrArg (·.2.2) e

@[simp] theorem parts_exponent (φ) : parts 𝓖 𝓗 S (exponent 𝓖 𝓗 S φ) = -(φ.1.1, φ.1.2, 0, φ.2) := rfl

@[simp] theorem back_exponent (φ) : back 𝓖 𝓗 S (exponent 𝓖 𝓗 S φ) = φ := by simp [back]

namespace Core
variable (T : Core 𝓖 𝓗 S)

abbrev variety : Over.Total 𝓖 𝓗 S.factor (.inr ..) := T.count.total

abbrev source : Source (2 * frank n - 1 + 1) where
  Ω := (host T.ground.x T.ground.y).lin
  k := (host T.ground.x T.ground.y).consts
  algebra := T.variety.algebra
  hard := .map ((host T.ground.x T.ground.y).const.codRestrict (host T.ground.x T.ground.y).consts fun _ _ => SitedFieldEmbedding.range_self _).toEmb
  J := Option Bool
  𝓕 := Over.factors 𝓖 𝓗 S.factor
  φ := (host T.ground.x T.ground.y).flow
  𝓚 := (has 𝓖 𝓗 S.moderate S.imitates (u := S.unit) T.ground.x T.ground.y S.isUnits S.cauchy).compositum
  R := T.count.R
  𝓢 := T.count.𝓢
  dim := T.count.dim.trans (congrArg _ Joined.two_mul_frank)

theorem sub_back_mem (v) : v - exponent 𝓖 𝓗 S (back 𝓖 𝓗 S v) ∈ Over.trivialUnits T.count.all := by
  choose a b p r same using (has 𝓖 𝓗 S.moderate S.imitates (u := S.unit) T.ground.x T.ground.y S.isUnits S.cauchy).share
  have (j : Fin 2) : ∃ w ∈ Over.trivialUnits T.count.all, parts 𝓖 𝓗 S w = (0, 0, Pi.single j 1, 0) - (![anomalyExponent (JointVariety.two n), (anomalyExponent (JointVariety.two n)).exponentFieldMirror] j, 0) :=
    ⟨_, Over.mem_trivialUnits fun _ => JointVariety.vol_add_shared _ T.count.𝓢 T.count.dim (i := some true) (j := none) (p j) (r j) (same j), rfl⟩
  choose w m e using this
  convert sum_mem (t := .univ) fun j _ => Submodule.smul_mem _ ((parts 𝓖 𝓗 S v).2.2.1 j) (m j) using 1
  apply parts_injective
  simp only [map_sub, map_sum, map_smul, e, parts_exponent, back, AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply, LinearMap.toAddMonoidHom_coe, legs, Fintype.linearCombination_apply]
  generalize parts 𝓖 𝓗 S v = u
  simp [funext_iff, Prod.ext_iff, add_comm]

theorem num_eq : T.source.numbers.num = (T.count.numbers.comap (back 𝓖 𝓗 S)).num := by
  suffices ∀ {m : ℕ} (k : T.count.𝓢.D = m), (Compositum.numbers _ T.count.𝓢 k).num = _ from this _
  intro m k
  obtain rfl : m = 2 * frank n := Nat.cast_injective (k.symm.trans T.count.dim)
  rw [JointVariety.comap_comap, ← Over.comap_congr (g := .id _) (g' := (exponent 𝓖 𝓗 S).comp (back 𝓖 𝓗 S)) T.sub_back_mem]
  exact LinearMap.ext fun z => by simp

variable [Subsingleton (InfinitePlace (Fld n))]

theorem exists_act : IsAdelic T.variety ∧ ∃ σ, Acts T.variety σ ∧
    ∀ {ι : Type} [Finite ι] (g t) (A : T.source.Ω.Sub ι), σ g (T.source.φ.emb t A) = T.source.φ.emb t (σ g A) := by
  obtain ⟨rank, _, ⟨B, x, y, a, b, det⟩, C⟩ := T
  obtain ⟨Γ, _, _, _, _, _, ⟨E⟩⟩ : IsGaloisExt (intField L) (Shtuka.Kbar L).field := (closedFlow L).isClosure.1
  have h := has 𝓖 𝓗 S.moderate S.imitates x y S.isUnits S.cauchy
  have k := acts E det rank C fun g => CoverField.ext_legs ((act (special E det g)).comp (h.compositum.emb none)) _ (fun _ _ _ => act_leg₁ _ (h.incl_emb none) rfl)
    fun _ _ X => act_leg₂ _ (h.incl_emb none) <| by
      rw [val_special, absDet_special, Real.log_one, Prod.snd_one, inv_one, E.one_apply (S.F.closure_incl X)]
      exact ((closedFlow L).zero (S.F.closure_incl X)).symm
  refine ⟨⟨fun _ _ X m => (Over.toField_legs x m).imp (h.same (some true) none) (h.same (some true) none), ⟨_, k⟩, fun g => ?_⟩, _, k, fun _ _ _ => act_scale ..⟩
  obtain ⟨γ, m⟩ := exists_fixing E a b det g
  exact ⟨E γ⁻¹, act ⟨_, m⟩, ⟨E.mem _, E.fixes _⟩, fun A => ⟨act (⟨_, m⟩ : symmetries E x y)⁻¹ A, (act_mul ..).symm.trans (by rw [mul_inv_cancel, act_one])⟩, act_left _ h,
    act_right _ h, fun _ => act_leg₁ _ (h.incl_emb none) rfl, act_leg₂ ⟨_, m⟩ (h.incl_emb none)⟩

theorem adelic : IsAdelic T.variety := T.exists_act.1

def act : Special n → SitedFieldEmbedding T.source.Ω T.source.Ω := T.exists_act.2.choose

theorem acts : Acts T.variety T.act := T.exists_act.2.choose_spec.1

theorem preserves (g) : Preserves T.source.𝓚 (T.act g) (moves 𝓖 𝓗 S.factor g) := ⟨T.acts.const g, T.exists_act.2.choose_spec.2 g, fun
  | some true => ⟨_, maps_act 𝓖 𝓖 ⟨_, restrictScalarsGL_mem n g.toGL⟩, T.acts.left g⟩ | some false => ⟨_, maps_id _, T.acts.right g⟩ | none => ⟨_, maps_id _, T.acts.third g⟩⟩

theorem act_inv {ι : Type} [Finite ι] (g) (A : T.source.Ω.Sub ι) : T.act g (T.act g⁻¹ A) = A := by rw [← T.acts.mul_apply, mul_inv_cancel, T.acts.one_apply]

def symmetry (g : Special n) : T.source.Hom T.source where
  emb := T.act g
  exp := each (moves 𝓖 𝓗 S.factor g)
  injective _ _ e := funext fun
    | some true => MulAction.injective (β := Exponent n) (resGL n g.toGL) (congrFun e (some true)) | some false => congrFun e (some false) | none => congrFun e none
  const _ := ⟨fun m => ⟨_, m, T.acts.const g m⟩, fun ⟨_, m, e⟩ => (T.acts.const g m).symm.trans e ▸ m⟩
  small := tendsto_image (T.act_inv g) one_pos fun M Λ l => by rw [one_mul]; exact T.acts.tail g M l
  mono := (T.preserves g).mono T.count.𝓢 (T.act_inv g) one_pos fun M Λ l => by rw [one_mul]; exact T.acts.tail g M l

end Core
end FormsAsCovers.Summit.Total
