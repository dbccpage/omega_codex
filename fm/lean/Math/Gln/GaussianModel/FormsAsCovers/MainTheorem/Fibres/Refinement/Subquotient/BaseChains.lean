import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.BaseMap
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.DegreeAlongLeg
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.ModelScalars
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.BigPoles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Gradings.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Wild.Base.LegPencils

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period Filter NumberField
open GaussianFoundations (Lin World)

section
variable {P P' P₀ : Type} {n d : ℕ} {c₀ : P₀ → Chain n} {c : P → Chain n} {c' : P' → Chain n} {ℓ : (P₀ → ℝ) → P → ℝ}

variable (c₀ c ℓ) in
def Follows : Prop := ∀ p, (∃ q, c p = c₀ q ∧ ∀ u, ℓ u p = u q) ∨ (c p).val = 0 ∧ ∀ u, ℓ u p = 0

theorem Follows.comp {ℓ'} (h : Follows c₀ c ℓ) (k : Follows c c' ℓ') : Follows c₀ c' (ℓ' ∘ ℓ) := fun p => by
  obtain ⟨q, e, l⟩ | k := k p
  exacts [by simpa only [Function.comp_apply, e, l] using h q, .inr ⟨k.1, fun _ => k.2 _⟩]

theorem follows_comp (ρ : P → P₀) : Follows c₀ (c₀ ∘ ρ) (· ∘ ρ) := fun p => .inl ⟨ρ p, rfl, fun _ => rfl⟩

theorem exists_exponent (f) : ∃ φ : Exponent n, ∀ c : Chain n, c.G f = c.val φ := (eq_or_ne n 0).elim (fun z => ⟨0, fun c => (c.dim_ne_zero z).elim⟩) fun z =>
  let ⟨_, _, _, h⟩ := Build.exists_exponent z 0; (h f).imp fun _ => And.right

theorem green_zero {c : Chain n} (z : c.val = 0) : c.G = 0 := LinearMap.ext fun f => let ⟨φ, e⟩ := exists_exponent f; (e c).trans congr($z φ)

variable [Divisors P] [Divisors P₀]

theorem Follows.isAbove [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {c₀ : P₀ → Chain (base n)} {c} {ℓ : (P₀ → ℝ) →ₗ[ℝ] P → ℝ} (h : Follows c₀ c ℓ)
    (unit : ∀ ⦃u⦄, u ∈ units P₀ → ℓ u ∈ units P) : IsAbove (n := base n) c₀ c ℓ := by
  have key (f : Chain (base n) → ℝ) (z : ∀ c : Chain (base n), c.val = 0 → c.G = 0 → c.fieldMirror.G = 0 → f c = 0) : ℓ (f ∘ c₀) = f ∘ c := funext fun p => by
    obtain ⟨q, e, l⟩ | ⟨e, l⟩ := h p
    · exact (l _).trans (congrArg f e.symm)
    exact (l _).trans (z _ e (green_zero e) (green_zero (AddMonoidHom.ext fun φ => by rw [Chain.fieldMirror_val, e]; rfl))).symm
  have z := key (·.z) fun c _ e _ => by simp [Chain.z, Chain.anomaly, e]
  refine ⟨(unit ·), fun l p => ?_, ⟨key (·.z / _) fun c _ e _ => by simp [Chain.z, Chain.anomaly, e], key (·.mirror.z) fun c _ _ e => ?_⟩,
    fun 𝔭 => key (Summit.Cover.leg id 𝔭) fun c _ e _ => by simp [Summit.Cover.leg, Chain.zFin, Chain.zp, Chain.anomaly, e],
    fun 𝔭 => key (leg₂ id 𝔭) fun c _ _ e => by simp [Summit.Cover.leg, Chain.zFin, Chain.zp, Chain.anomaly, e],
    fun W => key (band · W) fun c e _ _ => by simp [band, Summit.Finer.graph_eq_zero e], fun l p z => ?_⟩
  · obtain ⟨q, -, k⟩ | ⟨-, k⟩ := h p; exacts [(l q).trans (k _).ge, (k _).ge]
  · rw [← Chain.fieldMirror_z]; simp [Chain.z, Chain.anomaly, e]
  · obtain ⟨q, e, k⟩ | ⟨-, k⟩ := h p <;> rw [k, k]; exact l q (e ▸ z)

theorem hasUnits_atlas {P : Type} [Meets d P] {W : Counted P} (A : W.Atlas) : HasUnits A.model := fun u m ε pos => by
  obtain ⟨ψ, rfl⟩ := (W.mem_units u).1 m
  obtain ⟨n, χ, m, l⟩ := A.dense ψ ε pos
  exact ⟨n, ⟨χ, m⟩, l⟩

theorem HasUnits.over {X : Summit.Model P d} (h : HasUnits X) (Y : X.Over) : HasUnits Y.model := h

theorem HasUnits.line {X : Summit.Model P d} (h : HasUnits X) : HasUnits X.line := by
  intro v o ε pos
  obtain ⟨_, ⟨u, m, rfl⟩, _, k, rfl⟩ := Submodule.mem_sup.1 o
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 k
  obtain ⟨⟨n, φ, l⟩, q, k⟩ := And.intro (h u m ε pos) (exists_rat_near c pos)
  refine ⟨n, (φ, q), fun p => show |X.val n p.1 φ + q * p.2 - (u p.1 + c * p.2)| ≤ ε * (X.weak p.1 + |p.2|) from ?_⟩
  grw [add_sub_add_comm, abs_add_le, l, ← sub_mul, abs_mul, abs_sub_comm, k, mul_add]

end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (base n)} {S₀ S : Total.Surface L n} {T₀ : Total 𝓖 𝓗 S₀} {T : Total 𝓖 𝓗 S}

theorem hasUnits_square {h : T.HasSquare} {A B} (k : h.Above A B) : HasUnits k.model := by
  intro u m ε pos
  obtain ⟨φ, rfl⟩ := (Square.mem_units_paired T.counted.mem_units u).1 m
  choose j χ mem l using fun i => A.dense (φ i) ε pos
  refine ⟨Finset.univ.sup j, ∑ i, (k i _).exp ⟨χ i, A.mono (Finset.le_sup (Finset.mem_univ i)) (mem i)⟩, fun x => ?_⟩
  have := (Finset.abs_sum_le_sum_abs _ .univ).trans (Finset.sum_le_sum fun i _ => l i (Twin.π i x))
  rw [← Finset.mul_sum, Finset.sum_sub_distrib] at this
  exact le_of_eq_of_le (congrArg₂ (|· - ·|) ((map_sum ..).trans (Finset.sum_congr rfl fun i _ => Total.HasSquare.val_expo_eq_val_proj x i (χ i))) (by simp [Square.paired])) this

abbrev chainOf (B : T.counted.Base 1) (p : B.Place) : Chain (base n) := (T.place p.1).1.det

structure IsLow (B : T.counted.Base 1) : Prop where
  mem (φ χ) : ∃ ψ, ∀ p, B.val p ψ = (T.place p).1.det.val φ + Over.extra (T.place p).2 χ

open Far.Wild.Base (chained)

theorem isLow_toBase (a : T.IsFull) : IsLow (T.toBase a) := ⟨fun φ χ => ⟨_, (T.val_lowExp a · φ χ)⟩⟩

theorem isLow_chained (a : T.IsFull) : IsLow (chained T a) := ⟨(isLow_toBase a).1⟩

theorem isLow_link (f : T₀.Hom T) (a b) : IsLow (f.link a b).base := ⟨(isLow_toBase b).1⟩

theorem follows_pull (f : T₀.Hom T) : Follows (T₀.place · |>.1.det) (T.place · |>.1.det) f.pull := fun p => by
  by_cases z : Over.val (f.surface.place (T.place p)) = 0
  · exact .inr ⟨AddMonoidHom.ext fun φ => by simpa [Over.val, Pair.val] using congr($z ((0, φ), 0)), fun _ => dif_pos z⟩
  exact .inl ⟨_, congrArg (·.1.det) (f.exists_place p z).choose_spec.1.symm, fun _ => dif_neg z⟩

namespace IsLow
variable {B : T.counted.Base 1} (h : IsLow B)
include h

theorem follows : Follows (chainOf B) (T.place · |>.1.det) B.pull := fun p => B.cases p (fun q => .inl ⟨q, rfl, fun _ => Counted.Base.pull_val q⟩) fun q z =>
  .inr ⟨AddMonoidHom.ext fun φ => let ⟨ψ, e⟩ := h.mem φ 0; by simpa [Counted.Base.val_zero z] using (e q).symm, fun _ => Counted.Base.pull_zero z⟩

theorem unit (f) : (fun p => (chainOf B p).G f) ∈ units B.Place :=
  let ⟨φ, k⟩ := exists_exponent f; (h.mem φ 0).imp fun _ e => funext fun p => (e p.1).trans (by rw [map_zero, add_zero, k])

theorem extra (χ) : (fun p : B.Place => Over.extra (T.place p.1).2 χ) ∈ units B.Place := (h.mem 0 χ).imp fun _ e => funext fun p => by simpa using e p.1

theorem nonempty_bands {Z : GaussianFoundations.Flow} {W : GaussianFoundations.Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {C : LieCover Λ} {Fr bad} (k : C.IsUnder Fr bad T)
    (chains : IsChains (chainOf B)) :
    Nonempty (Summit.Cover.Bands (n := base n) C.R C.labels bad (C.q ∘ Fr) (chainOf B)) :=
  k (fun p : B.Place => (chainOf B p, (T.place p.1).2)) (fun p => (T.places.mem p.1).1.1) chains h.extra

end IsLow

theorem isChains_link (f : T₀.Hom T) (a b) : IsChains (chainOf (f.link a b).base) := by
  obtain ⟨k, C, l⟩ := (Far.Wild.Base.isChains T b).bound
  refine ⟨(T.places.dets.fixed ·.1), (isLow_link f a b).unit, k, |C|, fun φ p => ?_⟩
  have pos := mul_nonneg (abs_nonneg C) (φ.gauge_nonneg k)
  obtain ⟨q, e, same⟩ | ⟨z, -⟩ := (isLow_chained b).follows p.1
  · refine ((congrArg (|·.G φ|) e).trans_le (l φ q)).trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (φ.gauge_nonneg k)) (le_sup_of_le_left ?_) (majorant_pos q).le pos)
    exact (same majorant).ge.trans ((chained T b).cases p.1 (fun q => (Counted.Base.pull_val q).le) fun x z => (Counted.Base.pull_zero z).trans_le z.ge)
  rw [green_zero z]; exact abs_zero.trans_le (mul_nonneg pos (majorant_pos p).le)

def lowering (a : T.IsFull) : ((chained T a).Place → ℝ) →ₗ[ℝ] (T.toBase a).Place → ℝ := .funLeft ℝ ℝ Counted.Base.Place.val ∘ₗ (chained T a).pull

theorem lowering_val (a : T.IsFull) (ψ) : lowering a ((chained T a).counted.val · ψ) = ((T.toBase a).counted.val · ψ) :=
  funext fun p => congrFun (Counted.Base.descends_unit (B := chained T a) ψ).pull_eq p.1

theorem isAbove_of (a : T.IsFull) {P : Type} [Divisors P] {c} {ℓ : _ →ₗ[ℝ] P → ℝ} (h : Follows (chainOf (T.toBase a)) c ℓ)
    (unit : ∀ ψ, ℓ ((T.toBase a).counted.val · ψ) ∈ units P) : IsAbove (n := base n) (chainOf (chained T a)) c (ℓ ∘ₗ lowering a) :=
  Follows.isAbove (((isLow_chained a).follows.comp (follows_comp Counted.Base.Place.val)).comp h) <| by
    rintro _ ⟨ψ, rfl⟩; exact (congrArg (ℓ · ∈ units P) (lowering_val a ψ)).mpr (unit ψ)

theorem isAbove_over (a : T.IsFull) {P : Type} [Divisors P] {ρ : P → T.P} (unit : ∀ u ∈ units T.P, u ∘ ρ ∈ units P) :
    IsAbove (n := base n) (chainOf (chained T a)) (fun p => (T.place (ρ p)).1.det) ((.funLeft ℝ ℝ ρ ∘ₗ (T.toBase a).pull) ∘ₗ lowering a) :=
  isAbove_of a ((isLow_toBase a).follows.comp (follows_comp ρ)) fun ψ => unit _ ((T.counted.mem_units _).2 ⟨_, (Counted.Base.descends_unit ψ).pull_eq.symm⟩)

theorem isAbove_link (f : T₀.Hom T) (a b) : IsAbove (n := base n) (chainOf (chained T₀ a)) (chainOf (f.link a b).base) ((f.link a b).pull ∘ₗ lowering a) :=
  isAbove_of a (((isLow_toBase a).follows.comp (follows_pull f)).comp (follows_comp Counted.Base.Place.val)) fun ψ =>
    ⟨_, funext fun p => (congrFun ((f.link a b).val ψ) p.1).trans (congrArg (f.pull · p.1) (Counted.Base.descends_unit ψ).pull_eq.symm)⟩

theorem zeros_half (a : T.IsFull) (p : (T.toBase a).Place) : letI v (j) := (T.toBase a).counted.val p (a.holds.half j)
    max (-v 0) 0 = Real.log 2 * (chainOf _ p).z ∧ max (-v 1) 0 = Real.log 2 * (chainOf _ p).mirror.z := by
  have e := Far.Wild.Base.val_half (full := a) p.1
  simp only [Total.legs, Fintype.linearCombination_apply_single, one_smul] at e
  have f := T.places.dets.fixed p.1
  exact ⟨(congrArg (fun x => max (-x) 0) ((e 0).trans (val_anomalyExponent ..))).trans (FormsAsCovers.Cover.Thick.poles_two f),
    (congrArg (fun x => max (-x) 0) ((e 1).trans (val_fmirror_anomalyExponent ..))).trans ((FormsAsCovers.Cover.Thick.poles_two f.isFixed_fieldMirror).trans (by rw [Chain.fieldMirror_z]))⟩

end FormsAsCovers.Summit.Fibres.Finer
