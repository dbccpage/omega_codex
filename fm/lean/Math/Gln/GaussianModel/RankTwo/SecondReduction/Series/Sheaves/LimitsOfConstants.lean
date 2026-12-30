import Gln.GaussianModel.RankTwo.SecondReduction.Series.BoundedFunctions
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Taylor.Basic
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.Operators
import Gln.GaussianModel.MaassForms.RichFields.AmbientField

noncomputable section
namespace RankTwoForms.Integers.HugePrime
open GaussianFoundations hiding red
open GaussianFoundations.Integers (constants)
open GaussianFoundations.Galois Maass Lin.Sub Filter Topology Real ValuedField Square

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings] {W : AllFields τ L}
  {ι κ : Type} [Finite ι] [Finite κ] (Φ : HugePrime Q W)

theorem act_baseSubspaceEmb_ball (b : L.Map ι κ) : (Φ.baseSubspaceEmb.onMap b).act (ball 0) = lat (Φ.old b.range) := by
  have s := Φ.lat_embed_map b.graph .fst
  rw [Lin.Map.range, Lin.Map.image, relImage_top, lat_embed_map]
  rw [b.graph_total, auxiliaryOperator_top, lat_top] at s
  rw [s, ← baseSubspaceEmb_apply, Hom.map_graph]
  ext; simp [mem_act, mem_map_fst, mem_map_snd, -Lin.Sub.mem_map, lat]; grind

theorem red_lim_baseSubspace_sup (X Y : ℕ → L.Sub ι) : red (Φ.pow.lim fun n => Φ.old (X n ⊔ Y n)) =
    red (Φ.pow.lim fun n => Φ.old (X n)) ⊔ red (Φ.pow.lim fun n => Φ.old (Y n)) := by
  refine (eq_of_le_of_rk_le (sup_le (by gcongr; simp) (by gcongr; simp)) ?_).symm
  have t := (Φ.pow.tendsto_rk fun n => Φ.old (X n ⊔ Y n)).sub (Φ.pow.tendsto_rk fun n => Φ.old (Y n))
  have := ge_of_tendsto (tendsto_excMod_zero (Φ.pow.lim fun n => Φ.old (X n)) (Φ.pow.lim fun n => Φ.old (Y n))) <|
    eventually_nhdsWithin_of_forall fun s (p : 0 < s) => le_of_tendsto_of_tendsto' t (Φ.pow.tendsto_excMod_lim (by simp) _ _ p) fun n => by
      rw [Φ.excMod_baseSubspace _ _, rk_baseSubspace, rk_baseSubspace, exc]
  simpa [exc] using this

def baseSubspaceLimitEmb : SitedFieldEmbedding (FieldUltrapower (hyperfilter ℕ) L) Φ.Star := ((Φ.pow.point.toPPoint ⊤).after (Φ.baseSubspaceEmb.upow _) fun _ _ _ => trivial).toSitedFieldEmbedding fun _ _ X Y => by
  obtain ⟨X, _, rfl⟩ := exists_ultralimit_eq X; obtain ⟨Y, _, rfl⟩ := exists_ultralimit_eq Y
  have := rk_mono ((Φ.red_lim_baseSubspace_sup X Y).trans_le (red.sup_le _ _))
  rw [red.rk_eq, red.rk_eq, Φ.pow.rk_lim] at this
  rw [← (Φ.baseSubspaceEmb.upow _).rk_eq]
  simpa [baseSubspaceEmb_apply, ValuedLimit.point_ultralimit₂] using this

theorem ultralimit_eq_lim_baseSubspace (X : ℕ → L.Sub ι) : Φ.baseSubspaceLimitEmb (ulim _ X) = Φ.pow.lim fun n => Φ.old (X n) :=
  congr(Φ.pow.point $(SitedFieldEmbedding.uprod_ultralimit (𝒰 := hyperfilter ℕ) (σ := fun _ => Φ.baseSubspaceEmb) X))

theorem consts_eq : Φ.consts = ((constants L).upow _).image Φ.baseSubspaceLimitEmb := by
  refine le_antisymm (sInf_le fun _ _ C n => ⟨_, SubField.uprod_ultralimit (.of_forall n), Φ.ultralimit_eq_lim_baseSubspace C⟩) (le_sInf fun P h => ?_)
  rintro ι _ _ ⟨_, m, rfl⟩
  obtain ⟨C, _, n, rfl⟩ := SubField.uprod_apply.1 m
  exact (Φ.ultralimit_eq_lim_baseSubspace C).symm ▸ h ι C n

theorem consts_iff {X : Φ.Star.Sub ι} : Φ.consts X ↔ ∃ C : ℕ → L.Sub ι, (∀ n, Neutral (C n)) ∧ Φ.pow.lim (fun n => Φ.old (C n)) = X := by
  refine ⟨?_, fun ⟨C, n, e⟩ => SubField.sInf_apply.2 fun _ h => e ▸ h ι C n⟩
  rw [consts_eq]; rintro ⟨_, m, rfl⟩
  obtain ⟨C, _, n, rfl⟩ := SubField.uprod_apply.1 m
  exact ⟨C, n, (Φ.ultralimit_eq_lim_baseSubspace C).symm⟩

theorem red_sup_consts {X Y : Φ.Star.Sub ι} (x : Φ.consts X) (y : Φ.consts Y) : red (X ⊔ Y) = red X ⊔ red Y := by
  obtain ⟨X, -, rfl⟩ := Φ.consts_iff.1 x; obtain ⟨Y, -, rfl⟩ := Φ.consts_iff.1 y
  exact le_antisymm (Φ.red_lim_baseSubspace_sup X Y ▸ red.mono (sup_le (by gcongr; simp) (by gcongr; simp))) (red.sup_le _ _)

variable [HasCopies L]

omit [Sheaves L] [Places L] in
private theorem rich_constants₆ : (constants L).Rich := GaussianFoundations.Integers.rich le_rfl

theorem rich_constants₂ : Φ.consts.Rich := Φ.consts_eq ▸ (rich_constants₆.upow _).image _

def plain : SubField Φ.K := Maass.old ((constants L).image Φ.baseSubspaceEmb)

theorem plain_baseSubspace (X : L.Sub ι) : Φ.plain (Φ.old X) := (rich_constants₆.exchangeable_image_iff Φ.baseSubspaceEmb).2 (exchangeable_of_constants_le le_rfl X)

theorem plain_tr {X : L.Sub ι} (x : Θ.field X) (u) : Φ.plain (Φ.far (Θ.tr · X) u) := by
  let y := (Φ.limit.point.toPPoint ⊤).comp (PartialFieldEmb.ulim Φ.𝒰 fun i => Θ.tr (u + (Φ.p i).frob)).toPPoint fun _ _ _ _ => trivial
  exact rich_constants₆.value_mem_overfield (y := y) (σ := Φ.baseSubspaceEmb.toPartialFieldEmb _) ⟨Θ.constants_le, fun n => congr(Φ.limit.lim fun _ => $(Θ.tr_neutral _ n))⟩
    (fun _ _ X n => ⟨X, n, rfl⟩) x (exchangeable_of_constants_le le_rfl X)

theorem lim_mem_closure_consts_of_plain {X : ℕ → Φ.K.Sub ι} (h : ∀ n, Φ.plain (X n)) : Maass.old Φ.consts (Φ.pow.lim X) := by
  have r := rich_constants₆.image Φ.baseSubspaceEmb
  have e := SitedFieldEmbedding.image_uprod (𝒰 := hyperfilter ℕ) (σ := fun _ => Φ.baseSubspaceEmb) fun _ => constants L
  let σ := (Φ.pow.point.toPPoint (((constants L).upow _).image (Φ.baseSubspaceEmb.upow _))).toPartialFieldEmb <| by
    rintro _ _ _ _ ⟨X, -, rfl⟩ ⟨Y, -, rfl⟩
    change rk (Φ.baseSubspaceEmb.upow _ X ⊔ Φ.baseSubspaceEmb.upow _ Y) ≤ rk (Φ.baseSubspaceLimitEmb X ⊔ Φ.baseSubspaceLimitEmb Y)
    rw [← Hom.map_sup, ← Hom.map_sup, Emb.rk_eq, Emb.rk_eq]
  exact ((rich_constants₆.upow _).image _).value_mem_overfield (y := Φ.pow.point.toPPoint ⊤) (σ := σ) ⟨le_top, fun _ => rfl⟩
    (fun _ _ _ ⟨X, n, e⟩ => Φ.consts_eq ▸ ⟨X, n, congr(Φ.pow.point $e)⟩) trivial
    (e ▸ Nullstellensatz.Constants.le_baseConstants_of_swaps ((Nullstellensatz.Constants.swaps_baseConstants r.swaps).upow _) (SubField.uprod_ultralimit (.of_forall h)))

end RankTwoForms.Integers.HugePrime
