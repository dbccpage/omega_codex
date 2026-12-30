import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.FibrePower

noncomputable section

namespace FormsAsCovers.Summit.Square
open GaussianFoundations GaussianFoundations.Galois Maass Grand Filter FormsAsCovers.Powers FormsAsCovers.Period GaussianTensorProducts.Product.Transfer Finset
open GaussianFoundations.Laurent (Op OpHom Products)
open Grand.Variety (late)
open FormsAsCovers.Graph (base)
open Over (Wide)
open scoped Grand.Volume Pointwise
open FormsAsCovers.Cover.Model (Host)

variable {L : Lin} [World L] [Arith L] {n u N : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (base n)} {S : Total.Surface L n}
  {T : Total.Core 𝓖 𝓗 S} (full : T.IsFull) (e : N = 2 + (u + 1) * (2 * frank n - 2)) {ι : Type} [Finite ι]

abbrev copy (G : Total.Ground L n) (i : Fin (u + 1)) := (((copies L G.B u).hom i).emb L).comp (Cover.Model.host G.x G.y).incl

def fibrePowerHost (G : Total.Ground L n) (u : ℕ) : Host L (copies L G.B u).C where
  field := ⨆ i, (copy G i).range
  consts_le := le_iSup_of_le 0 fun _ _ A m => by
    obtain ⟨_, ⟨C, -, rfl⟩, rfl⟩ := ((copies L G.B u).hom 0).consts A m
    exact ⟨_, trivial, congrArg (((copies L G.B u).hom 0).emb L ·) ((Cover.Model.host G.x G.y).incl_const C)⟩
  flow_mem t := iSup_le fun i => (SitedFieldEmbedding.range_le _).2 fun _ _ X => SubField.preimage_apply.2 <| le_iSup (fun i => (copy G i).range) i
    ⟨(Cover.Model.host G.x G.y).flow.emb t X, trivial, (congrArg _ (Host.incl_scale ..)).trans (emb_flow ..)⟩

theorem copy_mem (G : Total.Ground L n) (i : Fin (u + 1)) (X : Lin.Sub _ ι) : (fibrePowerHost G u).field (copy G i X) := le_iSup (fun i => (copy G i).range) i (SitedFieldEmbedding.range_self _ X)

theorem has (u) : (fibrePowerHost T.ground u).Has (Shtuka.Base.total (parts full u)) := fun j _ _ X => by
  obtain ⟨i, b, rfl⟩ := j.exists_eq
  exact (link full i).same b X ▸ copy_mem T.ground i _

theorem hull_sysMap_le {F Ω : Lin} [Tensor F] [Tensor Ω] {k₀ : SubField F} {k : SubField Ω} {σ : SitedFieldEmbedding F Ω} (h : ∀ {C : F.Sub Unit}, k₀ C → k (σ C)) (X : Sys F) {Λ : ℝ}
    (z : 0 ≤ Λ) : (Count.sysMap σ X).hull k Λ ≤ X.hull k₀ Λ := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  simp only [Count.sysMap_sys, Sys.hull_sys, Emb.excess_hom_eq]
  exact div_le_div_of_nonneg_right (@le_ciInf _ _ _ ⟨⟨⊤, Class.top _⟩⟩ _ _ fun C => (rawHull_le z (h C.2)).trans (by simp)) (exc_nonneg ..)

theorem dim_small {R} (𝓢 : (has full u).compositum.smallness.Stable Variety.late ((has full u).compositum.ruler R)) : 𝓢.D = (2 + (u + 1) * (2 * frank n - 2) : ℕ) := by
  have this (j X) : Count.sysMap (fibrePowerHost T.ground u).incl (Count.sysMap ((has full u).compositum.emb j) X) = Count.sysMap (parts full u j).emb X := by
    rw [← X.sys_source]; simp only [Count.sysMap_sys, (has full u).incl_emb]; rfl
  have inj : Function.Injective (Count.sysMap (fibrePowerHost T.ground u).incl) := fun X Y => by
    obtain ⟨⟨N, A, rfl⟩, M, B, rfl⟩ := And.intro X.exists_rep Y.exists_rep
    simp only [Count.sysMap_sys, sys_eq_iff]
    exact .imp fun g h => ⟨Host.ext _ (by simpa using h.1), Host.ext _ (by simpa using h.2)⟩
  choose M legs eq using fun j => (parts full u j).legs
  have := (expected full u).nonempty
  obtain ⟨X, q, q1, ⟨η, z, b, l⟩, -⟩ := (expected full u).exists_run
  refine Shtuka.Base.dim_eq_of_near 𝓢 (Shtuka.le_dim_of_fast _ 𝓢 X q1 ⟨η, z, b, l.mono fun a l => l.trans (div_le_div_of_nonneg_right (le_of_eq_of_le ?_
    (hull_sysMap_le (σ := (fibrePowerHost T.ground u).incl) (Host.consts_iff _).1 _ (Real.exp_nonneg _))) (Real.exp_nonneg _))⟩)
    ((Compositum.dim_le_total (N := fun l => Count.sysMap ((has full u).compositum.emb (.at' 0 none)) (M _ l)) (fun j => ⟨M j, legs j, fun l => inj (by simp only [*])⟩) 𝓢).trans
      (by rw [(expected full u).sum]; simp))
  simp only [Compositum.prod_apply, map_prod, *]; rfl

abbrev small : Source N where
  Ω := (fibrePowerHost T.ground u).lin
  k := (fibrePowerHost T.ground u).consts
  algebra := Graph.JointVariety.ratAlgebra ((exists_constHom ((has full u).compositum.const (.at' 0 (some true)))).choose.comp (algebraMap ℚ (Sht.Ground L n)))
  hard := .map ((fibrePowerHost T.ground u).const.codRestrict (fibrePowerHost T.ground u).consts fun _ _ => SitedFieldEmbedding.range_self _).toEmb
  J := Index u
  𝓕 := kinds 𝓖 𝓗 S u
  φ := (fibrePowerHost T.ground u).flow
  𝓚 := (has full u).compositum
  R j := T.count.R j.1
  𝓢 := Classical.ofNonempty
  dim := e ▸ dim_small full _

theorem numbers_small : (small full e).numbers = (source full e).numbers := by
  obtain ⟨c, h⟩ := (covers_link (g := id) (𝓑 := (small full e).𝓚) (𝓚 := (source full e).𝓚) ⟨(fibrePowerHost T.ground u).incl, (Host.consts_iff _).1, fun j _ _ => (has full u).incl_emb j⟩
    (small full e).𝓢 (source full e).𝓢 (fun _ _ _ => Host.incl_scale ..) (small full e).dim (source full e).dim (by omega) le_rfl).exists_eq
      (pow_mem_degree (free_of .zero) 0) rfl
  rw [show expMap (source full e).𝓕 id = .id _ from AddMonoidHom.ext Finset.univ_sum_single] at h
  simp only [Chow.map_id, AlgHom.id_apply, pow_zero, mul_one] at h
  have one := (source full e).𝓚.vol_ruler (source full e).𝓢 (source full e).dim
  rw [Volume.vol, h, mul_div_assoc] at one
  obtain rfl := (mul_one c).symm.trans ((congrArg _ ((small full e).𝓚.vol_ruler (small full e).𝓢 (small full e).dim).symm).trans one)
  exact Numbers.ext (LinearMap.ext fun z => ((h z).trans (one_mul _)).symm)

def linkSmall (i : Fin (u + 1)) : Link (𝓕 := kinds 𝓖 𝓗 S u) (.at' i) T.source.𝓚 (has full u).compositum :=
  ⟨(copy T.ground i).codRestrict _ fun _ _ => copy_mem _ i, fun m => (Host.consts_iff _).2 (by simpa using! (link full i).const m),
    fun b _ _ A => Host.ext _ (.trans (by simp; rfl) (((link full i).same b A).trans ((has full u).incl_emb _ A).symm))⟩

theorem incl_linkSmall (i : Fin (u + 1)) (X : Lin.Sub _ ι) : (fibrePowerHost T.ground u).incl ((linkSmall full i).σ X) = copy T.ground i X := by simp [linkSmall]

def homSmall (i : Fin (u + 1)) : T.source.Hom (small full e) where
  emb := (linkSmall full i).σ
  exp := expo 𝓖 𝓗 S i
  injective := copyExponentMap_injective i
  const A := (Host.consts_iff _).trans <| ((hom full e i).const _).trans <| exists_congr fun C => and_congr_right fun _ =>
    ⟨fun k => Host.ext _ ((incl_linkSmall full i C).trans k), fun k => k ▸ (incl_linkSmall full i C).symm⟩
  small := small_link (linkSmall full i) T.count.𝓢 _
  mono := mono_link (linkSmall full i) T.count.𝓢 _

end FormsAsCovers.Summit.Square
