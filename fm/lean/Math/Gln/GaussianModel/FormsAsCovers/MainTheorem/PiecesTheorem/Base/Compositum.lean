import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.FibrePower
noncomputable section
namespace FormsAsCovers.Summit.Total.Core
open GaussianFoundations GaussianFoundations.Galois Maass Grand Filter FormsAsCovers.Powers FormsAsCovers.Period FormsAsCovers.Cover.Model Square Finset GaussianTensorProducts.Product.Transfer
open GaussianFoundations.Laurent (Op OpHom Products)
open Grand.Variety (late)
open scoped Grand.Volume
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Grand.Setting L n} {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n}
  {T : Core 𝓖 𝓗 S} (full : T.IsFull) {ι : Type} [Finite ι]

abbrev lower : Option Unit → Option Bool | none => none | some _ => some false

theorem sysMap_injective {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] (σ : SitedFieldEmbedding Ω Ω') : Function.Injective (Count.sysMap σ) := fun X Y => by
  obtain ⟨⟨N, A, rfl⟩, M, B, rfl⟩ := And.intro X.exists_rep Y.exists_rep
  simp only [Count.sysMap_sys, sys_eq_iff]
  have i : Function.Injective fun X : Ω.Sub Unit => σ X := fun _ _ => by simp
  exact .imp fun g h => ⟨i (by simpa using h.1), i (by simpa using h.2)⟩

theorem exists_legs {J : Type} {g : J → Option Bool} {Φ : Host L T.ground.B} (𝓚 : Compositum (Over.factors 𝓖 𝓗 S.factor <| g ·) Φ.flow)
    (h : ∀ j (A : Lin.Sub _ Unit), Φ.incl (𝓚.emb j A) = (part full (g j)).emb A) (i : J) :
    ∃ N : Fin 2 → _, ∀ j, ∃ M, (Over.factors 𝓖 𝓗 S.factor (g j)).Legs M ∧ ∀ i, Count.sysMap (𝓚.emb j) (M i) = N i := by
  choose M legs e using fun j => (part full (g j)).legs
  have this (j X) : Count.sysMap Φ.incl (Count.sysMap (𝓚.emb j) X) = Count.sysMap (part full (g j)).emb X := by
    rw [← X.sys_source]; simp only [Count.sysMap_sys, h]
  exact ⟨fun l => Count.sysMap (𝓚.emb i) (M i l), fun j => ⟨M j, legs j, fun l => sysMap_injective Φ.incl (by rw [this, this, e, e])⟩⟩

namespace IsFull

def host : Host L T.ground.B where
  field := ⨆ j, (part full (lower j)).emb.range
  consts_le := le_iSup_of_le none <| (SitedFieldEmbedding.range_le _).2 fun _ _ C => ⟨S.F.sqConst C, trivial, CoverField.toPow_const (G := Shtuka.Kbar L) S.F.le_closure T.ground.B.far C⟩
  flow_mem t := iSup_le fun j => (SitedFieldEmbedding.range_le _).2 fun _ _ X => SubField.preimage_apply.2 <|
    (part full (lower j)).flow t X ▸ le_iSup (fun j => (part full (lower j)).emb.range) j (SitedFieldEmbedding.range_self _ _)

theorem has : full.host.Has (Shtuka.Base.total fun j => part full (lower j)) :=
  fun j _ _ _ => le_iSup (fun j => (part full (lower j)).emb.range) j (SitedFieldEmbedding.range_self _ _)

theorem compositum_field_le : full.host.field ≤ (Cover.Model.host T.ground.x T.ground.y).field :=
  iSup_le fun j => (SitedFieldEmbedding.range_le _).2 fun _ _ X => incl_emb full (lower j) X ▸ SubField.incl_mem ..

theorem exists_const (A : full.host.lin.Sub ι) : full.host.consts A → ∃ C, S.F.sqConsts C ∧ full.has.compositum.emb none C = A := by
  rintro ⟨C, -, rfl⟩
  exact ⟨S.F.sqConst C, SitedFieldEmbedding.range_self _ _, full.host.ext ((full.has.incl_emb none _).trans (.trans (CoverField.toPow_const _ T.ground.B.far _) (full.host.incl_const C).symm))⟩

abbrev source : Source (1 + 1) where
  Ω := full.host.lin
  k := full.host.consts
  algebra := Graph.JointVariety.ratAlgebra ((exists_constHom (full.has.compositum.const (some ()))).choose.comp (algebraMap ℚ (Sht.Ground L (Graph.base n))))
  hard := .map (full.host.const.codRestrict full.host.consts fun _ _ => SitedFieldEmbedding.range_self _).toEmb
  J := Option Unit
  𝓕 j := Over.factors 𝓖 𝓗 S.factor (lower j)
  φ := full.host.flow
  𝓚 := full.has.compositum
  R j := T.count.R (lower j)
  𝓢 := Classical.ofNonempty
  dim := by
    obtain ⟨N, h⟩ := exists_legs full full.has.compositum (full.has.incl_emb · ·) none
    exact le_antisymm ((Compositum.dim_le_total h _).trans (by norm_num [Over.factors, show frank (Graph.base n) = 1 from rfl]))
      (Shtuka.le_dim (fun j => (part full (lower j)).sharp) _ none full.exists_const)

def link : Link (𝓕 := Over.factors 𝓖 𝓗 S.factor) lower full.source.𝓚 T.source.𝓚 where
  σ := SubField.inclusion full.compositum_field_le
  const m := (Host.consts_iff _).2 (by simpa using (Host.consts_iff _).1 m)
  same j _ _ A := Host.ext _ ((SubField.incl_inclusion ..).trans ((full.has.incl_emb j A).trans (incl_emb full _ A).symm))

def hom : full.source.Hom T.source where
  emb := full.link.σ
  exp := expMap (Over.factors 𝓖 𝓗 S.factor) lower
  injective := Function.LeftInverse.injective (g := fun ψ j => ψ (lower j)) fun ψ => funext <| by rintro (_ | _) <;> simp [expMap]
  const A := ⟨fun ⟨C, _, e⟩ => ⟨_, SitedFieldEmbedding.range_self _ C, .trans (Host.ext _ ((SubField.incl_inclusion full.compositum_field_le _).trans (by simp))) e⟩, fun ⟨_, m, e⟩ => e ▸ full.link.const m⟩
  small := small_link full.link full.source.𝓢 _
  mono := mono_link full.link full.source.𝓢 _

theorem covers : Covers T.source.numbers full.source.numbers full.hom.exp :=
  have := T.rank
  covers_link full.link full.source.𝓢 _ (fun t _ A => Host.ext _ (by simp [link, Host.flow])) full.source.dim T.source.dim (by omega) (by omega)

theorem exists_degree : ∃ Q, IsPolytope Q ∧ ∃ c > 0, ∀ z, T.source.numbers.num (Chow.map full.hom.exp z * .of Q ^ (2 * frank n - 2)) = c * full.source.numbers.num z := by
  have := T.rank
  obtain ⟨N, h⟩ := exists_legs (g := id) full T.source.𝓚 (incl_emb full · ·) none
  have pos := lead_pos T.source.𝓚 T.source.𝓢 T.source.dim (i := none) (k := 2 * frank n - 2) two_pos (by change _ = 2 + _; omega) <| Compositum.hasBase h _ <| by
    rw [show univ.erase (none : Option Bool) = {some true, some false} by decide, Nat.cast_sub (by omega)]; simp [Over.factors, show frank (Graph.base n) = 1 from rfl]; linarith
  have free := IsFree.sum (s := univ) fun j => (free_of (T.source.R j).polytope).map (.single (fun j => (T.source.𝓕 j).E) j)
  obtain ⟨c, e⟩ := full.covers.exists_eq (pow_mem_degree free (2 * frank n - 2)) (by omega)
  obtain ⟨Q, q, -, eq⟩ := free
  refine ⟨Q, q, c, ?_, eq ▸ e⟩
  have k := (T.source.R none).polytope
  have v := e (.of (Powers.lift (𝓕 := full.source.𝓕) none (T.source.R none).Q) ^ 2)
  refine pos_of_mul_pos_left (pos.trans_eq (.trans ?_ v)) (by simpa using num_pow_mul_pow_nonneg (i := 2) (j := 0) full.source.numbers (isPolytope_lift (j := none) k) .zero two_pos)
  rw [map_pow, Chow.map_of _ k.toric, Chow.map_of _ (isPolytope_lift (𝓕 := full.source.𝓕) (j := none) k).toric]
  exact congrArg (fun D => T.source.numbers.num (Chow.of D ^ 2 * _)) <| funext fun G => congrArg (T.source.R none).Q <|
    AddMonoidHom.ext fun ψ => congrArg G (expMap_single (𝓕 := T.source.𝓕) (g := lower) none ψ).symm

end IsFull
end FormsAsCovers.Summit.Total.Core
