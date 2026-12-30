import Gln.GaussianModel.SteinbergForms.Model.AbstractVariety
import Gln.GaussianModel.SteinbergForms.Variety.RationalFrames.Cauchy
import Gln.GaussianModel.SteinbergForms.Variety.RationalFrames.Symmetries
import Gln.GaussianModel.SteinbergForms.Variety.RationalFrames.Generation
import Gln.GaussianModel.SteinbergForms.Variety.RationalFrames.Descent
import Gln.GaussianModel.SteinbergForms.Variety.RationalFrames.Points

noncomputable section

namespace SteinbergForms.Functions
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Variety

variable {G : DimGroup} {Φ P : Type} [Group Φ] [TopologicalSpace Φ] {E Fn Ω : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn] [Tensor Ω]
  [Complete Ω] [MulAction G P] {S : Variety Ω G P} {v : S.Var} (𝓕 : Functions G Φ E Fn)

structure Inside (R : v.RationalField Φ) where
  emb : SitedFieldEmbedding Fn Ω
  field_eq : R.field = emb.range
  const_eq : R.const = 𝓕.const.range.image emb
  scaling_eq : R.scaling = 𝓕.scaling
  emb_act {ι : Type} [Finite ι] (φ) (X : Fn.Sub ι) : emb (𝓕.act φ X) = R.act φ (emb X)
  emb_translate {ι : Type} [Finite ι] (g) (X : Fn.Sub ι) : emb (𝓕.translate g X) = v.act g (emb X)

theorem exists_inside [IsRich E] (j : SitedFieldEmbedding Fn Ω) (c : ∀ {ι : Type} [Finite ι] (X : E.Sub ι), v.const (j (𝓕.const X))) (l : j.range ≤ v.field)
    (t : ∀ {ι : Type} [Finite ι] (g) (X : Fn.Sub ι), j (𝓕.translate g X) = v.act g (j X)) : ∃ (R : v.RationalField Φ) (h : 𝓕.Inside R), h.emb = j := by
  let a (φ) := j.transfer (j.comp (𝓕.act φ))
  have e {ι : Type} [Finite ι] (φ) (X : Fn.Sub ι) : a φ (j X) = j (𝓕.act φ X) := j.transfer_apply _
  have i : 𝓕.const.range.image j = (j.comp 𝓕.const).range := by ext; simp
  refine ⟨{
    const := 𝓕.const.range.image j, field := j.range, le := fun _ _ _ ⟨X, _, r⟩ => ⟨X, trivial, r⟩, field_le := l, rich := i ▸ SitedFieldEmbedding.rich_range _
    const_le := i.trans_le ((SitedFieldEmbedding.range_le _).2 fun _ _ => c), swaps := 𝓕.swaps.image j, act := ⟨a, ?_, ?_, ?_, ?_⟩, act_const := ?_
    scaling := 𝓕.scaling, scale_mul := 𝓕.scale_mul, aut_mul := 𝓕.aut_mul
    flow {t} p := ⟨𝓕.Fr fun i => Real.log (t i), funext fun i => by simp [Real.exp_log (p i)], by simp⟩ },
    ⟨j, rfl, rfl, rfl, fun φ X => (e φ X).symm, t⟩, rfl⟩
  · rintro _ _ φ _ ⟨X, -, rfl⟩; exact ⟨_, trivial, (e φ X).symm⟩
  · rintro _ _ _ ⟨X, -, rfl⟩; simp [e]
  · rintro _ _ φ χ _ ⟨X, -, rfl⟩; simp [e, 𝓕.act.mul_apply]
  · rintro _ _ _ ⟨X, -, rfl⟩; exact (j.continuous.comp (𝓕.act.continuous X)).congr fun φ => (e φ X).symm
  · rintro _ _ φ _ ⟨_, ⟨X, -, rfl⟩, rfl⟩; exact ⟨_, ⟨_, trivial, (𝓕.act_const φ X).symm⟩, (e φ _).symm⟩

variable {𝓕} {R : v.RationalField Φ}

theorem Inside.regular (h : 𝓕.Inside R) (p : R.HasPoints) : R.Regular := by
  refine ⟨fun g _ a => ?_, fun φ g _ a => ?_, p.points⟩ <;> obtain ⟨X, -, rfl⟩ := h.field_eq.le a
  · exact h.field_eq.ge ⟨_, trivial, h.emb_translate g X⟩
  · simp [← h.emb_act, ← h.emb_translate, 𝓕.act_translate, h.scaling_eq]

variable [IsRich Ω]

structure Framed.ComesFrom (𝓜 : 𝓕.Framed) (v : S.Var) (j : SitedFieldEmbedding Fn Ω) where
  bound_eq : 𝓜.S.bound = S.bound
  nhd_eq : 𝓜.S.nhd = S.nhd
  hom : 𝓜.v.toGround.Hom S.full.ground
  hom_emb {ι : Type} [Finite ι] {X : Fn.Sub ι} : 𝓜.v.const X → hom.emb X = j X
  pt : 𝓜.P →[G] P
  pt_generic : pt 𝓜.v.pt = v.pt
  emb_K {T} : T ∈ 𝓜.S.frames → ∀ x ψ, j (T.K x ψ) = (hom.frame T).K (pt x) ψ
  values {T} : T ∈ 𝓜.S.frames → ∀ ψ, v.Values ((hom.frame T).K v.pt ψ) ((hom.frame T).K · ψ)
  mem_range {x} : (∀ T ∈ 𝓜.S.frames, ∀ ψ, j.range ((hom.frame T).K x ψ)) → x ∈ Set.range pt
  comap_generic : S.generic.comap pt ≤ 𝓜.S.generic

theorem Framed.ComesFrom.like {𝓜 : 𝓕.Framed} {j} (c : 𝓜.ComesFrom v j) : 𝓜.S.Like S :=
  (c.hom.source_like c.bound_eq.symm c.nhd_eq.symm 𝓜.frames_eq.ge).trans S.full_like

theorem Inside.exists_framed [S.UniqueFrames] (I : 𝓕.Inside R) (p : R.HasPoints) (near : R.NearFrames) {y : P}
    (dense : ∃ᶠ x in S.generic, ∃ g : G, g • y = x) : ∃ 𝓜 : 𝓕.Framed, Nonempty (𝓜.ComesFrom v I.emb) := by
  have r := I.regular p
  obtain ⟨U, o⟩ := near.exists_orbit r
  obtain ⟨F, ⟨s⟩⟩ := o.exists_symmetric r
  have gen := (s.adjoin_eq r).trans I.field_eq
  let Q : SubMulAction G P := ⟨{x | F.adjoin x ≤ I.emb.range}, fun g x m => (F.adjoin_smul g x).trans_le m⟩
  obtain ⟨S₀, h⟩ := F.exists_under (Q := Q) I.emb ((Ext.ofFull S).tendsto_generic.frequently ((v.frequently_orbit dense).mono
    fun _ ⟨g, e⟩ => e ▸ Q.smul_mem g gen.le)) fun _ => id
  let v₀ : S₀.Var := ⟨h.ground, ⟨v.pt, gen.le⟩, h.generic s.generic⟩
  have sym (φ) : ∃ f : h.ground.Hom h.ground (𝓕.scaling φ),
      (∀ {ι : Type} [Finite ι] {X : Fn.Sub ι}, h.ground.const X → I.emb (f.emb X) = (s.sym φ).emb (I.emb X)) ∧
        ∀ U ∈ S₀.frames, ∃ T ∈ F.frames, T.Under I.emb U ∧ ((s.sym φ).frame T).Under I.emb (f.frame U) := by
    rw [← I.scaling_eq]; exact h.exists_hom (s.sym φ)
  choose sym emb frame using sym
  obtain ⟨f, e, u⟩ := h.exists_up
  refine ⟨{
    P := Q, S := S₀, v := v₀, frames_eq := rfl, field_eq := h.adjoin_eq_top gen.ge, sym
    const_eq := (congrArg _ (s.const_eq.trans I.const_eq)).trans (SubField.preimage_image _)
    sym_emb φ X k := I.emb.eq_iff.1 (by rw [emb φ k, s.sym_emb φ k, I.emb_act])
    translate_K {U} g n ψ := ?_, act_K φ n ψ := ?_ },
    ⟨⟨h.bound_eq, h.nhd_eq, f.codRestrict S.full.ground le_top (Set.image_subset_iff.2 fun _ m => F.subset (f.mem m)), fun _ => congr($e _),
      Q.subtype, rfl, fun n => (u _ n).K, fun n => s.values (f.mem n), fun {x} k => ⟨⟨x, F.adjoin_le.2 ⟨h.const_le, fun T m => ?_⟩⟩, rfl⟩,
      (Filter.comap_mono (Ext.ofFull S).tendsto_generic).trans h.comap_generic⟩⟩⟩
  · obtain ⟨T, m, u⟩ := h.up n
    rw [← I.emb.eq_iff, I.emb_translate, U.K_smul, u.K, u.K]
    exact v.eq_of_values (v.values_act (s.values m ψ) g) (by simpa only [T.K_smul] using s.values m _)
  · obtain ⟨T, m, a, b⟩ := frame φ _ n
    rw [← I.emb.eq_iff, I.emb_act, a.K, b.K, ← I.scaling_eq]; exact s.act_K φ m ψ
  · obtain ⟨U, n, a⟩ := h.down m
    exact restrict_injOn h.dense (F.subset (f.mem n)) (F.subset m) ((u U n).eq.symm.trans a.eq) ▸ k U n

end SteinbergForms.Functions
