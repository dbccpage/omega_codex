import Gln.GaussianModel.SteinbergForms.Model.FullLevel
import Gln.GaussianModel.SteinbergForms.Model.RealFactorGroup
import Gln.GaussianModel.SteinbergForms.Model.AbstractVariety
import Gln.GaussianModel.SteinbergForms.Variety.Entropy
import Gln.GaussianModel.MaassForms.Variety.Hull.Map

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory

variable {G : DimGroup} {Φ P T : Type} [Group Φ] [TopologicalSpace Φ] [MulAction G P] {E Fn Ω : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]
  [Tensor Ω] [Complete Ω] {S : Variety Ω G P} {ι : Type} [Finite ι]

theorem Variety.Var.exists_limit_emb (v : S.Var) {𝒰 : Ultrafilter T} {x : T → P} (t : Tendsto x 𝒰 S.generic) : ∃ σ : PartialFieldEmb v.field (FieldUltrapower 𝒰 Ω),
    ∀ {ι : Type} [Finite ι] {A : Ω.Sub ι} {Y} {Z : T → Ω.Sub ι} [HasLim Z], v.Values A Y → Tendsto (fun i => dist (Y (x i)) (Z i)) 𝒰 (𝓝 0) →
      σ A = ulim 𝒰 Z := by
  have (ι : Type) [Finite ι] (A : Ω.Sub ι) : ∃ Y : P → Ω.Sub ι, (HasLim fun i => Y (x i)) ∧ (v.field A → v.Values A Y) := by
    by_cases a : v.field A
    · obtain ⟨R, c, o⟩ := exists_on A
      exact (v.exists_values a o).imp fun Y h => ⟨.of_on c fun _ => (h.2 _).2, fun _ => h.1⟩
    · exact ⟨fun _ => ⊤, inferInstance, fun m => (a m).elim⟩
  choose Y lim y using this
  have key {ι : Type} [Finite ι] {A : Ω.Sub ι} {Z} [HasLim fun i => Z (x i)] (z : v.Values A Z) : ulim 𝒰 (fun i => Y ι A (x i)) = ulim 𝒰 fun i => Z (x i) :=
    ultralimit_eq_iff.2 (dist_self A ▸ (v.tendsto_dist (y _ A (v.field_of_values z)) z).comp t)
  refine ⟨{
    toFun A := ulim 𝒰 fun i => Y _ A (x i)
    map_inf a b := (key ((y _ _ a).inf (y _ _ b))).trans (ultralimit_inf ..)
    map_map f _ a := (key ((y _ _ a).map f)).trans (ultralimit_map₂ ..)
    map_comap f _ a := (key ((y _ _ a).comap f)).trans (ultralimit_comap ..)
    rk_eq a := rk_ultralimit_eq ((v.tendsto_rk (y _ _ a)).comp t)
    map_perm g _ a := (key ((y _ _ a).copy g)).trans (ultralimit_perm ..) }, fun {_ _ A _ _ _} z d => ultralimit_eq_iff.2 ?_⟩
  have l := ((v.tendsto_dist (y _ A (v.field_of_values z)) z).comp t).add d
  rw [dist_self, add_zero] at l
  exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_triangle ..) l

def RealFactor.restrict (ℛ : RealFactor G) (ρ : Action G Ω) : Action ℛ.R Ω := ρ.comp ℛ.incl.toMonoidHom ℛ.incl.continuous

omit [Complete Ω] in
@[simp] theorem RealFactor.restrict_apply (ℛ : RealFactor G) (ρ : Action G Ω) (r) : ℛ.restrict ρ r = ρ (ℛ.incl r) := rfl

namespace Functions
variable (𝓕 : Functions G Φ E Fn) (v : S.Var) (ℛ : RealFactor G)

structure Embedding (α : G ≃ₜ* G) where
  emb : SitedFieldEmbedding Fn Ω
  const_mem {ι : Type} [Finite ι] (X : E.Sub ι) : v.const (emb (𝓕.const X))
  mem {ι : Type} [Finite ι] (X : Fn.Sub ι) : v.field (emb X)
  generates : v.field ≤ v.const ⊔ emb.range
  emb_translate {ι : Type} [Finite ι] (g) (X : Fn.Sub ι) : emb (𝓕.translate g X) = v.act (α g) (emb X)
  values {ι : Type} [Finite ι] {X : Fn.Sub ι} {Y} : v.Values (emb X) Y → ∀ ε > 0, ∃ᶠ x in S.generic, ∃ C, dist (Y x) (emb (𝓕.const C)) ≤ ε

structure Comparison (I : Type) where
  const : SitedFieldEmbedding E Ω
  const_mem ⦃ι : Type⦄ [Finite ι] (X : E.Sub ι) : v.const (const X)
  far : I → Fn.Sub Unit
  gen : I → Ω.Sub Unit
  mem (i) : v.field (gen i)
  far_fixed {u} (i) : u ∈ ℛ.U → 𝓕.translate (ℛ.incl u) (far i) = far i
  gen_fixed {u} (i) : u ∈ ℛ.U → v.act (ℛ.incl u) (gen i) = gen i
  far_generates : (𝓕.const.range.adjoin fun p : I × G => 𝓕.translate p.2 (far p.1)) = ⊤
  generates : v.field ≤ v.const.adjoin fun p : I × G => v.act p.2 (gen p.1)
  fixed : v.act.fixedBy ℛ.rotations ≤ v.const.adjoin fun p : I × {c // ℛ.proj c = 1} => v.act p.2 (gen p.1)
  faithful (r) : (∀ X : Ω.Sub Unit, v.field X → v.act (ℛ.incl r) X = X) → r = 1
  {T : Type}
  𝒰 : Ultrafilter T
  pt : T → P
  tendsto : Tendsto pt 𝒰 S.generic
  limit : PartialFieldEmb v.field (FieldUltrapower 𝒰 Ω)
  limit_eq {ι : Type} [Finite ι] {A : Ω.Sub ι} {Y} {Z : T → Ω.Sub ι} [HasLim Z] : v.Values A Y → Tendsto (fun i => dist (Y (pt i)) (Z i)) 𝒰 (𝓝 0) →
    limit A = ulim 𝒰 Z
  value : SitedFieldEmbedding Fn (FieldUltrapower 𝒰 E)
  value_const {ι : Type} [Finite ι] (X : E.Sub ι) : value (𝓕.const X) = udiag 𝒰 E X
  special (r : ℛ.R) : ∃ u ∈ ℛ.U, ∃ w ∈ ℛ.U, ∃ h, u * h * w = r ∧ ∀ i c, ℛ.proj c = 1 →
    limit (v.act (c * ℛ.incl h) (gen i)) = const.upow 𝒰 (value (𝓕.translate (c * ℛ.incl h) (far i)))

namespace Comparison
variable {𝓕 v ℛ} {I : Type} (C : 𝓕.Comparison v ℛ I)

@[simps] def farSide : Translates (I × {c // ℛ.proj c = 1}) 𝓕.const ℛ.U where
  act := ℛ.restrict 𝓕.translate
  gen p := 𝓕.translate p.2 (C.far p.1)
  act_const := by simp
  act_gen p m := by rw [ℛ.restrict_apply, ← Action.mul_apply, (ℛ.commute p.2.2 _).eq, Action.mul_apply, C.far_fixed _ m]
  generates := top_unique <| C.far_generates.ge.trans <| SubField.adjoin_le_adjoin fun ⟨i, g⟩ => by
    obtain ⟨c, r, p, rfl⟩ := ℛ.exists_eq g
    rw [Action.mul_apply]
    exact SubField.adjoin_self _ (fun p : (I × {c // ℛ.proj c = 1}) × ℛ.R => 𝓕.translate (ℛ.incl p.2) (𝓕.translate p.1.2 (C.far p.1.1))) ((i, ⟨c, p⟩), r)

@[simps] def side : Translates (I × {c // ℛ.proj c = 1}) (SubField.inclusion v.const_le) ℛ.U where
  act := ℛ.restrict v.act.toAction
  gen p := v.act.toAction p.2 (v.field.toLin (C.gen p.1))
  act_const g X := v.field.incl.eq_iff.1 (by simp [v.act_const])
  act_gen p m := by
    rw [ℛ.restrict_apply, ← Action.mul_apply, (ℛ.commute p.2.2 _).eq, Action.mul_apply, ← v.field.incl.eq_iff]
    simp [C.mem, C.gen_fixed _ m]
  generates := top_unique fun _ _ X _ => by
    refine (SubField.adjoin_map_iff v.field.incl).1 (SubField.adjoin_le.2 ⟨fun _ _ Y y => ?_, fun ⟨i, g⟩ => ?_⟩ (C.generates (v.field.incl_mem X)))
    · exact SubField.adjoin_const ⟨_, SitedFieldEmbedding.range_self _ (v.const.toLin Y), (SubField.incl_inclusion ..).trans (SubField.incl_toLin y)⟩
    obtain ⟨c, r, p, rfl⟩ := ℛ.exists_eq g
    refine SubField.sup_right (SubField.mem_iSup ((i, ⟨c, p⟩), r) ?_)
    simp [C.mem, v.act.mul_apply]

variable [IsRich Ω]

omit [Complete Fn] in
theorem isGalois : C.side.IsGalois := by
  have image : (SubField.inclusion v.const_le).range.image v.field.incl = v.const := by
    ext; simpa using ⟨by rintro ⟨X, rfl⟩; simp, v.const.exists_incl⟩
  refine ⟨ℛ.compact, fun r h => C.faithful r fun X m => ?_, fun _ _ X m => ?_, .of_image v.field.incl (v.rich.packings.mono image.ge),
    .of_image v.field.incl ((v.rich.swaps_iff_le_exchangeable.2 v.field_le_overfield_const).mono image.ge v.field.range_incl.le), fun X q l => ?_⟩
  · simpa [m] using congrArg (v.field.incl ·) (h _ (v.field.toLin X))
  · rw [← SubField.adjoin_map_iff v.field.incl, image]
    simp only [side_gen, PAction.incl_toAction, SubField.incl_toLin, C.mem]
    refine C.fixed (PAction.fixedBy_apply _ |>.2 ⟨by simp, ?_⟩)
    rintro _ ⟨u, h, rfl⟩
    exact (v.act.incl_toAction ..).symm.trans (congrArg (v.field.incl ·) ((Action.fixedBy_apply _).1 m u h))
  · refine ((v.noEntropy (v.field.incl_mem X)).direct l).congr fun m => ?_
    obtain ⟨B, _, -, e, w⟩ := Free.exists_words X X m
    rw [← e, ← (w v.field.incl v.field.incl).1, Sys.hull_sys, Sys.hull_sys, ← v.field.incl.excess_hom_eq,
      ← unnormalisedHull_emb (k' := v.const) (v.field.incl.toPartialFieldEmb ⊤) le_top (fun K => iff_of_eq congr($image.symm K)) trivial trivial]
    simp

theorem exists_embedding [IsRich E] : ∃ (α : _) (e : 𝓕.Embedding v (ℛ.extend α)), KeepsCosets ℛ.U α ∧ e.emb.comp 𝓕.const = C.const ∧
    ∀ i, e.emb (C.far i) = C.gen i := by
  let σ := C.limit
  have lim {ι : Type} [Finite ι] {A : Ω.Sub ι} {Y} {Z : C.T → Ω.Sub ι} [HasLim Z] (a : v.Values A Y) (t) : σ A = ulim C.𝒰 Z := C.limit_eq a t
  let j := C.const.codRestrict v.const C.const_mem
  let a := SubField.inclusion v.const_le
  let y := (C.const.upow C.𝒰).comp C.value
  have far : IsFree j 𝓕.const (σ.toSitedFieldEmbedding.comp a) y := by
    convert (IsFree.map_iff (v.const.incl.upow C.𝒰)).2 (.upow j C.value C.value_const) using 1 <;> refine SitedFieldEmbedding.ext fun _ _ X => ?_
    · simpa [a] using lim (Z := fun _ => v.const.incl X) (v.values_const (v.const.incl_mem X)) (by simp)
    · obtain ⟨Z, _, e⟩ := exists_ultralimit_eq (C.value X); simp [y, j, ← e]
  let N := σ.toSitedFieldEmbedding.range.preimage y
  let c := 𝓕.const.codRestrict N fun _ _ X => σ.toSitedFieldEmbedding.range_apply.2 ⟨_, (far.agree X).symm⟩
  obtain ⟨b, lift⟩ := σ.toSitedFieldEmbedding.exists_lift (y.comp N.incl) fun _ _ => N.incl_mem
  have free : IsFree j c a b := (IsFree.map_iff σ.toSitedFieldEmbedding).1 <| by
    rw [show σ.toSitedFieldEmbedding.comp b = y.comp N.incl from SitedFieldEmbedding.ext fun _ _ => lift]; exact far.comp _ fun _ => SitedFieldEmbedding.incl_codRestrict ..
  have both {X : Fn.Sub Unit} {A} (e : σ.toSitedFieldEmbedding A = y X) : ∃ Y, N.incl Y = X ∧ b Y = A :=
    (N.exists_incl (σ.toSitedFieldEmbedding.range_apply.2 ⟨_, e⟩)).imp fun Y r => ⟨r, σ.toSitedFieldEmbedding.eq_iff.1 (by rw [lift, e, SitedFieldEmbedding.comp_apply, r])⟩
  have cartan (r : ℛ.R) : ∃ u ∈ ℛ.U, ∀ p, σ.toSitedFieldEmbedding (C.side.act (r * u⁻¹) (C.side.gen p)) = y (C.farSide.act (r * u⁻¹) (C.farSide.gen p)) := by
    obtain ⟨u, p, w, q, h, rfl, s⟩ := C.special r
    refine ⟨w, q, fun i => ?_⟩
    rw [mul_inv_cancel_right, Action.mul_apply, Action.mul_apply, Translates.act_gen _ _ p, Translates.act_gen _ _ p]
    simp only [farSide_act, side_act, farSide_gen, side_gen, ℛ.restrict_apply, ← Action.mul_apply]
    simpa [y, C.mem] using s i.1 _ i.2.2
  have gal := C.isGalois
  obtain ⟨β, f, free, m, lower⟩ := gal.exists_matches (ρ := C.farSide) free far N.incl (fun _ => SitedFieldEmbedding.incl_codRestrict ..) fun r =>
    (cartan r).imp fun u h => ⟨h.1, fun p => both (h.2 p)⟩
  obtain ⟨α, keeps, twist⟩ := gal.exists_twist free m
  have gen (p) : β (C.farSide.gen p) = C.side.gen p ∧ σ.toSitedFieldEmbedding (C.side.gen p) = y (C.farSide.gen p) := by
    obtain ⟨u, n, e⟩ := cartan 1
    simp only [one_mul, Translates.act_gen _ _ (inv_mem n)] at e
    obtain ⟨Y, r, s⟩ := both (e p)
    exact ⟨by rw [← r, ← s, ← lower]; rfl, e p⟩
  have all ⦃ι : Type⦄ [Finite ι] (X : v.field.lin.Sub ι) : (a.range ⊔ β.range) (SitedFieldEmbedding.id _ X) :=
    C.side.mem (fun _ _ C => SubField.sup_left (a.range_self C)) (fun i g => SubField.sup_right (m.range ℛ.compact i g)) X
  have finite {c} (p : ℛ.proj c = 1) {ι : Type} [Finite ι] (X : Fn.Sub ι) : β (𝓕.translate c X) = v.act.toAction c (β X) := by
    refine C.farSide.mem (N := .equalizer (β.comp (𝓕.translate c)) ((v.act.toAction c).comp β))
      (fun _ _ X => v.field.incl.eq_iff.1 (by simp [free.agree, a, v.act_const])) (fun ⟨i, d, q⟩ r => ?_) X
    have e := (gen (i, ⟨d * c, by simp [p, q]⟩)).1
    have k := (gen (i, ⟨d, q⟩)).1
    simp only [farSide_act, side_act, farSide_gen, side_gen, ℛ.restrict_apply, Action.mul_apply] at e k twist
    simp only [SubField.equalizer_apply, SitedFieldEmbedding.comp_apply, farSide_act, farSide_gen, ℛ.restrict_apply]
    rw [← Action.mul_apply, ← (ℛ.commute p r).eq, Action.mul_apply, twist, twist, e, k, ← Action.mul_apply, (ℛ.commute p _).eq, Action.mul_apply]
  have const {ι : Type} [Finite ι] (X : E.Sub ι) : v.field.incl (β (𝓕.const X)) = C.const X := by simp [free.agree, a, j]
  refine ⟨α, ⟨v.field.incl.comp β, fun X => by simpa [const] using C.const_mem X, fun _ => v.field.incl_mem _, fun _ _ X x => ?_, fun g X => ?_,
    fun {_ _ X Y} h ε p => ?_⟩, keeps, SitedFieldEmbedding.ext fun _ _ => const, fun i => ?_⟩
  · obtain ⟨X, rfl⟩ := v.field.exists_incl x
    exact (sup_le (a.range_le.2 fun _ _ X => SubField.sup_left (by simp [a])) (β.range_le.2 fun _ _ X => SubField.sup_right (SitedFieldEmbedding.range_self _ X)) :
      _ ≤ (v.const ⊔ (v.field.incl.comp β).range).preimage v.field.incl) (all X)
  · obtain ⟨c, r, p, rfl⟩ := ℛ.exists_eq g
    simp only [farSide_act, side_act, ℛ.restrict_apply] at twist
    simp [Action.mul_apply, twist, finite p, ℛ.extend_eq_self α p, v.act.mul_apply]
  · obtain ⟨τ, l, r⟩ := free.exists_emb (fun X => free.zeroEntropy (gal.entropy _)) far
    obtain ⟨u, -, e⟩ := gal.conjugate (τ.after (.id _) all) σ.toSitedFieldEmbedding (fun X => (l X).symm) fun p => by
      rw [(gen p).2, ← r, (gen p).1]; rfl
    obtain ⟨u, rfl⟩ := α.surjective u
    obtain ⟨Z, _, z⟩ := exists_ultralimit_eq (C.value (C.farSide.act u X))
    obtain ⟨R, c, o⟩ := exists_on (v.field.incl (β X))
    obtain ⟨W, w, o⟩ := v.exists_values (v.field.incl_mem _) o
    have : HasLim fun t => W (C.pt t) := .of_on c fun _ => (o _).2
    have e : ulim C.𝒰 (fun t => W (C.pt t)) = ulim C.𝒰 fun t => C.const (Z t) := by
      rw [← lim w (by simp), ← PartialFieldEmb.toFEmb_apply, e, ← twist, PartialFieldEmb.after_apply, SitedFieldEmbedding.id_apply, r, SitedFieldEmbedding.comp_apply, ← z, SitedFieldEmbedding.uprod_ultralimit]
    refine C.tendsto.frequently (((((v.tendsto_dist h w).comp C.tendsto).add (ultralimit_eq_iff.1 e)).eventually_le_const (by simpa using p)).mono
      fun t d => ⟨Z t, ?_⟩).frequently
    rw [SitedFieldEmbedding.comp_apply, const]; exact (dist_triangle ..).trans d
  · simpa [Action.one_apply, C.mem] using congrArg (v.field.incl ·) (gen (i, ⟨1, map_one _⟩)).1

end Comparison
end Functions
end SteinbergForms
