import Gln.GaussianModel.RankTwo.Algebraicity.Blinding.Defs
import Gln.GaussianModel.RankTwo.Algebraicity.Blinding.MeasureSupport
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants

noncomputable section
namespace RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Filter Topology MeasureTheory Set
open scoped RealInnerProductSpace

variable {K N M M' : Ground} {Ω : Lin} [Tensor Ω]

theorem exists_ground [Complete Ω] (m : SitedFieldEmbedding K.k Ω) {F : SubField Ω} (l : m.range ≤ F) (o : F ≤ old m.range) :
    ∃ (M : Ground) (g : K.Hom M) (i : SitedFieldEmbedding M.k Ω), i.comp g.emb = m ∧ i.range = F := by
  have := (m.rich_range.hasPackingsAndSwaps_of_le_of_le l o).isRich_lin
  obtain ⟨g, e⟩ := F.incl.exists_lift m fun _ _ X => F.range_incl.symm ▸ l (m.range_self X)
  exact ⟨_, K.toMap g, F.incl, SitedFieldEmbedding.ext fun _ _ => e, F.range_incl⟩

theorem exists_hom (j : K.Hom N) (f : K.Hom M) (i : SitedFieldEmbedding M.k Ω) (σ : SitedFieldEmbedding N.k Ω) (e : σ.comp j.emb = i.comp f.emb) (h : σ.range ≤ i.range) :
    ∃ τ : N.Hom M, τ.comp j = f ∧ i.comp τ.emb = σ := by
  obtain ⟨τ, t⟩ := i.exists_lift σ (σ.range_le.1 h)
  have c : τ.comp j.emb = f.emb := SitedFieldEmbedding.ext fun _ _ X => i.eq_iff.1 ((t _).trans (fEmb_congr e X))
  exact ⟨⟨τ, j.change.cancel f.change c⟩, Ground.Hom.ext c, SitedFieldEmbedding.ext fun _ _ => t⟩

variable {j : K.Hom N} {f : K.Hom M} {f' : K.Hom M'}

namespace Pair
variable (p : Pair j f)

def Generated : Prop := p.right.emb.range ⊔ p.left.emb.range = ⊤

theorem Generated.exists_hom {p q : Pair j f} (h : p.Generated) (e : p.type = q.type) : ∃ ρ : p.Ω.Hom q.Ω, ρ.comp p.right = q.right ∧ ρ.comp p.left = q.left := by
  have x := exists_partialFieldEmb_over e
  rw [Family.field_ofEmb, h] at x
  obtain ⟨σ, a, b⟩ := x
  have c : σ.total.comp p.right.emb = q.right.emb := SitedFieldEmbedding.ext fun _ _ => a
  exact ⟨⟨_, p.right.change.cancel q.right.change c⟩, Ground.Hom.ext c, Ground.Hom.ext (fEmb_ext_fin b)⟩

theorem abs_inner_le (V W) : |p.inner V W| ≤ ‖V‖ * ‖W‖ := (abs_real_inner_le_norm ..).trans (by simp)

theorem exists_tendsto {I : Type} (𝒰 : Ultrafilter I) (p : I → Pair j f) : ∃ q : Pair j f, Tendsto (fun i => (p i).type) 𝒰 (𝓝 q.type) := by
  let r := M.toMap (.ulim 𝒰 fun i => (p i).right.emb)
  have c : (SitedFieldEmbedding.ulim 𝒰 fun i => (p i).left.emb).comp j.emb = (r.comp f).emb :=
    SitedFieldEmbedding.ext fun _ _ X => congrArg (ulim 𝒰) (funext fun i => congrArg (·.emb X) (p i).comm)
  exact ⟨⟨_, ⟨_, j.change.cancel (r.comp f).change c⟩, r, Ground.Hom.ext c⟩, (FieldUltraproduct.ultra 𝒰 _).tendsto_typeOver (B := fun i => .ofEmb (p i).left.emb.toEmb)
    (fun _ X => let ⟨S, c, o⟩ := exists_on X; ⟨S, c, fun i => (p i).left.emb.on o⟩) _⟩

instance : CompactSpace (range (type (j := j) (f := f))) := ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => by
  obtain ⟨q, t⟩ := exists_tendsto 𝒰 (rangeSplitting type)
  exact ⟨⟨_, q, rfl⟩, trivial, tendsto_id'.1 (tendsto_subtype_rng.2 (t.congr (apply_rangeSplitting _)))⟩⟩

end Pair

variable [Products] (V : N.S.Prim) (W : M.S.Prim)

variable (j f) in
theorem product_spec : letI F := product j f V W
    Continuous F ∧ Measurable F ∧ (∀ t, |F t| ≤ ‖V‖ * ‖W‖) ∧ ∀ p : Pair j f, F p.type = p.inner V W := by
  have e := Function.FactorsThrough.extend_apply (f := Pair.type) (g := fun p : Pair j f => p.inner V W) (fun p q h =>
    tendsto_const_nhds_iff.1 (Products.tendsto (𝒰 := pure ()) V W (tendsto_const_nhds_iff.2 h))) 0
  obtain ⟨G, c, m, b, k⟩ := exists_extension (F := Pair.type.extend (fun p : Pair j f => p.inner V W) 0) (r := ‖V‖ * ‖W‖)
    (isCompact_iff_compactSpace (s := range (Pair.type (j := j) (f := f))) |>.2 inferInstance) (by
      rw [continuousOn_iff_continuous_domRestrict, continuous_iff_ultrafilter]
      rintro ⟨_, q, rfl⟩ 𝒰 l
      have := Products.tendsto (q := q) V W ((tendsto_subtype_rng.1 (tendsto_id'.2 l)).congr fun t => (apply_rangeSplitting _ t).symm)
      rw [← e q] at this
      exact this.congr fun t => (e _).symm.trans (congrArg _ (apply_rangeSplitting _ t)))
    (by positivity) (by simp [e, Pair.abs_inner_le])
  exact Classical.epsilon_spec (p := fun F => Continuous F ∧ Measurable F ∧ (∀ t, |F t| ≤ ‖V‖ * ‖W‖) ∧ ∀ p : Pair j f, F p.type = p.inner V W)
    ⟨G, c, m, b, fun p => (k ⟨p, rfl⟩).trans (e p)⟩

@[fun_prop] theorem continuous_product : Continuous (product j f V W) := (product_spec ..).1
@[fun_prop] theorem measurable_product : Measurable (product j f V W) := (product_spec ..).2.1
theorem abs_product_le (t) : |product j f V W t| ≤ ‖V‖ * ‖W‖ := (product_spec ..).2.2.1 t
@[simp] theorem product_type (p : Pair j f) : product j f V W p.type = p.inner V W := (product_spec ..).2.2.2 p

theorem product_below (ρ : M.Hom M') (p : Pair j f') (e : ρ.comp f = f') : product j f V W (below ρ.emb p.type) = p.inner V (ρ.prim W) := by
  subst e
  simpa [Pair.type, Pair.inner] using! product_type V W ⟨p.Ω, p.left, p.right.comp ρ, p.comm⟩

end RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality
