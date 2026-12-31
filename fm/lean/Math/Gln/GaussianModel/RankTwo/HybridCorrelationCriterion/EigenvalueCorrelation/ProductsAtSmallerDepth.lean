import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.ReducedRanks
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.EigenvalueCorrelation.Defs
import Gln.GaussianModel.RankTwo.Descent.Sides.NearClasses

noncomputable section
namespace RankTwoForms.Hybrid.EigenvalueCorrelation
open GaussianFoundations GaussianFoundations.Galois Maass Descent Surf Arithmetic.ArithmeticSynthesis Filter Topology
open scoped RealInnerProductSpace

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {A B B' K M N N' U : Coeff S}

@[simps] def ultraproductSpec {I : Type} (𝒰 : Ultrafilter I) {A B : I → Coeff S} (x : ∀ i, (A i).Spec (B i)) : (uprod 𝒰 A).Spec (uprod 𝒰 B) :=
  ⟨.uprod 𝒰 fun i => (x i).point, Point.ext fun _ _ _ => by simp⟩

theorem exists_spec {x : A.Spec B'} {y : A.Spec B} (d : Onto x.point) (h : Below y.point x.point) : ∃ z : B'.Spec B, z.comp x = y :=
  let ⟨z, e⟩ := d.exists_point y.point h
  ⟨⟨z, Point.ext fun _ _ X => by simpa using e (A.f X)⟩, spec_ext fun _ _ => e⟩

theorem exists_hom {x : A.Spec B'} {y : A.Spec B} (d : Onto x.point) (h : HaveEqualRanks x.point y.point) : ∃ σ : B'.Hom B, σ.spec.comp x = y :=
  let ⟨z, e⟩ := d.exists_emb h
  ⟨⟨z, SitedFieldEmbedding.ext fun _ _ X => by simpa using e (A.f X)⟩, spec_ext fun _ _ => e⟩

theorem Below.exists_hom {x : U.Spec B'} {y : U.Spec B} (h : Below y.point x.point) {β : M.Hom U} {e : M.Hom B} (c : y.comp β.spec = e.spec) :
    ∃ e' : M.Hom B', x.comp β.spec = e'.spec := by
  refine (EigenvalueCorrelation.exists_hom (x := M.id.spec) (fun _ _ => denseRange_id) fun _ _ _ _ f X => le_antisymm ?_ ?_).imp fun _ => Eq.symm
  · exact (rk_mono ((x.comp β.spec).point.map_le X f)).trans_eq ((x.comp β.spec).point.rk_eq _)
  · refine le_trans (Eq.le ?_) (h f (β.emb X))
    rw [show y.point (β.emb X) = e.emb X from congr($(c).point X), ← Hom.map_map, Emb.rk_eq]; rfl

theorem exists_factor (x : U.Spec B) (α : A.Hom U) (b : K.Hom A) (o : ∀ ⦃ι : Type⦄ [Finite ι] (X : A.k.Sub ι), old (α.comp b).emb.range (α.emb X))
    {σ : K.Hom B} (c : x.comp (α.comp b).spec = σ.spec) : ∃ (N : Coeff S) (ρ : A.Spec N) (i : N.Hom B), Onto ρ.point ∧ i.spec.comp ρ = x.comp α.spec := by
  obtain ⟨N, _, _, _, ρ, i, onto, eq⟩ := exists_image x.point α.emb (α.comp b).emb.rich_range (by rintro _ _ _ ⟨X, -, rfl⟩; exact α.emb.range_self _)
    (by rintro _ _ _ ⟨X, -, rfl⟩; exact o X) ((α.comp b).emb.transfer σ.emb)
    (by rintro _ _ _ ⟨X, -, rfl⟩; exact (SitedFieldEmbedding.transfer_apply ..).trans congr($(c).point X).symm)
  obtain ⟨f, h⟩ := i.exists_lift B.f fun _ _ X => ⟨ρ (A.f X), trivial, (eq _).trans (by simp)⟩
  exact ⟨⟨N, f⟩, ⟨ρ, Point.ext fun _ _ X => i.eq_iff.1 (by simp [eq, h])⟩, ⟨i, SitedFieldEmbedding.ext fun _ _ => h⟩, onto, spec_ext fun _ _ => eq⟩

def Carries (y : N'.Spec N) (η' : N'.surf.Prim) (η : N.surf.Prim) : Prop :=
  ∀ {R' R F : Coeff S} (z : R'.Spec R) {i' : N'.Hom R'} {i : N.Hom R} {e' : F.Hom R'} {e : F.Hom R}, z.comp i'.spec = i.spec.comp y → z.comp e'.spec = e.spec →
    ∀ X, ⟪e'.prim X, i'.prim η'⟫ = ⟪e.prim X, i.prim η⟫

theorem exists_carries {B : Shallow S} {x : N.Spec B.coeff} (y : N'.Spec N) {φ η'} (h : IsNear (x.comp y) φ η') : ∃ η, IsNear x φ η ∧ Carries y η' η := by
  obtain ⟨θ', n', l'⟩ := h.out
  choose ν n' using n'
  choose θ a b using fun q => (n' q).takes.factor (n' q).takes_compl
  have n (q : ℚ) : IsNearSet x {Λ | q < φ Λ} (θ q) (ν q) := ⟨(n' q).measurable, (n' q).near, (b q).1, (b q).2⟩
  refine (h.isType.exists_vector _ (IsNearSet.norm_le n)).imp fun η l => ⟨⟨h.isType, θ, fun q => ⟨_, n q⟩, l⟩, fun z i' i e' e square comm X => ?_⟩
  refine eq_of_forall_dist_le fun ε p => ?_
  obtain ⟨δ, d, le⟩ := exists_pos_mul_lt p (2 * ‖X‖)
  obtain ⟨t, c, -, -, k⟩ := h.isType.exists_steps.choose_spec δ d
  have takes {α β} (h : y.Takes α β) : z.Takes (i'.cl α) (i.cl β) := .map (square ▸ h.extend i)
  have same q : ⟪e'.prim X, i'.prim (θ' q).2⟫ = ⟪e.prim X, i.prim (θ q).2⟫ :=
    (takes (a q).1).inner_eq (d := ![3 * B.sides.1, 3 * B.sides.2]) (by convert takes (a q).2 using 1 <;> ext1 <;> simp) comm X
  have u := (abs_real_inner_le_norm (e.prim X) _).trans (mul_le_mul_of_nonneg_left ((i.prim.norm_map _).trans_le (Near.le_of_sq_le_integral (l t c) k)) (norm_nonneg _))
  have v := (abs_real_inner_le_norm (e'.prim X) _).trans (mul_le_mul_of_nonneg_left ((i'.prim.norm_map _).trans_le (Near.le_of_sq_le_integral (l' t c) k)) (norm_nonneg _))
  simp only [map_sub, map_sum, map_smul, inner_sub_right, inner_sum, inner_smul_right, LinearIsometry.norm_map, same] at u v
  exact (dist_triangle_right ..).trans ((add_le_add v u).trans (by linarith))

theorem Carries.inner_eq {y : N'.Spec N} {η' η} (h : Carries y η' η) {ρ : A.Spec N'} (onto : Onto ρ.point) {b : K.Hom A}
    (o : ∀ ⦃ι : Type⦄ [Finite ι] (X : A.k.Sub ι), old b.emb.range X) {α : A.Hom U} {β : M.Hom U} {c : K.Hom M} (comm : α.comp b = β.comp c)
    {x : U.Spec B} {x' : U.Spec B'} (le : Below x.point x'.point) {i : N.Hom B} {i' : N'.Hom B'} {e : M.Hom B} {e' : M.Hom B'}
    (near : i.spec.comp (y.comp ρ) = x.comp α.spec) (near' : i'.spec.comp ρ = x'.comp α.spec) (far : x.comp β.spec = e.spec) (far' : x'.comp β.spec = e'.spec) (X) :
    ⟪e'.prim X, i'.prim η'⟫ = ⟪e.prim X, i.prim η⟫ := by
  obtain ⟨O, u, eu⟩ := exists_sub U (β.emb.rich_range.hasPackingsAndSwaps_of_le_of_le le_baseConstantPart le_rfl) fun _ _ X => le_baseConstantPart ⟨_, trivial, emb_f _ X⟩
  obtain ⟨α, rfl⟩ := exists_lift u α fun _ _ X => eu ▸ b.emb.rich_range.compatible_with_map (α.emb.toPartialFieldEmb ⊤) le_top
    (by rintro _ _ _ ⟨X, -, rfl⟩; exact ⟨_, trivial, congr($(comm).emb X).symm⟩) trivial (o X)
  obtain ⟨β, rfl⟩ := exists_lift u β fun _ _ X => eu ▸ le_baseConstantPart (β.emb.range_self X)
  obtain ⟨V, v, j, dense, ej⟩ := exists_factor x' u β (fun _ _ X => eu.le (u.emb.range_self X)) far'
  have tests : HaveEqualRanks v.point (x'.comp u.spec).point := fun _ _ _ _ f X => by rw [← ej, ← j.emb.rk_eq, Hom.map_map]; rfl
  obtain ⟨z, ez⟩ := exists_spec (y := x.comp u.spec) dense fun _ _ _ _ f X => (le f _).trans_eq (tests f X)
  have n {ι : Type} [Finite ι] (X : A.k.Sub ι) : j.emb (v.point (α.emb X)) = i'.emb (ρ.point X) := congr($(ej).point _).trans congr($(near').point X).symm
  have f {ι : Type} [Finite ι] (X : M.k.Sub ι) : j.emb (v.point (β.emb X)) = e'.emb X := congr($(ej).point _).trans congr($(far').point X)
  obtain ⟨i', rfl⟩ := exists_lift j i' fun ι _ X => (onto ι).induction_on X ((j.emb.range.preimage i'.emb).closed ι) fun X => ⟨_, trivial, n X⟩
  obtain ⟨e', rfl⟩ := exists_lift j e' fun _ _ X => ⟨_, trivial, f X⟩
  rw [Coeff.Hom.prim_comp, Coeff.Hom.prim_comp, LinearIsometry.inner_map_map]
  refine h z (Coeff.Spec.ext (onto.ext fun _ _ X => ?_)) (spec_ext fun _ _ X => ?_) X
  · exact (congrArg (z.point ·) (j.emb.eq_iff.1 (n X))).symm.trans (congr($(ez).point _).trans congr($(near).point X).symm)
  · exact (congrArg (z.point ·) (j.emb.eq_iff.1 (f X))).symm.trans (congr($(ez).point _).trans congr($(far).point X))

end RankTwoForms.Hybrid.EigenvalueCorrelation
