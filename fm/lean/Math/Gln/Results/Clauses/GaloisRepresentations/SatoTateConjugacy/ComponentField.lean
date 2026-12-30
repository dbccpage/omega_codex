import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Steps
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.SmallSubgroups

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Topology Function
open GeneralLinearForms.Unique (Cpt componentMapKernel proj exists_small s_small)

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param MainClauses.ArithmeticGeometry.Joint
open CharactersWithLocalConditions (Fld)
open Lift (U)
open Transfer (Grp)

namespace Field

theorem discrete (G Q : Cpt) {n : ℕ} (j : G →ₜ* U n) (inj : Injective j) (p : G →ₜ* Q) (onto : Surjective p)
    (fin : ∀ (d : ℕ) (r : Q →ₜ* U d), (Set.range r).Finite) : DiscreteTopology Q := by
  have : TotallyDisconnectedSpace Q := ⟨fun S _ c a ha b hb => by
    by_contra ne
    obtain ⟨d, r, h⟩ := exists_small Q (V := {a * b⁻¹}ᶜ) (isOpen_compl_singleton.mem_nhds fun e => ne (mul_inv_eq_one.1 (Eq.symm e)))
    have e : r a = r b := c.constant_of_mapsTo (fin d r).isDiscrete r.continuous.continuousOn (fun x _ => ⟨x, rfl⟩) ha hb
    exact h (show r (a * b⁻¹) = 1 by rw [map_mul, map_inv, e, mul_inv_cancel]) rfl⟩
  have o := (s_small G Q p onto).1 n j
  have e : p '' componentMapKernel j = {1} := Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, one_mem _, map_one p⟩, fun _ ⟨g, m, e⟩ => by
    rw [← e, inj (show j g = j 1 from Eq.trans m (map_one j).symm), map_one]⟩
  exact discreteTopology_of_isOpen_singleton_one (e ▸ o)

theorem conj_mem {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {A : Subgroup H} {S : Set H} (h : ∀ a ∈ A, ∀ u ∈ S, a * u * a⁻¹ ∈ S) {y m : H}
    (hy : y ∈ A.topologicalClosure) (hm : m ∈ (Subgroup.closure S).topologicalClosure) : y * m * y⁻¹ ∈ (Subgroup.closure S).topologicalClosure :=
  map_mem_closure₂ (f := fun a b : H => a * b * a⁻¹) ((continuous_fst.mul continuous_snd).mul continuous_fst.inv) hy hm fun a ha _ hb =>
    (Subgroup.closure_le ((Subgroup.closure S).comap (MulAut.conj a).toMonoidHom)).2 (fun u hu => Subgroup.subset_closure (k := S) (h a ha u hu)) hb

variable {D : Datum} {k : Fld} {n : ℕ}

theorem isOpen_fixing (N : Fld) [FiniteDimensional ℚ N] : ∃ W : Subgroup Gal(Qb/k), IsOpen (W : Set Gal(Qb/k)) ∧ ∀ σ ∈ W, ∀ a : N, σ a = a := by
  let b := Module.finBasis ℚ N
  refine ⟨⨅ i, MulAction.stabilizer _ (b i : Qb), ?_, fun σ m a => ?_⟩
  · rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i => stabilizer_isOpen_of_isIntegral _
  · exact LinearMap.congr_fun (b.ext (f₁ := (σ.restrictScalars ℚ).toLinearMap ∘ₗ N.val.toLinearMap) (f₂ := N.val.toLinearMap) fun i => Subgroup.mem_iInf.1 m i) a

theorem galois {Q : Type} [Group Q] (φ : Grp D k →* Q) (onto : Surjective φ) (N : Fld) [FiniteDimensional ℚ N] (h : ∀ z : Grp D k, D.gal z ∈ CharactersWithLocalConditions.Gal N → φ z = 1) :
    ∃ (L : IntermediateField k Qb) (q : Q →* Gal(L/k)), FiniteDimensional k L ∧ IsGalois k L ∧ Bijective q ∧ ∀ z (a : L), (q (φ z) a : Qb) = D.gal z a := by
  have : IsGalois ℚ Qb := ⟨⟩
  have : IsGalois k Qb := IsGalois.tower_top_of_isGalois ℚ k Qb
  let ψ : Grp D k →* Gal(Qb/k) := k.fixingSubgroupEquiv.toMonoidHom.comp (D.gal.subgroupComap (CharactersWithLocalConditions.Gal k))
  have ap (z a) : ψ z a = D.gal z a := rfl
  have sψ : Surjective ψ := k.fixingSubgroupEquiv.surjective.comp (D.gal.subgroupComap_surjective _ D.onto)
  obtain ⟨W, o, w⟩ := isOpen_fixing (k := k) N
  have kill (z) (m : ψ z ∈ W) : z ∈ φ.ker := h z ((IntermediateField.mem_fixingSubgroup_iff N _).2 fun a ha => w _ m ⟨a, ha⟩)
  let V := φ.ker.map ψ
  have oV : IsOpen (V : Set Gal(Qb/k)) := Subgroup.isOpen_mono (H₁ := W) (fun σ m => (sψ σ).elim fun z e => ⟨z, kill z (by rw [e]; exact m), e⟩) o
  have e : (IntermediateField.fixedField V).fixingSubgroup = V := InfiniteGalois.fixingSubgroup_fixedField ⟨V, V.isClosed_of_isOpen oV⟩
  obtain ⟨fd, g⟩ := (InfiniteGalois.isOpen_and_normal_iff_finite_and_isGalois (IntermediateField.fixedField V)).1 (by rw [e]; exact ⟨oV, Subgroup.Normal.map inferInstance ψ sψ⟩)
  let θ := (AlgEquiv.restrictNormalHom (IntermediateField.fixedField V)).comp ψ
  have ker : θ.ker = φ.ker := by
    rw [← MonoidHom.comap_ker, IntermediateField.restrictNormalHom_ker, e]
    exact Subgroup.comap_map_eq_self fun z m => kill z (by rw [MonoidHom.mem_ker.1 m]; exact one_mem W)
  let q := φ.liftOfSurjective onto ⟨θ, ker.ge⟩
  have hq (z) : q (φ z) = θ z := φ.liftOfRightInverse_comp_apply _ _ _ z
  refine ⟨_, q, fd, g, ⟨(injective_iff_map_eq_one q).2 (onto.forall.2 fun z m => ker.le ((hq z).symm.trans m)), fun s => ?_⟩, fun z a => ?_⟩
  · obtain ⟨z, e⟩ := ((AlgEquiv.restrictNormalHom_surjective Qb).comp sψ) s
    exact ⟨φ z, (hq z).trans e⟩
  · rw [hq]
    exact AlgEquiv.restrictNormalHom_apply _ _ a

variable (k) in
def el (x : D.Z) (t : ℂˣ) : Grp D k := ⟨x⁻¹ * D.ι t * x, by rw [Subgroup.mem_comap, map_mul, map_mul, D.ι_gal, mul_one, map_inv, inv_mul_cancel]; exact one_mem _⟩

theorem matrix_conj_eq_val (ρ : Rep D k n) (x t) : mat ρ (x⁻¹ * D.ι t * x) = (ρ (el k x t)).val := dite_eq_left (el k x t).2

def gen (ρ : Rep D k n) : Subgroup (image ρ) := (Subgroup.closure {u : U n | ∃ x t, u.val = mat ρ (x⁻¹ * D.ι t * x)}).topologicalClosure.subgroupOf _

theorem toImage_el_mem_gen (ρ : Rep D k n) (x t) : toImage ρ (el k x t) ∈ gen ρ :=
  Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨x, t, (matrix_conj_eq_val ρ x t).symm⟩)

theorem normal (ρ : Rep D k n) : (gen ρ).Normal := ⟨fun m hm y => by
  refine conj_mem ?_ y.2 hm
  rintro _ ⟨z, rfl⟩ u ⟨x, t, e⟩
  obtain rfl : u = ρ (el k x t) := Subtype.ext (e.trans (matrix_conj_eq_val ρ x t))
  refine ⟨x * z.1⁻¹, t, ?_⟩
  have : el k (x * z.1⁻¹) t = z * el k x t * z⁻¹ := Subtype.ext (by
    change (x * z.1⁻¹)⁻¹ * D.ι t * (x * z.1⁻¹) = z.1 * (x⁻¹ * D.ι t * x) * z.1⁻¹
    group)
  rw [matrix_conj_eq_val, this, map_mul, map_mul, map_inv]
  rfl⟩

theorem gen_le (ρ : Rep D k n) {y : image ρ} (m : y ∈ gen ρ) : y ∈ connectedComponent 1 := by
  have c : IsClosed ((Subgroup.connectedComponentOfOne (image ρ)).map (image ρ).subtype : Set (U n)) :=
    (Subgroup.isClosed_topologicalClosure _).isClosedMap_subtype_val _ isClosed_connectedComponent
  obtain ⟨y', a, e⟩ := Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 (by
    rintro u ⟨x, t, e⟩
    have : Continuous fun s => toImage ρ (el k x s) := (toImage ρ).continuous.comp (((continuous_const.mul D.ι_cont).mul continuous_const).subtype_mk _)
    have one : el k x 1 = 1 := Subtype.ext (by change x⁻¹ * D.ι 1 * x = 1; rw [map_one, mul_one, inv_mul_cancel])
    exact ⟨toImage ρ (el k x t), (isPreconnected_range this).subset_connectedComponent ⟨1, by simp only [one, map_one]⟩ ⟨t, rfl⟩, Subtype.ext (e.trans (matrix_conj_eq_val ρ x t)).symm⟩)) c m
  exact Subtype.ext e ▸ a

theorem dense (ρ : Rep D k n) : DenseRange (toImage ρ) := fun y => by
  rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, ← Set.range_comp]
  exact y.2

theorem artin [NumberField k] (h : In D k) (ρ : Rep D k n) (e : ∀ x t, ρ (el k x t) = 1) :
    (Set.range ρ).Finite ∧ ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ z : Grp D k, D.gal z ∈ CharactersWithLocalConditions.Gal N → ρ z = 1 := by
  obtain ⟨b, hb⟩ := (h.par.bijection n).sums
  obtain ⟨-, a, c, d⟩ := h.par.galois n _ ρ ((hb _ ρ).1 (b.apply_symm_apply _))
  have t := c.2 fun x t => (matrix_conj_eq_val ρ x t).trans (congrArg Subtype.val (e x t))
  obtain ⟨r, ⟨-, N, fd, o⟩, v⟩ := d.1 t
  exact ⟨a.1 t, N, fd, fun z m => Subtype.ext ((dite_eq_left z.2 : mat ρ z = (ρ z).val).symm.trans ((v z).trans (o _ m)))⟩

end Field
open Field

theorem s_field : St_field := fun D k _ h n ρ => by
  choose z hz using h.sums.frobenius
  have := ((h.sums.single n ρ).1 z hz).compact
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  have := normal ρ
  have : IsClosed (gen ρ : Set (image ρ)) := (Subgroup.isClosed_topologicalClosure _).preimage continuous_subtype_val
  let φ := (proj (gen ρ)).comp (toImage ρ)
  have dn : DenseRange φ := QuotientGroup.mk_surjective.denseRange.comp (dense ρ) QuotientGroup.continuous_mk
  have art (d : ℕ) (r : image ρ ⧸ gen ρ →ₜ* U d) := artin h (r.comp φ) fun x t =>
    (congrArg r ((QuotientGroup.eq_one_iff _).2 (toImage_el_mem_gen ρ x t))).trans (map_one r)
  have : DiscreteTopology (image ρ ⧸ gen ρ) := discrete ⟨image ρ⟩ ⟨image ρ ⧸ gen ρ⟩ ⟨(image ρ).subtype, continuous_subtype_val⟩ Subtype.val_injective (proj _) QuotientGroup.mk_surjective
    fun d r => (art d r).1.subset (Set.range_subset_iff.2 fun x => dn.induction_on x ((art d r).1.isClosed.preimage r.continuous) fun w => ⟨w, rfl⟩)
  obtain ⟨d, r, inj⟩ := exists_small ⟨image ρ ⧸ gen ρ⟩ (V := {1}) ((isOpen_discrete _).mem_nhds rfl)
  obtain ⟨N, fd, kill⟩ := (art d r).2
  obtain ⟨L, q, f, g, b, e⟩ := galois φ.toMonoidHom (fun x => dn.induction_on x (isClosed_discrete _) fun w => ⟨w, rfl⟩) N fun w m => inj (kill w m)
  have one (y : image ρ) : q.comp (QuotientGroup.mk' (gen ρ)) y = 1 ↔ y ∈ gen ρ := (map_eq_one_iff q b.1).trans (QuotientGroup.eq_one_iff y)
  exact ⟨L, q.comp (QuotientGroup.mk' _), f, g, ⟨b.2.comp QuotientGroup.mk_surjective, fun y => (one y).trans ⟨gen_le ρ, fun m => (QuotientGroup.eq_one_iff y).1
    (isPreconnected_connectedComponent.constant QuotientGroup.continuous_mk.continuousOn m mem_connectedComponent)⟩⟩, e, one⟩

end MainClauses.ArithmeticGeometry.Name
