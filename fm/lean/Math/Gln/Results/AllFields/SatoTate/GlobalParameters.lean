import Gln.Results.AllFields.SatoTate.Reduction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter

namespace SectionsAndComplements.Close.Gb
open LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicRepresentationsGL (plE)
open AutomorphicTensorProduct (satI)
open AutomorphicRepresentation (Fam)
open CompletedLFunctionResults (HasFrobeniusEigenvalues)
open Transfer (Grp)
open MainClauses.ArithmeticGeometry.Param (Rep Classes mat mat_coe on_mat)
open Model (Isobaric)
open Joint (image)

variable {D : Datum} {n : ℕ} {F : Type} [Field F] [NumberField F] {k k' : Fld} [NumberField k] [NumberField k'] {σ : k ≃+* F} {σ' : k' ≃+* F} {rec : LocalCorrespondence.Rec} {x : D.Z}

namespace Par

theorem unr_conj {ε ε' : F →+* Qb} (e : ∀ a, ε' a = D.gal x (ε a)) {R : D.Z → Mat n} {v a} (h : D.Unr ε R v a) : D.Unr ε' (fun z => R (x⁻¹ * z * x)) v a := by
  obtain rfl : ε' = (D.gal x : Qb →+* Qb).comp ε := RingHom.ext e
  rintro p y g m c ⟨w, w', i, j, s, d⟩
  have key (b : 𝓞 Qb) : b ∈ D.prime p (y * x) ↔ D.gal x • b ∈ D.prime p y := by
    show D.gal (y * x) • b ∈ D.P p ↔ D.gal y • D.gal x • b ∈ D.P p
    rw [map_mul, mul_smul]
  refine .trans (congrArg (fun z => (R z).trace) ?_) (h p (y * x) ((D.gal x)⁻¹ * g * D.gal x) m c ⟨fun a => (w a).trans (key (RingOfIntegers.mapRingHom ε a)).symm,
    fun a => (congrArg (D.gal x).symm (w' a)).trans ((D.gal x).symm_apply_apply _), i, j, s, fun b => (key _).2 ?_⟩)
  · simp [Datum.loc, mul_assoc]
  · rw [smul_sub, smul_pow', smul_pow', mul_smul, mul_smul, smul_inv_smul]
    exact d _

omit [NumberField k] [NumberField k'] in
theorem image_conj {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {φ : Grp D k →ₜ* H} {φ' : Grp D k' →ₜ* H} {c : Grp D k' → Grp D k} (s : c.Surjective)
    {a : H} (e : ∀ z, φ' z = a * φ (c z) * a⁻¹) (y) : y ∈ image φ ↔ a * y * a⁻¹ ∈ image φ' := by
  let t := (Homeomorph.mulLeft a).trans (Homeomorph.mulRight a⁻¹)
  have : Set.range φ = t ⁻¹' Set.range φ' :=
    Set.ext fun y => (Set.mem_range.trans s.exists).trans (exists_congr fun z => t.injective.eq_iff.symm.trans (Eq.congr_left (e z).symm))
  show y ∈ closure (Set.range φ) ↔ y ∈ t ⁻¹' closure (Set.range φ')
  rw [t.preimage_closure, this]

variable (h : D.IsLanglands)
include h

omit [NumberField F] in
theorem mem_iff (σ : k ≃+* F) (z) : z ∈ (Gal k).comap D.gal ↔ ∀ a, D.gal z (embedding σ a) = embedding σ a :=
  (Transfer.Global.mem (Pairs.base h) z).symm.trans σ.symm.surjective.forall

omit [NumberField F] in
theorem exists_conj (e : ∀ a, embedding σ' a = D.gal x (embedding σ a)) :
    ∃ c : Grp D k' →ₜ* Grp D k, Function.Surjective c ∧ ∀ n (ρ : Rep D k n), mat (ρ.comp c) = fun z => mat ρ (x⁻¹ * z * x) := by
  have m (z) : z ∈ (Gal k').comap D.gal ↔ x⁻¹ * z * x ∈ (Gal k).comap D.gal := (mem_iff h σ' z).trans (.trans (forall_congr' fun a => by
    rw [e, map_mul D.gal, map_mul D.gal, map_inv D.gal]
    exact (D.gal x).symm_apply_eq.symm) (mem_iff h σ _).symm)
  have g (z : D.Z) : x⁻¹ * (x * z * x⁻¹) * x = z := by group
  refine ⟨⟨MonoidHom.mk' (fun z => ⟨x⁻¹ * z * x, (m z).1 z.2⟩) fun a b => Subtype.ext ?_, ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _⟩,
    fun z => ⟨⟨x * z * x⁻¹, (m _).2 (by rw [g]; exact z.2)⟩, Subtype.ext (g z)⟩, fun n ρ => funext fun z => ?_⟩
  · show x⁻¹ * (a.1 * b.1) * x = x⁻¹ * a.1 * x * (x⁻¹ * b.1 * x)
    group
  · by_cases j : z ∈ (Gal k').comap D.gal
    · exact (mat_coe _ ⟨z, j⟩).trans (mat_coe ρ ⟨_, (m z).1 j⟩).symm
    · exact ((on_mat _).off z j).trans ((on_mat ρ).off _ (mt (m z).2 j)).symm

variable (b : Base rec σ) {ψ : Fam F n} {ρ : Rep D k n}
include b

theorem weak : IsParameter σ ψ ρ ↔ Isobaric rec ψ {0} ∧ ∃ a, HasFrobeniusEigenvalues ψ a ∧ ∀ᶠ v in cofinite, D.Unr (embedding σ) (mat ρ) v (a v) := by
  have K A := (((globalCorrespondence.2.2 D h k).bijection n).characters A ρ).2
  refine ⟨fun ⟨A, s, p⟩ => ⟨(b.forms.isobaric n ψ).2.2.2 ⟨A, s, p.unitary⟩, _, (b.frob n ψ A _ s).2 .rfl,
    ((plE σ).injective.tendsto_cofinite.eventually ((K A).1 p).2.2).mono fun v u => (b.unr D n _ v _).2 u⟩, fun ⟨i, a, f, u⟩ => ?_⟩
  obtain ⟨A, s, t⟩ := (b.forms.isobaric n ψ).2.2.1 i
  have : ∀ᶠ v in cofinite, D.Unr (inc k) (mat ρ) (plE σ v) (satI A (plE σ v)) :=
    (u.and ((b.frob n ψ A a s).1 f)).mono fun v c => (b.unr D n _ v _).1 ((congrArg (D.Unr _ _ v) c.2).mpr c.1)
  exact ⟨A, s, (K A).2 ⟨t, Param.isRep_mat ρ (Pairs.base h), ((plE σ).symm.injective.tendsto_cofinite.eventually this).mono fun v c => by rwa [Equiv.apply_symm_apply] at c⟩⟩

theorem class_iff (p : IsParameter σ ψ ρ) (ρ' : Rep D k n) : IsParameter σ ψ ρ' ↔ (Quot.mk _ ρ : Classes D k n) = Quot.mk _ ρ' := by
  obtain ⟨A, s, p⟩ := p
  have O := (globalCorrespondence.2.2 D h k).bijection n
  obtain ⟨e, he⟩ := O.sums
  exact (b.parameter D n ψ A ρ' s).trans ((he ⟨A, p.unitary, O.rank A ρ p⟩ ρ').symm.trans (Eq.congr_left ((he _ ρ).2 p)))

end Par

open SectionsAndComplements.Close.Gb.Par in
theorem s_parameters : St_parameters := fun all l ε rec L F _ _ k _ σ D h => by
  have b : Base rec σ := all l ε rec L F k σ
  have B := Pairs.base h
  have O := globalCorrespondence.2.2 D h
  refine ⟨fun n ψ => ⟨fun i => ?_, fun ⟨_, p⟩ => ((weak h b).1 p).1⟩, fun n ρ => ?_, fun n ψ ρ ⟨A, s, p⟩ => ?_, fun _ _ _ => weak h b, fun k' _ σ' => ?_⟩
  · obtain ⟨A, s, t⟩ := (b.forms.isobaric n ψ).2.2.1 i
    obtain ⟨e, he⟩ := ((O k).bijection n).sums
    obtain ⟨ρ, r⟩ := Quot.exists_rep (e ⟨A, t, (b.forms.unique n ψ A s).1⟩)
    exact ⟨ρ, A, s, (he _ ρ).1 r.symm⟩
  · obtain ⟨e, he⟩ := ((O k).bijection n).sums
    have p := (he _ ρ).1 (e.apply_symm_apply _)
    exact (b.family D n _ ρ h p).imp fun ψ s => ⟨_, s, p⟩
  · have K A := (((O k).bijection n).characters A ρ).2.1
    have u := (b.forms.unique n ψ A s).2.1
    refine ⟨fun ψ' => ⟨fun ⟨A', s', p'⟩ => ?_, fun i => ⟨A, (u ψ').2 i, p⟩⟩, fun ρ' => (class_iff h b ⟨A, s, p⟩ ρ').trans (((O k).bijection n).classes ρ ρ').1,
      (b.cuspidal n ψ A s).trans (.trans (.trans (exists_congr fun π => and_iff_left_of_imp fun e => p.unitary π (e.symm ▸ Multiset.mem_singleton_self π)) Multiset.card_eq_one.symm)
        ((GlobalCorrespondence₂.irr B (K A p)).trans (Transfer.Global.irred B (r := ρ.toMonoidHom) (mat_coe ρ))))⟩
    obtain rfl : A' = A := ((B.lawsA k).inj _ _ _ _ _ _ (K A' p') (K A p)).2 fun _ _ => rfl
    exact (u ψ').1 s'
  have b' : Base rec σ' := all l ε rec L F k' σ'
  have one : ∃ x, ∀ a, embedding σ' a = D.gal x (embedding σ a) := ((O k).conjugates k' (σ.trans σ'.symm)).1.imp fun x e a =>
    (congrArg (embedding σ') (σ.apply_symm_apply a).symm).trans (e (σ.symm a))
  have move {x} (e : ∀ a, embedding σ' a = D.gal x (embedding σ a)) {n ψ} {ρ : Rep D k n} {r : Rep D k' n} (m : mat r = fun z => mat ρ (x⁻¹ * z * x)) (p : IsParameter σ ψ ρ) :
      IsParameter σ' ψ r := (weak h b').2 (((weak h b).1 p).imp_right fun ⟨a, f, u⟩ => ⟨a, f, u.mono fun v c => by rw [m]; exact unr_conj e c⟩)
  refine ⟨one, fun x e n ψ ρ ρ' p => ?_, fun J n ψ ρ ρ' p => ?_⟩
  · obtain ⟨c, -, m⟩ := exists_conj h e
    rw [← m]
    exact (class_iff h b' (move e (m n ρ) p) ρ').trans (eq_comm.trans (((O k').bijection n).classes _ _).2)
  · obtain ⟨x, e⟩ := one
    obtain ⟨c, s, m⟩ := exists_conj h e
    choose a ha using fun i => (((O k').bijection _).classes _ _).1.1 ((class_iff h b' (move e (m _ (ρ i)) (p i).1) (ρ' i)).1 (p i).2)
    exact ⟨a, image_conj s fun z => funext fun i => ha i z⟩

end SectionsAndComplements.Close.Gb
