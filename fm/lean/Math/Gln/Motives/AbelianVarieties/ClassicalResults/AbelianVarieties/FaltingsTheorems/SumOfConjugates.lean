import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.PeriodTheorem.Defs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.FaltingsTheorems.SemisimpleEndomorphisms
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.GaloisDescent
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.Polarisation
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.TorsionPointsShort

set_option autoImplicit false

noncomputable section
namespace AbelianMotives.ClassicalResults₂.PeriodTheorem
open CategoryTheory AlgebraicGeometry MonObj MainClauses.AbelianCuspForms

namespace Down
variable {k G V : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] (ρ : Representation k G V)

def norm (H : Subgroup G) [Fintype (G ⧸ H)] : Module.End k V →ₗ[k] Module.End k V :=
  ∑ q : G ⧸ H, LinearMap.mulLeftRight k (ρ q.out, ρ q.out⁻¹)

variable {ρ}

theorem cancel (σ : G) : ρ σ * ρ σ⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]

theorem norm_apply (H : Subgroup G) [Fintype (G ⧸ H)] (f : Module.End k V) : norm ρ H f = ∑ q : G ⧸ H, ρ q.out * f * ρ q.out⁻¹ := by
  simp only [norm, LinearMap.sum_apply, LinearMap.mulLeftRight_apply]

theorem commute_norm {H : Subgroup G} [Fintype (G ⧸ H)] {f : Module.End k V} (h : ∀ σ ∈ H, Commute (ρ σ) f) (σ : G) :
    Commute (ρ σ) (norm ρ H f) := by
  have key (g : G) : ρ (g : G ⧸ H).out * f * ρ (g : G ⧸ H).out⁻¹ = ρ g * f * ρ g⁻¹ := by
    obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul H g
    rw [e, _root_.mul_inv_rev, map_mul, map_mul, _root_.mul_assoc (ρ g), (h _ t.2).eq]
    simp only [_root_.mul_assoc]
    rw [← _root_.mul_assoc (ρ t), cancel, _root_.one_mul]
  rw [commute_iff_eq, norm_apply, Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv (MulAction.toPerm σ) _ _ fun q => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [show MulAction.toPerm σ (g : G ⧸ H) = ((σ * g : G) : G ⧸ H) from rfl, key, key, map_mul, _root_.mul_assoc _ _ (ρ σ), ← map_mul ρ _ σ,
    _root_.mul_inv_rev, inv_mul_cancel_right]
  simp only [_root_.mul_assoc]

variable [CharZero k]

theorem mem_span (D : AddSubmonoid (Module.End k V)) (conj : ∀ σ, ∀ f ∈ D, ρ σ * f * ρ σ⁻¹ ∈ D)
    (fix : ∀ f ∈ D, ∃ H : Subgroup G, H.FiniteIndex ∧ ∀ σ ∈ H, Commute (ρ σ) f) {v : Module.End k V}
    (m : v ∈ Submodule.span k (D : Set _)) (c : ∀ σ, Commute (ρ σ) v) : v ∈ Submodule.span k {f ∈ D | ∀ σ, Commute (ρ σ) f} := by
  obtain ⟨H, _, m⟩ : ∃ H : Subgroup G, H.FiniteIndex ∧ v ∈ Submodule.span k {f ∈ D | ∀ σ ∈ H, Commute (ρ σ) f} := by
    clear c
    induction m using Submodule.span_induction with
    | mem f h => obtain ⟨H, a, b⟩ := fix f h; exact ⟨H, a, Submodule.subset_span ⟨h, b⟩⟩
    | zero => exact ⟨⊤, inferInstance, zero_mem _⟩
    | add a b _ _ x y =>
      obtain ⟨H, _, x⟩ := x
      obtain ⟨H', _, y⟩ := y
      refine ⟨H ⊓ H', inferInstance, add_mem (Submodule.span_mono ?_ x) (Submodule.span_mono ?_ y)⟩
      exacts [fun f h => ⟨h.1, fun σ s => h.2 σ s.1⟩, fun f h => ⟨h.1, fun σ s => h.2 σ s.2⟩]
    | smul t a _ x => exact x.imp fun H x => ⟨x.1, Submodule.smul_mem _ t x.2⟩
  let _ : Fintype (G ⧸ H) := .ofFinite _
  have e : norm ρ H v = (Fintype.card (G ⧸ H) : k) • v := by
    rw [norm_apply, Finset.sum_congr rfl fun q _ => by rw [(c q.out).eq, _root_.mul_assoc, cancel, _root_.mul_one], Finset.sum_const,
      Nat.cast_smul_eq_nsmul, Finset.card_univ]
  rw [← Submodule.smul_mem_iff _ (show (Fintype.card (G ⧸ H) : k) ≠ 0 from Nat.cast_ne_zero.2 Fintype.card_ne_zero), ← e]
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span (norm ρ H) m)
  rintro _ ⟨f, h, rfl⟩
  exact ⟨by rw [norm_apply]; exact sum_mem fun q _ => conj _ f h.1, commute_norm h.2⟩

end Down
open _root_.AbelianMotives.ClassicalResults₂.PeriodTheorem.Down

theorem lSemi : SemisimpleOfTraceFormNondegenerate := by
  intro k G V _ _ _ _ _ _ ρ H _ nd
  let R := Algebra.adjoin k (ρ '' H)
  have e : R.toSubmodule = Submodule.span k (ρ '' H) := by
    rw [Algebra.adjoin_eq_span, show ρ '' H = (H.toSubmonoid.map ρ : Set _) from rfl, Submonoid.closure_eq]
  have : IsSemisimpleRing R := FaltingsTheorems.Ring.semisimple R fun x hx h => nd x (e.le hx) fun y hy => h y (e.ge hy)
  refine ⟨fun W => ?_⟩
  let W' : Submodule R V :=
    { __ := W.toSubmodule.toAddSubmonoid
      smul_mem' := fun c v hv => by
        have m := e.le c.2
        change c.1 v ∈ W.toSubmodule
        generalize c.1 = a at m
        induction m using Submodule.span_induction with
        | mem a h => obtain ⟨σ, -, rfl⟩ := h; exact W.apply_mem_toSubmodule σ hv
        | zero => exact zero_mem _
        | add a b _ _ x y => exact add_mem x y
        | smul t a _ x => exact W.toSubmodule.smul_mem t x }
  obtain ⟨Q, hQ⟩ := exists_isCompl W'
  obtain ⟨p, hp, comm⟩ : ∃ p : Module.End k V, LinearMap.IsProj W.toSubmodule p ∧ ∀ σ ∈ H, Commute (ρ σ) p := by
    let p := W'.subtype ∘ₗ W'.projectionOnto Q hQ
    exact ⟨p.restrictScalars k, ⟨fun v => (W'.projectionOnto Q hQ v).2,
      fun v hv => congrArg Subtype.val (Submodule.projectionOnto_apply_left hQ ⟨v, hv⟩)⟩,
      fun σ s => LinearMap.ext fun v => (p.map_smul (⟨ρ σ, Algebra.subset_adjoin ⟨σ, s, rfl⟩⟩ : R) v).symm⟩
  let _ : Fintype (G ⧸ H) := .ofFinite _
  have ne : (Fintype.card (G ⧸ H) : k) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have proj : LinearMap.IsProj W.toSubmodule ((Fintype.card (G ⧸ H) : k)⁻¹ • norm ρ H p) := by
    refine ⟨fun v => W.toSubmodule.smul_mem _ ?_, fun v hv => ?_⟩
    · rw [norm_apply, LinearMap.sum_apply]
      exact sum_mem fun q _ => W.apply_mem_toSubmodule _ (hp.map_mem _)
    · rw [LinearMap.smul_apply, inv_smul_eq_iff₀ ne, norm_apply, LinearMap.sum_apply, Nat.cast_smul_eq_nsmul, ← Finset.card_univ,
        ← Finset.sum_const]
      exact Finset.sum_congr rfl fun q _ =>
        (congrArg (ρ q.out) (hp.map_id _ (W.apply_mem_toSubmodule _ hv))).trans (LinearMap.congr_fun (cancel q.out) v)
  refine ⟨⟨LinearMap.ker _, fun σ v hv => ?_⟩, .of_eq (Subrepresentation.toSubmodule_injective proj.isCompl.inf_eq_bot)
    (Subrepresentation.toSubmodule_injective proj.isCompl.sup_eq_top)⟩
  exact (LinearMap.congr_fun ((commute_norm comm σ).smul_right _).eq v).symm.trans ((congrArg (ρ σ) hv).trans (map_zero _))

theorem sDown : FaltingsTheoremsDescent := by
  intro semi bar K _ _ A ℓ _ n ρ S
  obtain ⟨B, pr, hB, -⟩ := base_change.1 K (AlgebraicClosure K) (algebraMap K _) A.X
  obtain ⟨H, fin, nd, tate⟩ := bar K A ℓ n ρ S B pr hB
  refine ⟨semi _ _ _ ρ H fin nd, fun u hu => ?_⟩
  have : IsCommMonObj B.X := isCommMonObj_of_isProper_of_geometricallyIntegral B.X
  obtain ⟨e, he⟩ : ∃ e : B.Pt ≃* (specOver K (AlgebraicClosure K) ⟶ A.X), ∀ y, (e y).left = y.left ≫ pr :=
    hB.points (specAlong (algebraMap (AlgebraicClosure K) (AlgebraicClosure K))) (VersalFamily.sp (algebraMap K (AlgebraicClosure K))) (by
      change _ = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp]; rfl)
  let Q (a) : B.Pt := e.symm (S.point a)
  have hQ (a) : (Q a).left ≫ pr = (S.point a).left := (he _).symm.trans (congrArg (·.left) (e.apply_symm_apply _))
  have : IsMonHom (1 : A.X ⟶ A.X) := isMonHom_of_mul _ fun _ _ _ => by simp only [MonObj.comp_one, _root_.mul_one]
  have : IsMonHom (1 : B.X ⟶ B.X) := isMonHom_of_mul _ fun _ _ _ => by simp only [MonObj.comp_one, _root_.mul_one]
  have inj {f g : Module.End ℚ_[ℓ] (Fin n → ℚ_[ℓ])} (h : ∀ a, Q (f a) = Q (g a)) : f = g :=
    sub_eq_zero.1 <| (Rosati.TraceForm.existsUnique_induces S 1).unique
      (fun a => (MonObj.comp_one _).trans <| by
        have := S.point_add ((f - g) a) (g a)
        rw [LinearMap.sub_apply, sub_add_cancel, e.symm.injective (h a)] at this
        exact (right_eq_mul.1 this).symm)
      fun a => (MonObj.comp_one _).trans (Rosati.TraceForm.point_zero S).symm
  let D : AddSubmonoid (Module.End ℚ_[ℓ] (Fin n → ℚ_[ℓ])) :=
    { carrier := {f | ∃ φ : B.X ⟶ B.X, IsMonHom φ ∧ ∀ a, Q a ≫ φ = Q (f a)}
      zero_mem' := ⟨1, inferInstance, fun a => (MonObj.comp_one _).trans
        ((congrArg e.symm (Rosati.TraceForm.point_zero S)).trans (map_one _)).symm⟩
      add_mem' := by
        rintro f g ⟨φ, _, hf⟩ ⟨θ, _, hg⟩
        exact ⟨φ * θ, EndomorphismRing.isMonHom_mul _ _, fun a => by
          rw [MonObj.comp_mul, hf, hg, ← map_mul, ← S.point_add]; rfl⟩ }
  obtain ⟨-, c, hc₁, hc₂⟩ := conjugate K (AlgebraicClosure K) A B pr hB
  have hs (σ) := (hc₁ σ (c σ)).1 rfl
  let q (a) : Spec (.of (AlgebraicClosure K)) ⟶ B.X.left := (Q a).left
  have hq (a) : q a ≫ B.X.hom = 𝟙 _ := (Over.w (Q a)).trans (Spec.map_id _)
  have hσ (σ a) : q (ρ σ a) ≫ pr = VersalFamily.sp (σ : AlgebraicClosure K →+* AlgebraicClosure K) ≫ q a ≫ pr :=
    (hQ _).trans ((congrArg (·.left) (S.galois σ a)).trans (congrArg (VersalFamily.sp _ ≫ ·) (hQ a).symm))
  have hqs (σ a) : q (ρ σ a) ≫ c σ = VersalFamily.sp (σ : AlgebraicClosure K →+* AlgebraicClosure K) ≫ q a :=
    hB.isPullback.hom_ext (by rw [Category.assoc, (hs σ).1, hσ, Category.assoc])
      (by rw [Category.assoc, (hs σ).2, ← Category.assoc, hq, Category.assoc, hq, Category.id_comp, Category.comp_id])
  have key (σ) {f : Module.End ℚ_[ℓ] (Fin n → ℚ_[ℓ])} {φ φ' : B.X ⟶ B.X} (hf : ∀ a, Q a ≫ φ = Q (f a))
      (h : φ'.left ≫ pr = c σ ≫ φ.left ≫ pr) (a) : Q (ρ σ a) ≫ φ' = Q (ρ σ (f a)) := by
    have hx : q a ≫ φ.left = q (f a) := congrArg (·.left) (hf a)
    refine hB.hom_ext ?_
    change (q (ρ σ a) ≫ φ'.left) ≫ pr = q (ρ σ (f a)) ≫ pr
    rw [Category.assoc, h, ← Category.assoc, hqs, hσ, ← hx, Category.assoc, Category.assoc]
  have ex (σ) (φ : B.X ⟶ B.X) (hφ : IsMonHom φ) : ∃ φ' : B.X ⟶ B.X, IsMonHom φ' ∧ φ'.left ≫ pr = c σ ≫ φ.left ≫ pr := by
    obtain ⟨φ', a, b⟩ := (hc₂ A B pr hB σ (c σ) (hs σ).1 (hs σ).2 φ hφ).exists
    exact ⟨φ', a, by rw [← Category.assoc, ← b, Category.assoc, (hs σ).1]⟩
  have back (σ a) : ρ σ (ρ σ⁻¹ a) = a := LinearMap.congr_fun (cancel σ) a
  refine Submodule.span_mono ?_ (mem_span D ?_ ?_ (Submodule.span_mono ?_ (tate u fun σ _ => hu σ)) hu)
  · rintro f ⟨⟨φ, hφ, hf⟩, comm⟩
    obtain ⟨ψ, hψ, down⟩ := descend_hom K A A B B pr pr hB hB φ hφ fun σ s a b => by
      obtain rfl := (hc₁ σ s).2 ⟨a, b⟩
      obtain ⟨φ', -, h⟩ := ex σ φ hφ
      rw [← h, torsion_dense _ B ℓ φ' φ Fact.out (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero) fun y ⟨m, hy⟩ => ?_]
      obtain ⟨z, hz⟩ := (S.range (e y)).2 ⟨m, by rw [← map_pow, hy, map_one]⟩
      obtain rfl : y = Q (ρ σ (ρ σ⁻¹ z)) := by rw [back]; exact e.eq_symm_apply.2 hz.symm
      rw [key σ hf h, hf]
      exact congrArg Q (LinearMap.congr_fun (comm σ).eq _)
    refine ⟨ψ, hψ, fun a => Over.OverMorphism.ext ?_⟩
    rw [Over.comp_left, ← hQ, ← hQ, ← hf, Over.comp_left, Category.assoc, Category.assoc, down]
  · rintro σ f ⟨φ, hφ, hf⟩
    obtain ⟨φ', hφ', h⟩ := ex σ φ hφ
    exact ⟨φ', hφ', fun a => by have := key σ hf h (ρ σ⁻¹ a); rwa [back] at this⟩
  · rintro f ⟨φ, hφ, hf⟩
    obtain ⟨N, -, fi, hN⟩ := morphismStabiliserFiniteIndex_holds K A A B B pr pr hB hB φ
    exact ⟨N, fi, fun σ m => inj fun a => (key σ hf (hN σ m _ (hs σ).1 (hs σ).2).symm a).symm.trans (hf _)⟩
  · rintro f ⟨φ, hφ, hf⟩
    exact ⟨φ, hφ, fun a => hB.hom_ext ((hf a _ (hQ a)).trans (hQ _).symm)⟩

end AbelianMotives.ClassicalResults₂.PeriodTheorem
