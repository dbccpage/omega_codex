import Gln.Results.AllFields.SatoTate.Reduction
import Gln.Results.AllFields.SatoTate.ComponentFieldUnique

set_option autoImplicit false

noncomputable section

open NumberField Filter
open FontaineMazurTheory.SatoTate (IsMaximalCompact algebraicGroup cyclotomic Represents)

namespace SectionsAndComplements.Close.Gb
open LocalLanglandsTheory MainClauses.ArithmeticGeometry Fields
open CharactersWithLocalConditions (Fld)
open AutomorphicRepresentationsGL (plE)
open Lift (U)
open Transfer (Grp)
open Joint (image toImage)
open Name (IsComponents Carries Aligned)
open MainClauses.ArithmeticGeometry.Field.Galois (Along mem_plE absNorm_plE)

section
variable {Δ Δ' : Type} [Group Δ] [Group Δ'] (τ : Δ ≃* Δ')

theorem components_iff {H : Type} [Group H] [TopologicalSpace H] {p : H →* Δ} {p' : H →* Δ'} (e : ∀ x, p' x = τ (p x)) : IsComponents p' ↔ IsComponents p :=
  and_congr (by rw [show ⇑p' = τ ∘ p from funext e]; exact Function.Surjective.of_comp_iff' τ.bijective p) (forall_congr' fun x => by rw [e, τ.map_eq_one_iff])

variable {n : ℕ} {K : Subgroup (GL (Fin n) ℂ)} {Γ : Subgroup (U n)} {p : K →* Δ} {q : Γ →* Δ} {q' : Γ →* Δ'} {e : ConjClasses K ≃ ConjClasses Γ} (hq : ∀ y, q' y = τ (q y))
include hq

theorem carries_move {b} {C : Subgroup Δ} {C' : Subgroup Δ'} (m : ∀ s, τ s ∈ C' ↔ s ∈ C) (h : Carries p q e b C) : Carries (τ.toMonoidHom.comp p) q' e b C' :=
  ⟨fun x a => (h.1 x ((m _).1 a)).imp fun y w => ⟨w.1, (hq y).trans (congrArg τ w.2.1), w.2.2⟩, fun y a => (h.2 y ((m _).1 (hq y ▸ a))).imp fun _ w => ⟨(m _).2 w.1, w.2⟩⟩

theorem aligned_move : Aligned p q e → Aligned (τ.toMonoidHom.comp p) q' e := fun ⟨b₀, h, h'⟩ =>
  ⟨b₀, carries_move τ hq (C := ⊥) (fun _ => τ.map_eq_one_iff) h, τ.surjective.forall.2 fun s => (h' s).imp fun _ w =>
    ⟨carries_move τ hq (C := .zpowers s) (fun t => exists_congr fun i : ℤ => show τ s ^ i = τ t ↔ s ^ i = t by rw [← map_zpow, τ.apply_eq_iff_eq]) w.1, fun x a => w.2 x (τ.map_eq_one_iff.1 a)⟩⟩
end

variable {D : Datum} {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] {σ : k ≃+* F} {n ℓ : ℕ} [Fact ℓ.Prime] {ρ : Param.Rep D k n} {ι : PadicAlgCl ℓ ≃+* ℂ}

open Name in
theorem over_model (h : D.IsLanglands) {L q R A B K} (c) (f : Name.IsField ρ L q) (g : IsGeometric R) (m : MainClauses.ArithmeticGeometry.Matches ι R A) (u : Joint.IsUnitaryPart (AutomorphicTensorProduct.satI A) B) (p : Param.IsParameter B ρ)
    (M : IsMaximalCompact (algebraicGroup ι.toRingHom R) K) : ∃ (p : K →* Gal(L/k)) (e : _), Name.Agree ι R q c p e ∧ Aligned p q e :=
  (s_gal D k c).elim fun γ e => agree s_generic s_dense s_near big s_artin (s_step s_generic s_near) (s_fibre s_generic) (s_sum s_generic) satoTateEquidistribution_holds level s_limit s_over s_classes (s_align s_tw)
    GeneralLinearForms.Unique.t_same (heads h k) f e g ((s_exists k n ℓ ι R D (heads h k) g).2 A B ρ c γ m u p e) M

variable {R : Gal(AlgebraicClosure F/F) →* GL (Fin n) (PadicAlgCl ℓ)}

section
variable {θ : Gal(AlgebraicClosure k/k) ≃* Gal(AlgebraicClosure F/F)} (t : Along σ θ)
include t

omit [NumberField k]

theorem cyclotomic_eq (g) : cyclotomic ℓ (θ g) = cyclotomic ℓ g := congrArg (fun u : ℤ_[ℓ]ˣ => algebraMap ℤ_[ℓ] (PadicAlgCl ℓ) u) (t.cyclotomic g)

theorem group_eq : algebraicGroup ι.toRingHom R = algebraicGroup ι.toRingHom (R.comp θ.toMonoidHom) :=
  Set.ext fun _ => forall_congr' fun _ => imp_congr (θ.surjective.forall.trans (forall_congr' fun s => by rw [cyclotomic_eq t]; rfl)) Iff.rfl

theorem liesOver_iff {S S'} (m : ∀ g, θ g ∈ S' ↔ g ∈ S) (x) : LiesOver ι R S' x ↔ Name.LiesOver ι (R.comp θ.toMonoidHom) S x :=
  forall_congr' fun _ => imp_congr (θ.surjective.forall.trans (forall_congr' fun s => imp_congr (m s) (by rw [cyclotomic_eq t]; rfl))) Iff.rfl
end

variable {θ : Gal(Qb/k) ≃* Gal(AlgebraicClosure F/F)} {J : Qb ≃+* AlgebraicClosure F} (hJ : ∀ g z, θ g (J z) = J (g z))

section
variable {L : IntermediateField k Qb} {L' : IntermediateField F (AlgebraicClosure F)} {j : L ≃+* L'} {τ : Gal(L/k) ≃* Gal(L'/F)} (P : Pair J j τ) {q : image ρ →* Gal(L/k)}
include hJ P

omit [NumberField k] [NumberField F] in
theorem field_iff {q' : image ρ →* Gal(L'/F)} (hq : ∀ y, q' y = τ (q y)) : IsField ρ θ L' q' ↔ Name.IsField ρ L q :=
  have g (z : Grp D k) := P.restricts (hJ (k.fixingSubgroupEquiv ⟨D.gal z, z.2⟩)) (q (toImage ρ z))
  have o (y) : q' y = 1 ↔ q y = 1 := by rw [hq, τ.map_eq_one_iff]
  ⟨fun h => ⟨P.finite.1 h.finite, P.galois.1 h.galois, (components_iff τ hq).1 h.components, fun z a => ((g z).1 (fun a => by rw [← hq, h.gal]) a).symm, fun y => (o y).symm.trans (h.generated y)⟩,
    fun h => ⟨P.finite.2 h.finite, P.galois.2 h.galois, (components_iff τ hq).2 h.components, fun z a => by rw [hq]; exact ((g z).2 (fun a => (h.gal z a).symm) a).symm,
      fun y => (o y).trans (h.generated y)⟩⟩

theorem agree_move {rec} (B : Base rec σ) {c : Qb ≃ₐ[k] AlgebraicClosure k} (t : Along σ (c.autCongr.symm.trans θ)) {K : Subgroup (GL (Fin n) ℂ)} {p : K →* Gal(L/k)} {e : ConjClasses K ≃ ConjClasses (image ρ)}
    (h : Name.Agree ι (R.comp (c.autCongr.symm.trans θ).toMonoidHom) q c p e) : Agree σ ι R (τ.toMonoidHom.comp p) e := by
  refine ⟨(components_iff τ fun _ => rfl).2 h.components, fun x => τ.surjective.forall.2 fun s => τ.apply_eq_iff_eq.trans ((h.gal x s).trans ?_), h.laws,
    ((plE σ).injective.tendsto_cofinite.eventually h.frobenius).mono fun v a φ x z ⟨𝔓, m, o, f⟩ r w => ?_⟩
  · refine (liesOver_iff (ι := ι) (R := R) (S := {g | ∀ a : L, g (c a) = c (s a)}) (S' := {g | ∀ a : L', g a = τ s a}) t (fun g => ?_) x).symm
    exact (P.restricts (hJ (c.autCongr.symm g)) s).trans (forall_congr' fun a => c.symm_apply_eq)
  · obtain ⟨φ, rfl⟩ := (c.autCongr.symm.trans θ).surjective φ
    obtain ⟨𝔔, m', o', i⟩ := t.prime (mem_plE σ v) m o
    refine a φ x z ⟨𝔔, m', o', by rw [absNorm_plE]; exact (i _ _).1 (by rwa [map_inv])⟩ ?_ ((B.frobenius D v z).1 w)
    rw [Represents, group_eq t] at r
    exact r
end

theorem s_components : St_components := fun b p x ε rec l F _ _ k _ σ D h => by
  have B := b x ε rec l F k σ
  have W := Name.whole.2 D h k
  have V := Name.result.2 D h k
  refine ⟨fun θ n ρ ⟨J, i, e⟩ => ?_, fun k' _ σ' _ _ _ _ _ _ _ _ _ _ c c' u u' f f' => (field_le (p x ε rec l F k σ D h) c c' u u' f f').antisymm (field_le (p x ε rec l F k' σ' D h) c' c u' u f' f),
    fun θ n ρ L' q' ℓ _ ι R K ch f u M => ?_, fun n ψ ρ ⟨A, a, u⟩ c => W.1 n A ρ u (c.imp (fun c y hy => ?_) (Or.imp_left (And.imp_left fun c => ?_)))⟩
  · obtain ⟨L, q, f, -⟩ := (V.2.2.2 n).2 ρ
    obtain ⟨L', j, τ, P⟩ := Extends.forth i L
    exact ⟨L', τ.toMonoidHom.comp q, (field_iff e P fun _ => rfl).2 f⟩
  · obtain ⟨c⟩ := V.1
    have t := ((Field.st_galois F k σ).2.2.2.2 θ ch).1 c
    obtain ⟨J, i, e⟩ := ch
    obtain ⟨L, j, τ, P⟩ := Extends.back i L'
    have hq (y) : q' y = τ (τ.symm.toMonoidHom.comp q' y) := (τ.apply_symm_apply _).symm
    obtain ⟨g, A, A', m, v, w⟩ := (B.partOf D n ℓ ρ ι R _ h t).1 u
    rw [field_iff e P hq] at f
    rw [group_eq t] at M
    refine ⟨?_, fun r => ?_⟩
    · obtain ⟨p, d, y, z⟩ := over_model h c f g m v w M
      exact ⟨_, d, agree_move e P B t y, aligned_move τ hq z⟩
    · obtain ⟨p, d, a, y, z⟩ := W.2 n ρ L _ f r ℓ ι _ A A' c K g m v w M
      exact ⟨_, d, a, agree_move e P B t y, carries_move τ hq (fun _ => Iff.rfl) z⟩
  · obtain ⟨r, m, π, s, f⟩ := c
    obtain ⟨o, π', -, rfl⟩ := (B.sum n ψ A a).2 r m π s
    obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hy
    rw [Multiset.mem_singleton.1 hi]
    exact f i
  · obtain ⟨π, rfl, -⟩ := (B.cuspidal n ψ A a).1 c
    rfl

end SectionsAndComplements.Close.Gb
