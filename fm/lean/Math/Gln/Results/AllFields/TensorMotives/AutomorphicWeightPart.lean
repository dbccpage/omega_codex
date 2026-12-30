import Gln.Results.AllFields.TensorMotives.Steps

set_option autoImplicit false

noncomputable section

open Matrix ReciprocityAllWeights.LocalGlobalCompatibility
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.Chow.Tensor.Auto

theorem image_iff {F G V W : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W] {n : ℕ} {j : V →ₗ[F] W} (inj : Function.Injective j)
    {u : V →ₗ[F] V} {p : W →ₗ[F] W} (e : ∀ x, p (j x) = j (u x)) {a : G → V →ₗ[F] V} {b : G → W →ₗ[F] W} {c : G → F} (ne : ∀ g, c g ≠ 0)
    (act : ∀ g x, b g (j x) = c g • j (a g x)) {T R : G → Matrix (Fin n) (Fin n) F} (tw : ∀ g, R g = c g • T g) :
    (∃ ι : (Fin n → F) →ₗ[F] W, Function.Injective ι ∧ ι.range = j.range.map p ∧ ∀ g x, ι (R g *ᵥ x) = b g (ι x)) ↔
      ∃ ι : (Fin n → F) →ₗ[F] V, Function.Injective ι ∧ ι.range = u.range ∧ ∀ g x, ι (T g *ᵥ x) = a g (ι x) := by
  rw [← LinearMap.range_comp, show p ∘ₗ j = j ∘ₗ u from LinearMap.ext e, LinearMap.range_comp]
  have key (ι : (Fin n → F) →ₗ[F] V) : (Function.Injective (j ∘ₗ ι) ∧ (j ∘ₗ ι).range = u.range.map j ∧ ∀ g x, (j ∘ₗ ι) (R g *ᵥ x) = b g ((j ∘ₗ ι) x)) ↔
      Function.Injective ι ∧ ι.range = u.range ∧ ∀ g x, ι (T g *ᵥ x) = a g (ι x) := by
    rw [LinearMap.range_comp, (Submodule.map_injective_of_injective inj).eq_iff]
    refine and_congr (inj.of_comp_iff ι) (and_congr_right' (forall₂_congr fun g x => ?_))
    rw [tw, smul_mulVec, map_smul, LinearMap.comp_apply, LinearMap.comp_apply, act, (smul_right_injective W (ne g)).eq_iff, inj.eq_iff]
  refine ⟨fun ⟨ι, h⟩ => ?_, fun ⟨ι, h⟩ => ⟨_, (key ι).2 h⟩⟩
  obtain ⟨q, hq⟩ := j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 inj)
  have eq : j ∘ₗ q ∘ₗ ι = ι := LinearMap.ext fun x => by
    obtain ⟨y, -, hy⟩ := h.2.1.le (LinearMap.mem_range_self ι x)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← hy, ← LinearMap.comp_apply q, hq, LinearMap.id_apply]
  exact ⟨q ∘ₗ ι, (key _).1 (eq.symm ▸ h)⟩

attribute [local instance] Place.prime

attribute [local irreducible] EtaleCohomologyTheory.W pullTotal totalPushPull kappa

variable {k : CharactersWithLocalConditions.Fld} {E : Type} [Field E] {M : Motive k E} {v : Place E} {n i : ℕ} {w : ℤ} {R : Gal(Qb/k) →* GL (Fin n) (PadicAlgCl v.ℓ)}

theorem gal_incl (X : Variety k) (g x) : gal X v g (incl X v i x) = incl X v i ((Projector.galois X.f v.ℓ i g).baseChange (PadicAlgCl v.ℓ) x) :=
  Category.base_comm (LinearMap.ext (Category.pullTotal_lof (X := X.bar) (Z := X.bar) _ i)) x

theorem incl_injective (X : Variety k) : Function.Injective (incl X v i) := Category.incl_injective v i

theorem automorphy [NumberField k] [NumberField E] (M : Motive k E) (i : ℕ) :
    ∃ u : ∀ (ℓ : ℕ) [Fact ℓ.Prime], (E →+* PadicAlgCl ℓ) → Projector.Operator M.X.f ℓ i, (∀ (ℓ : ℕ) [Fact ℓ.Prime] (j), IsIdempotentElem (u ℓ j)) ∧
      (∀ (v : Place E) x, M.π v (incl M.X v i x) = incl M.X v i (u v.ℓ v.j x)) ∧ ∃ n P, Projector.IsAutomorphicMotive @u M.m n P :=
  motiveResult.2.2.2.2.2 k E M i

attribute [local irreducible] Variety.Coh Variety.degree Motive.π Motive.ρ Alg gal incl Projector.galois

theorem part_iff (K : TensorMotiveProperties k E) {u : Projector.Operator M.X.f v.ℓ i} (idem : IsIdempotentElem u) (e : ∀ x, M.π v (incl M.X v i x) = incl M.X v i (u x)) :
    M.IsPart v (i + 2 * M.m) R ↔ Projector.IsRealisation u M.m R := by
  have key {T} (tw : IsTwist M.m T R) : M.IsPart v (i + 2 * M.m) R ↔ Projector.IsImage u T := by
    rw [Motive.IsPart, add_sub_cancel_right, K.ring.degree_nat]
    exact image_iff (incl_injective _) e (fun g => zpow_ne_zero M.m ((K.basic.χ v).2 g g).1) (fun g x => by rw [K.basic.ρ, LinearMap.smul_apply, gal_incl]) tw
  obtain ⟨T, t⟩ := PureGeometricRepresentations.exists_isTwist R (-M.m)
  have tw : IsTwist M.m T R := fun g => by rw [t, smul_smul, ← zpow_add₀ (inv_ne_zero (kappa_ne_zero _)), add_neg_cancel, zpow_zero, one_smul]
  exact ⟨fun h => ⟨idem, T, (key tw).1 h, tw⟩, fun ⟨_, _, h, tw⟩ => (key tw).2 h⟩

theorem part_zero (h : (M.X.degree v (w - 2 * M.m)).map (M.π v) = ⊥) : M.IsPart v w R ↔ Subsingleton (Fin n → PadicAlgCl v.ℓ) := by
  rw [Motive.IsPart, h]
  refine ⟨fun ⟨ι, inj, range, _⟩ => ⟨fun x y => inj ?_⟩, fun _ => ⟨0, Function.injective_of_subsingleton _, LinearMap.range_zero, fun _ _ => (map_zero _).symm⟩⟩
  rw [LinearMap.range_eq_bot.1 range, LinearMap.zero_apply, LinearMap.zero_apply]

variable [NumberField k] (τ : E →+* ℂ) (M w)

def Serves (A : AutomorphicTensorProduct.Isob k) : Prop := ∃ n U D t, Projector.IsLFunction (n := n) τ w A U D t ∧ ∀ v : Place E, (∃ R, M.IsPart v w (n := n) R) ∧
  ∀ c (σ : PadicAlgCl v.ℓ ≃+* ℂ) R, (∀ a, σ (v.j a) = τ a) → M.IsPart v w R → Projector.IsGaloisSide w A U D t c σ R

variable [NumberField E] (K : TensorMotiveProperties k E)
include K

theorem serves_nat (i : ℕ) : ∃ A, Serves M (i + 2 * M.m) τ A := by
  obtain ⟨u, idem, e, n, P, h⟩ := automorphy M i
  obtain ⟨A, U, D, t, l, side⟩ := h.lFunction τ
  exact ⟨A, n, U, D, t, l, fun v => ⟨(h.realisation v.ℓ v.j (idem _ _)).imp fun _ => (part_iff K (idem _ _) (e v)).2,
    fun c σ R s p => side v.ℓ v.j c σ R s ((part_iff K (idem _ _) (e v)).1 p)⟩⟩

theorem serves : ∃ A, Serves M w τ A := by
  rcases lt_or_ge (w - 2 * M.m) 0 with c | c
  · obtain ⟨i, m, rfl⟩ : ∃ (i : ℕ) (m : ℤ), w = i + 2 * m := ⟨(w % 2).toNat, w / 2, by omega⟩
    let N := mk M.X (fun _ => 0) m (K.ring.zero _ _ 0) fun _ => LinearMap.zero_comp _
    have iff (v : Place E) (n) (R : Gal(Qb/k) →* GL (Fin n) (PadicAlgCl v.ℓ)) : M.IsPart v (i + 2 * m) R ↔ N.IsPart v (i + 2 * m) R :=
      (part_zero (by rw [K.ring.degree_bot _ v _ (.inl c), Submodule.map_bot])).trans (part_zero (by rw [K.basic.mk_π, Submodule.map_zero])).symm
    obtain ⟨A, n, U, D, t, l, h⟩ := serves_nat N τ K i
    exact ⟨A, n, U, D, t, l, fun v => ⟨(h v).1.imp fun _ => (iff ..).2, fun c σ R s p => (h v).2 c σ R s ((iff ..).1 p)⟩⟩
  · obtain ⟨i, e⟩ := Int.eq_ofNat_of_zero_le c
    exact eq_add_of_sub_eq e ▸ serves_nat M τ K i

theorem choices : ∃ (v : Place E) (σ : PadicAlgCl v.ℓ ≃+* ℂ), (∀ a, σ (v.j a) = τ a) ∧ Nonempty (Qb ≃ₐ[k] AlgebraicClosure k) := by
  obtain ⟨X, -⟩ := K.examples.point
  obtain ⟨_, -, -, _, _, h⟩ := automorphy (X.motive E) 0
  obtain ⟨⟨j⟩, s⟩ := h.choices.2.2 2
  obtain ⟨y⟩ := (motiveResult.2.2.1 2).2.1
  exact ⟨⟨2, j, y⟩, (s j τ).imp fun _ e => ⟨e, h.choices.1⟩⟩

end MainClauses.ArithmeticGeometry.Chow.Tensor.Auto
