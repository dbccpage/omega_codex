import Gln.Results.AllFields.TensorMotives.Symmetry

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits MonoidalCategory TensorProduct

namespace MainClauses.ArithmeticGeometry.Chow.Tensor

attribute [local instance] Place.prime

attribute [local irreducible] Variety.Coh Variety.pull Variety.mul Variety.one Variety.integral Variety.degree Motive.π Motive.ρ Motive.Hom.app Alg gal hom Variety.Product.cross
  ProperChow.Variety.Coh ProperChow.Variety.pull ProperChow.Variety.mul ProperChow.Variety.ρ ProperChow.Roof.app ProperChow.Chart.pull ProperChow.Chart.push

variable {k : CharactersWithLocalConditions.Fld} {E : Type} [Field E] [Category.{0} (Motive k E)] [Preadditive (Motive k E)] [Linear E (Motive k E)] [MonoidalCategory (Motive k E)]
  {φ : ∀ M N : Motive k E, (M ⟶ N) ≃ M.Hom N} {Q : ∀ M N : Motive k E, (M ⊗ N).X.Product M.X N.X} (K : TensorMotiveProperties k E) (P : Pinned φ Q)
  (S : Charts k E)

open ProperChow (Chart)

namespace Modify

section linear

variable {F A A' B B' : Type} [Field F] [AddCommGroup A] [Module F A] [AddCommGroup A'] [Module F A'] [AddCommGroup B] [Module F B] [AddCommGroup B'] [Module F B']
  {c : A →ₗ[F] B} {d : B →ₗ[F] A} {p : B →ₗ[F] B} (dc : d ∘ₗ c = .id) (hp : p = c ∘ₗ d) {q : B' →ₗ[F] B'}

include dc hp

theorem change {c' : A →ₗ[F] B'} {d' : B' →ₗ[F] A} (dc' : d' ∘ₗ c' = .id) (hq : q = .id) {u : B →ₗ[F] B'} {w : B' →ₗ[F] B} (hu : u = q ∘ₗ (c' ∘ₗ d) ∘ₗ p)
    (hw : w = p ∘ₗ (c ∘ₗ d') ∘ₗ q) : w ∘ₗ u = p ∧ u ∘ₗ c = c' ∧ w = c ∘ₗ d' := by
  have e (x) : d (c x) = x := LinearMap.congr_fun dc x
  have e' (x) : d' (c' x) = x := LinearMap.congr_fun dc' x
  subst hu hw hp hq
  refine ⟨?_, ?_, ?_⟩ <;> ext <;> simp [e, e']

theorem carry {c' : A' →ₗ[F] B'} {d' : B' →ₗ[F] A'} (dc' : d' ∘ₗ c' = .id) (hq : q = c' ∘ₗ d') {t : A →ₗ[F] A'} {u : B →ₗ[F] B'} (hu : u = q ∘ₗ (c' ∘ₗ t ∘ₗ d) ∘ₗ p) :
    u ∘ₗ c = c' ∘ₗ t := by
  have e (x) : d (c x) = x := LinearMap.congr_fun dc x
  have e' (x) : d' (c' x) = x := LinearMap.congr_fun dc' x
  subst hu hp hq
  ext
  simp [e, e']

omit hp in
theorem back {t : A' →ₗ[F] A} {s : A' →ₗ[F] B} (h : s = c ∘ₗ t) : t = d ∘ₗ s := by
  rw [h, ← LinearMap.comp_assoc, dc, LinearMap.id_comp]

omit dc hp in
theorem cube (pp : p ∘ₗ p = p) {a b f g : B →ₗ[F] B} (ha : a = p) (hb : b = p) (hf : f = a ∘ₗ p ∘ₗ b) (hg : g = b ∘ₗ p ∘ₗ a) : g ∘ₗ f = b ∧ f ∘ₗ g = a := by
  simp only [hf, hg, ha, hb, pp, and_self]

end linear

def IsAdjoint (Y : Variety k) (v : Place E) (e e' : Y.Coh v →ₗ[PadicAlgCl v.ℓ] Y.Coh v) : Prop := ∀ x y, Y.integral v (Y.mul v (e x) y) = Y.integral v (Y.mul v x (e' y))

variable (E) in
abbrev Up (X : ProperChow.Variety k) (Y : Variety k) : Type := ∀ v : Place E, X.Coh v →ₗ[PadicAlgCl v.ℓ] Y.Coh v

variable (E) in
abbrev Down (X : ProperChow.Variety k) (Y : Variety k) : Type := ∀ v : Place E, Y.Coh v →ₗ[PadicAlgCl v.ℓ] X.Coh v

inductive IsChart {X : ProperChow.Variety k} : ∀ Y : Variety k, Up E X Y → Down E X Y → Prop
  | intro (C : Chart X) : IsChart C.Y C.pull C.push

section

omit [Category.{0} (Motive k E)] [Preadditive (Motive k E)] [Linear E (Motive k E)] [MonoidalCategory (Motive k E)]

variable {W X X' : ProperChow.Variety k} {Y Y' : Variety k} {c : Up E X Y} {d : Down E X Y} (h : IsChart Y c d)

include K in
theorem IsAdjoint.unique {v : Place E} {e₁ e₂ e' : Y.Coh v →ₗ[PadicAlgCl v.ℓ] Y.Coh v} (h₁ : IsAdjoint Y v e₁ e') (h₂ : IsAdjoint Y v e₂ e') : e₁ = e₂ :=
  LinearMap.ext fun x => sub_eq_zero.1 ((K.ring.perfect Y v _).1 fun y => by rw [map_sub, LinearMap.sub_apply, map_sub, h₁, h₂, sub_self])

include S h

theorem IsChart.laws : Y.d = X.d ∧ ∀ v, d v ∘ₗ c v = .id ∧ IsAdjoint Y v (c v ∘ₗ d v) (c v ∘ₗ d v) ∧ ∀ g x, c v (X.ρ v g x) = gal Y v g (c v x) := by
  cases h with | intro C => exact ⟨C.dim, fun v => ⟨S.push_pull C v, S.adjoint C v, S.galois C v⟩⟩

theorem IsChart.up {c' : Up E X' Y'} {d' : Down E X' Y'} (h' : IsChart Y' c' d') {r} (z : ProperChow.Roof X X' r) : Alg (X := Y) (Y := Y') r fun v => c' v ∘ₗ z.app v ∘ₗ d v := by
  cases h with | intro C => cases h' with | intro C' => exact S.up C C' z

theorem IsChart.down {c' : Up E X' Y'} {d' : Down E X' Y'} (h' : IsChart Y' c' d') {r} {u : Fam E Y Y'} (a : Alg r u) :
    ∃ p : ProperChow.Roof X X' r →₀ E, ∀ v, d' v ∘ₗ u v ∘ₗ c v = p.sum fun z a => v.j a • z.app v := by
  cases h with | intro C => cases h' with | intro C' => exact S.down C C' a

theorem IsChart.alg {c' : Up E X Y'} {d' : Down E X Y'} (h' : IsChart Y' c' d') : Alg (X := Y) (Y := Y') 0 fun v => c' v ∘ₗ d v := by
  obtain ⟨z, e⟩ := S.graph (X := X) (Y := X) (Category.id_comp X.f)
  simpa only [e, S.pull_id, LinearMap.id_comp] using h.up S h' z

theorem IsChart.product {c' : Up E X' Y'} {d' : Down E X' Y'} (h' : IsChart Y' c' d') {a b} (wa : a ≫ X.f = W.f) (wb : b ≫ X'.f = W.f) (sq : IsPullback a b X.f X'.f)
    (dim : W.d = X.d + X'.d) {T : Variety k} (R : T.Product Y Y') : ∃ (U : Up E W T) (D : Down E W T), IsChart T U D ∧
      ∀ v, ((W.mul v).compl₁₂ (ProperChow.Variety.pull v wa) (ProperChow.Variety.pull v wb)).compr₂ (U v) = (R.cross v).compl₁₂ (c v) (c' v) := by
  cases h with | intro C => cases h' with | intro C' =>
  obtain ⟨ϖ, w, e, m, h⟩ := (S.product wa wb sq dim).2 C C' T R
  have key {V : Variety k} (U : Up E W V) (f : ∀ v : Place E, X.Coh v →ₗ[PadicAlgCl v.ℓ] X'.Coh v →ₗ[PadicAlgCl v.ℓ] V.Coh v) (g : ∀ v, X.Coh v → X'.Coh v → V.Coh v)
      (h : ∀ v x y, U v (W.mul v (ProperChow.Variety.pull v wa x) (ProperChow.Variety.pull v wb y)) = g v x y) (h' : ∀ v, (fun x => ⇑(f v x)) = g v) (v) :
      ((W.mul v).compl₁₂ (ProperChow.Variety.pull v wa) (ProperChow.Variety.pull v wb)).compr₂ (U v) = f v :=
    LinearMap.ext₂ fun x y => (h v x y).trans (congrFun₂ (h' v) x y).symm
  exact ⟨_, _, .intro ⟨T, ϖ, w, e, m⟩, key (V := Chart.Y ⟨T, ϖ, w, e, m⟩) _ _ (fun v x y => R.cross v (C.pull v x) (C'.pull v y)) h fun _ => rfl⟩

include K

theorem IsChart.sum {c' : Up E X' Y'} {d' : Down E X' Y'} (h' : IsChart Y' c' d') {r} (p : ProperChow.Roof X X' r →₀ E) :
    Alg (X := Y) (Y := Y') r fun v : Place E => c' v ∘ₗ (p.sum fun z a => v.j a • z.app v) ∘ₗ d v := by
  induction p using Finsupp.induction with
  | zero => simpa using K.ring.zero Y Y' r
  | single_add z a p _ _ ih =>
    simpa [Finsupp.sum_add_index', add_smul, LinearMap.add_comp, LinearMap.comp_add, LinearMap.smul_comp, LinearMap.comp_smul] using K.ring.add a (h.up S h' z) ih

omit h in
theorem exists_motive (X : ProperChow.Variety k) : ∃ (M : Motive k E) (c : Up E X M.X) (d : Down E X M.X), IsChart M.X c d ∧ M.m = 0 ∧ ∀ v, M.π v = c v ∘ₗ d v := by
  obtain ⟨C⟩ := S.exist X
  exact ⟨mk C.Y (fun v => C.pull v ∘ₗ C.push v) 0 ((IsChart.intro C).alg S (.intro C)) fun v => by
    rw [LinearMap.comp_assoc, ← LinearMap.comp_assoc _ _ (C.push v), S.push_pull, LinearMap.id_comp], C.pull, C.push, .intro C, rfl, K.basic.mk_π _ _ _ _ _⟩

end

include K

omit [Preadditive (Motive k E)] [Linear E (Motive k E)] [MonoidalCategory (Motive k E)] in
theorem exists_hom (M N : Motive k E) {u : Fam E M.X N.X} {r : ℤ} (a : Alg r u) (e : M.m - N.m = r) : ∃ w : M ⟶ N, ∀ v, (φ _ _ w).app v = N.π v ∘ₗ u v ∘ₗ M.π v :=
  (Pinned.exists_hom K φ a e).imp fun _ h v => LinearMap.ext (h v)

include P

theorem adjoint {M N : Motive k E} {v : Place E} (hM : IsAdjoint M.X v (M.π v) (M.π v)) (hN : IsAdjoint N.X v (N.π v) (N.π v)) :
    IsAdjoint (M ⊗ N).X v ((M ⊗ N).π v) ((M ⊗ N).π v) := by
  let B := ((M ⊗ N).X.mul v).compr₂ ((M ⊗ N).X.integral v)
  refine LinearMap.congr_fun₂ (Braid.ext₂ K (Q M N) (f := B ∘ₗ (M ⊗ N).π v) (g := B.compl₂ ((M ⊗ N).π v)) fun _ i a _ b hb =>
    Braid.ext₂ K (Q M N) fun j _ a' ha b' _ => ?_)
  simp only [B, LinearMap.comp_apply, LinearMap.compr₂_apply, LinearMap.compl₂_apply, P.tensor_π, K.cross_mul _ _ _ (K.π_mem N hb) ha,
    K.cross_mul _ _ _ hb (K.π_mem M ha), map_zsmul, K.products.fubini, hM _ _, hN _ _]

theorem dual (D : Duals φ Q) (M : Motive k E) (m : M.m = 0) (self : ∀ v, IsAdjoint M.X v (M.π v) (M.π v)) : Nonempty (ExactPairing M (M.twist (-M.X.d))) := by
  obtain ⟨q, a, b, adj, e, -⟩ := D M
  have same (v) : Motive.π ⟨M.X, q, -M.m - M.X.d, a, b⟩ v = M.π v := LinearMap.ext fun x => (K.ring.perfect M.X v _).1 (fun y => by
    rw [map_sub, LinearMap.sub_apply, map_sub, adj, self, sub_self]) |> sub_eq_zero.1
  obtain ⟨f, hf⟩ := exists_hom (φ := φ) K (M.twist (-M.X.d)) ⟨M.X, q, -M.m - M.X.d, a, b⟩ (K.basic.alg M) (by show (_ + _) - (_ - _) = _; omega)
  obtain ⟨g, hg⟩ := exists_hom (φ := φ) K ⟨M.X, q, -M.m - M.X.d, a, b⟩ (M.twist (-M.X.d)) (K.basic.alg M) (by show (_ - _) - (_ + _) = _; omega)
  have key (v) := cube (K.basic.idem M v) (same v) (K.basic.twist_π M _ v) (hf v) (hg v)
  exact ⟨exactPairingCongrRight ⟨f, g, Pinned.ext K φ fun v => (P.comp _ _ v).trans ((key v).1.trans (P.id _ v).symm),
    Pinned.ext K φ fun v => (P.comp _ _ v).trans ((key v).2.trans (P.id _ v).symm)⟩⟩

end Modify

include K P S in
open Modify in
theorem proper (D : Duals φ Q) : ∃ h c, IsMotiveOf φ Q h c := by
  choose h c d chart m π using exists_motive K S
  have dc (X v) := (((chart X).laws S).2 v).1
  have dc' (X v x) : d X v (c X v x) = x := LinearMap.congr_fun (dc X v) x
  have self (X v) : IsAdjoint (h X).X v ((h X).π v) ((h X).π v) := π X v ▸ (((chart X).laws S).2 v).2.1
  refine ⟨h, c, fun X v => ⟨Function.LeftInverse.injective (dc' X v), ?_, fun g x => ?_⟩, fun X C => ?_, fun X Y r t => ⟨fun ⟨u, hu⟩ => ?_, fun ⟨p, hp⟩ => ?_⟩,
    fun X Y a w => ?_, fun X Y => ⟨S.smooth X Y, fun W a b wa wb sq dim => ?_⟩, fun X => ((chart X).laws S).1 ▸ Modify.dual K P D (h X) (m X) (self X)⟩
  · rw [π, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (Function.LeftInverse.surjective (dc' X v)))]
  · rw [K.basic.ρ, m, zpow_zero, one_smul, (((chart X).laws S).2 v).2.2]
  · obtain ⟨u, hu⟩ := exists_hom (φ := φ) K (h X) (C.Y.motive E) ((chart X).alg S (.intro C)) (sub_eq_zero.2 (m X))
    obtain ⟨w, hw⟩ := exists_hom (φ := φ) K (C.Y.motive E) (h X) ((IsChart.intro C).alg S (chart X)) (sub_eq_zero.2 (m X).symm)
    have key (v) := change (dc X v) (π X v) (S.push_pull C v) (K.basic.motive_π C.Y v) (hu v) (hw v)
    exact ⟨u, w, Pinned.ext K φ fun v => (P.comp _ _ v).trans ((key v).1.trans (P.id _ v).symm), fun v => (key v).2⟩
  · have a := K.basic.alg_app (φ _ _ u)
    rw [show (h X).m - ((h Y).twist (-r)).m = r by have := m X; have := m Y; show _ - (_ + _) = _; omega] at a
    obtain ⟨p, hp⟩ := (chart X).down S (chart Y) a
    exact ⟨p, fun v => (back (dc Y v) (hu v)).trans (hp v)⟩
  · obtain ⟨u, hu⟩ := exists_hom (φ := φ) K (h X) ((h Y).twist (-r)) ((chart X).sum K S (chart Y) p) (by have := m X; have := m Y; show _ - (_ + _) = _; omega)
    exact ⟨u, fun v => (carry (dc X v) (π X v) (dc Y v) ((K.basic.twist_π _ _ v).trans (π Y v)) (hu v)).trans (congrArg _ (hp v).symm)⟩
  · obtain ⟨z, hz⟩ := S.graph w
    obtain ⟨u, hu⟩ := exists_hom (φ := φ) K (h X) (h Y) ((chart X).up S (chart Y) z) (by rw [m, m, sub_self])
    exact ⟨u, fun v => hz v ▸ carry (dc X v) (π X v) (dc Y v) (π Y v) (hu v)⟩
  · obtain ⟨U, V, T, e⟩ := (chart X).product S (chart Y) wa wb sq dim (Q (h X) (h Y))
    replace e (v x y) : U v (W.mul v (ProperChow.Variety.pull v wa x) (ProperChow.Variety.pull v wb y)) = (Q _ _).cross v (c X v x) (c Y v y) := LinearMap.congr_fun₂ (e v) x y
    have du (v x) : V v (U v x) = x := LinearMap.congr_fun ((T.laws S).2 v).1 x
    have one (v) : (h X ⊗ h Y).π v ∘ₗ U v = U v := (LinearMap.cancel_right ((S.product wa wb sq dim).1 v)).1 (TensorProduct.ext' fun x y => by
      simp only [LinearMap.comp_apply, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, e, P.tensor_π, π, dc'])
    have two (v) : (U v ∘ₗ V v) ∘ₗ (h X ⊗ h Y).π v = (h X ⊗ h Y).π v := K.cross_ext (Q _ _) fun x y => by
      simp only [LinearMap.comp_apply, P.tensor_π, π, ← e, du]
    have same (v) : (h X ⊗ h Y).π v = U v ∘ₗ V v := IsAdjoint.unique K (fun x y => by
      rw [← two, LinearMap.comp_apply, ((T.laws S).2 v).2.1, adjoint K P (self X v) (self Y v), ← LinearMap.comp_apply ((h X ⊗ h Y).π v), ← LinearMap.comp_assoc, one])
      ((T.laws S).2 v).2.1
    obtain ⟨f, hf⟩ := exists_hom (φ := φ) K (h X ⊗ h Y) (h W) (T.alg S (chart W)) (by rw [P.tensor_m, m, m, m]; rfl)
    obtain ⟨g, hg⟩ := exists_hom (φ := φ) K (h W) (h X ⊗ h Y) ((chart W).alg S T) (by rw [P.tensor_m, m, m, m]; rfl)
    refine ⟨⟨f, g, Pinned.ext K φ fun v => LinearMap.ext fun x => ?_, Pinned.ext K φ fun v => LinearMap.ext fun x => ?_⟩, fun v x y => ?_⟩ <;>
      simp only [P.comp_apply, P.id, hf, hg, π, same, LinearMap.comp_apply, dc', du, ← e]

end MainClauses.ArithmeticGeometry.Chow.Tensor
