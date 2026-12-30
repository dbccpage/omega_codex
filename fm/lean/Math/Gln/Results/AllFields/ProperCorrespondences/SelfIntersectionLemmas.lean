import Gln.Results.AllFields.ProperCorrespondences.Steps
import Gln.Results.Clauses.Motives.Correspondences.ChowUnconditionalSteps
import Gln.Results.Clauses.Motives.TraceMap.Product
import Gln.Results.Clauses.Motives.HomologicalMotives.ChowGysinMap
import Gln.Results.Clauses.Motives.ChowCorrespondences.GradedComposition

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp)
open CharactersWithLocalConditions (Qb)
open DirectSum (lof)

namespace MainClauses.ArithmeticGeometry.ProperChow

open Chow (H adicCupProduct Hyper pull Total pullTotal Dual St_cup IsPrime primeTrace st_cup st_sheets)
open Chow.GradedCompositionPairing (app smul_app pull_pull diag_cup diag_zero exists_coord exists_cycle prime_eq product_integral val)
open Proper (IsSmoothProper)

namespace Linear

open Chow Chow.Leaves in
theorem product : St_product := st_product st_cup st_maps graph proj st_degreeAt space prime degree

theorem pushes : Chow.St_push := Chow.st_push st_cup Chow.Leaves.duality

attribute [local irreducible] EtaleCohomologyTheory.W adicCupProduct

variable {ℓ : ℕ} [Fact ℓ.Prime] {d e e' : ℕ} {T T' X E E' : Scheme.{0}} (h : Hyper ℓ Qb)

theorem form_lof (f : X ⟶ Sp Qb) {i j : ℕ} (c : i + j = 2 * d) (x : H ℓ X i) (y : H ℓ X j) :
    form h d f (lof ℚ_[ℓ] ℕ (H ℓ X) i x) (lof ℚ_[ℓ] ℕ (H ℓ X) j y) = integral h d f (adicCupProduct _ c x y) := by
  rw [form, DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof, dif_pos c, LinearMap.flip_apply, LinearMap.compr₂_apply]

theorem form_ne (f : X ⟶ Sp Qb) {i j : ℕ} (c : i + j ≠ 2 * d) (x : H ℓ X i) (y : H ℓ X j) :
    form h d f (lof ℚ_[ℓ] ℕ (H ℓ X) i x) (lof ℚ_[ℓ] ℕ (H ℓ X) j y) = 0 := by
  rw [form, DirectSum.toModule_lof, LinearMap.flip_apply, DirectSum.toModule_lof, dif_neg c, LinearMap.zero_apply, LinearMap.zero_apply]

theorem mul_lof {i j : ℕ} (w : H ℓ X i) (x : H ℓ X j) : mul w (lof ℚ_[ℓ] ℕ (H ℓ X) j x) = lof ℚ_[ℓ] ℕ (H ℓ X) (i + j) (adicCupProduct _ rfl w x) := by
  rw [mul, DirectSum.toModule_lof, app]

theorem pull_lof (a : T ⟶ X) {i : ℕ} (x : H ℓ X i) : pullTotal ℓ a (lof ℚ_[ℓ] ℕ (H ℓ X) i x) = lof ℚ_[ℓ] ℕ (H ℓ T) i (pull a i x) := by
  rw [pullTotal, DirectSum.toModule_lof, app]

theorem push_lof (f : X ⟶ Sp Qb) (j : E ⟶ X) {i k : ℕ} (hk : i + 2 * d = k + 2 * e) (x : H ℓ E i) :
    pushTotal h e d f j (lof ℚ_[ℓ] ℕ (H ℓ E) i x) = lof ℚ_[ℓ] ℕ (H ℓ X) k (push h e d f j i k x) := by
  obtain rfl : k = i + 2 * d - 2 * e := by omega
  rw [pushTotal, DirectSum.toModule_lof, if_pos (by omega), app]

theorem push_zero (f : X ⟶ Sp Qb) (j : E ⟶ X) {i : ℕ} (hk : i + 2 * d < 2 * e) (x : H ℓ E i) : pushTotal h e d f j (lof ℚ_[ℓ] ℕ (H ℓ E) i x) = 0 := by
  rw [pushTotal, DirectSum.toModule_lof, if_neg (by omega), LinearMap.zero_apply]

attribute [local irreducible] form mul pullTotal pushTotal integral push trace Chow.integral Chow.trace primeTrace

theorem swap {i a m s s' n : ℕ} (c₁ : s + m = n) (c₂ : i + a = s) (c₃ : a + s' = n) (c₄ : i + m = s') (w : H ℓ X i) (x : H ℓ X a) (y : H ℓ X m) :
    adicCupProduct n c₁ (adicCupProduct s c₂ w x) y = (-1 : ℚ_[ℓ]) ^ (i * a) • adicCupProduct n c₃ x (adicCupProduct s' c₄ w y) := by
  rw [(st_cup ℓ).comm c₂ (by omega : a + i = s) w x, map_smul, LinearMap.smul_apply, (st_cup ℓ).assoc _ c₄ c₁ c₃]

theorem form_mul (f : X ⟶ Sp Qb) {i k m : ℕ} (w : H ℓ X i) (z : H ℓ X k) (y : H ℓ X m) :
    form h d f (mul w (lof ℚ_[ℓ] ℕ (H ℓ X) k z)) (lof ℚ_[ℓ] ℕ (H ℓ X) m y) =
      (-1) ^ (i * k) * form h d f (lof ℚ_[ℓ] ℕ (H ℓ X) k z) (lof ℚ_[ℓ] ℕ (H ℓ X) (i + m) (adicCupProduct _ rfl w y)) := by
  rw [mul_lof]
  by_cases c : i + k + m = 2 * d
  · have c' : k + (i + m) = 2 * d := by omega
    rw [form_lof h f c, form_lof h f c', swap c rfl c' rfl, map_smul, smul_eq_mul]
  · rw [form_ne h f c, form_ne h f (by omega), mul_zero]

theorem ext (β : Total ℓ E' →ₗ[ℚ_[ℓ]] Total ℓ E' →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (nd : ∀ x, (∀ w, β x w = 0) → x = 0) (u u' : Total ℓ E →ₗ[ℚ_[ℓ]] Total ℓ E')
    (c : ∀ a m x y, β (u (lof ℚ_[ℓ] ℕ (H ℓ E) a x)) (lof ℚ_[ℓ] ℕ (H ℓ E') m y) = β (u' (lof ℚ_[ℓ] ℕ (H ℓ E) a x)) (lof ℚ_[ℓ] ℕ (H ℓ E') m y)) : u = u' := by
  refine DirectSum.linearMap_ext ℚ_[ℓ] fun a => LinearMap.ext fun x => sub_eq_zero.1 (nd _ fun w => ?_)
  have key : β (u (lof ℚ_[ℓ] ℕ (H ℓ E) a x)) = β (u' (lof ℚ_[ℓ] ℕ (H ℓ E) a x)) :=
    DirectSum.linearMap_ext ℚ_[ℓ] fun m => LinearMap.ext fun y => (app _ _ y).trans ((c a m x y).trans (app _ _ y).symm)
  rw [map_sub, app, app, key, sub_self, LinearMap.zero_apply]

theorem exists_dual (t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) (fin : ∀ i, Module.Finite ℚ_[ℓ] (H ℓ X i))
    (nd : ∀ i j (c : i + j = 2 * d) (x : H ℓ X i), (∀ y, t (adicCupProduct _ c x y) = 0) → x = 0) : Nonempty (Dual d t) := by
  have b : ∀ i, Module.Basis (Fin (Module.finrank ℚ_[ℓ] (H ℓ X i))) ℚ_[ℓ] (H ℓ X i) := fun i => Module.finBasis ℚ_[ℓ] (H ℓ X i)
  have rep (i j : ℕ) (c : i + j = 2 * d) (g : H ℓ X i →ₗ[ℚ_[ℓ]] ℚ_[ℓ]) : ∃ y : H ℓ X j, ∀ x, t (adicCupProduct _ c x y) = g x := by
    have ev (x y) : ((adicCupProduct _ c).compr₂ t).flip y x = t (adicCupProduct _ c x y) := by rw [LinearMap.flip_apply, LinearMap.compr₂_apply]
    obtain ⟨z, hz⟩ := EtaleCohomologyTheory.exists_eq_of_nondegenerate_bilinear ((adicCupProduct _ c).compr₂ t).flip
      (fun y o => nd j i ((add_comm j i).trans c) y fun x => by rw [(st_cup ℓ).comm _ c y x, map_smul, ← ev, o, smul_zero])
      (fun x o => nd i j c x fun y => (ev x y).symm.trans (o y)) g
    exact ⟨z, fun x => (ev x z).symm.trans (LinearMap.congr_fun hz x)⟩
  have ex : ∀ i p, ∃ y : H ℓ X (2 * d - i), ∀ (c : i ≤ 2 * d) x, t (adicCupProduct _ (Nat.add_sub_cancel' c) x y) = (b i).coord p x := fun i p => by
    by_cases c : i ≤ 2 * d
    · exact (rep _ _ (Nat.add_sub_cancel' c) _).imp fun _ hy _ => hy
    · exact ⟨0, fun c' => absurd c' c⟩
  choose b' hb using ex
  refine ⟨⟨_, b, b', fun i c p q => ?_⟩⟩
  rw [hb i p c, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
  exact if_congr eq_comm rfl rfl

variable {h}

theorem integral_pull (G : St_Geo) (C : InverseDirectImageCalculus h) {g : E ⟶ Sp Qb} (hg : IsSmoothProper e g) (π : T ⟶ E) (pure : Chow.IsPure e (π ≫ g)) (hπ : IsModification π)
    (x : H ℓ E (2 * e)) : integral h e g x = Chow.integral h e (π ≫ g) (pull π _ x) := by
  have m := C.modification (d := e) (e := e) (x := g) π (𝟙 E) hg (by rw [Category.id_comp]; exact (G.pure g e).2 hg)
    (by rw [Category.id_comp]; exact (G.pure _ e).1 pure) hπ
  rw [Category.comp_id, C.push_id hg] at m
  have m' := LinearMap.congr_fun m (lof ℚ_[ℓ] ℕ (H ℓ E) _ x)
  rw [app, pull_lof, LinearMap.id_apply] at m'
  have a := (C.adjoint e π hg (lof ℚ_[ℓ] ℕ (H ℓ T) _ (pull π _ x)) (lof ℚ_[ℓ] ℕ (H ℓ E) 0 (Chow.one ℓ E))).2
  rw [m', pull_lof, form_lof h g (Nat.zero_add (2 * e)), form_lof h (π ≫ g) (Nat.zero_add (2 * e)), (st_cup ℓ).pull_one, (st_cup ℓ).one_cup,
    (st_cup ℓ).one_cup, (C.chow e _ pure).2] at a
  exact a

theorem components (G : St_Geo) (C : InverseDirectImageCalculus h) {g : E ⟶ Sp Qb} (hg : IsSmoothProper e g) : ∃ (I : Type) (_ : Fintype I) (Z : I → Scheme.{0}) (ι : ∀ m, Z m ⟶ E),
    (∀ m, IsPrime e (ι m ≫ g)) ∧ ∀ x, integral h e g x = ∑ m, Chow.integral h e (ι m ≫ g) (pull (ι m) _ x) := by
  obtain ⟨Y, π, hY, hπ⟩ := G.cover Qb g e ((G.pure g e).2 hg)
  have pure := Chow.GradedCompositionPairing.isPure hY
  obtain ⟨A, hA⟩ := exists_cycle st_sheets pure
  refine ⟨A.I, A.fin, A.Z, fun m => A.ι m ≫ π, fun m => by rw [Category.assoc]; exact A.prime m, fun x => smul_left_injective ℚ_[ℓ] (h.top e).1 ?_⟩
  beta_reduce
  rw [integral_pull G C hg π pure hπ, ← (pushes ℓ h).1, ← hA, Chow.Cycle.trace, LinearMap.sum_apply, Finset.sum_smul]
  exact Finset.sum_congr rfl fun m _ => by rw [app, prime_eq h st_sheets Chow.Leaves.prime pushes (A.prime m), pull_pull (A.ι m) π, Category.assoc]

theorem exists_product (G : St_Geo) (C : InverseDirectImageCalculus h) {g : E ⟶ Sp Qb} {g' : E' ⟶ Sp Qb} (hg : IsSmoothProper e g) (hg' : IsSmoothProper e' g')
    (hn : 2 * e + 2 * e' = 2 * (e + e')) : ∃ τ : H ℓ (pullback g g') (2 * (e + e')) →ₗ[ℚ_[ℓ]] ℚ_[ℓ], ∀ x x',
      τ (adicCupProduct _ hn (pull (pullback.fst g g') _ x) (pull (pullback.snd g g') _ x')) = 1 * integral h e g x * integral h e' g' x' := by
  obtain ⟨I, _, Z, ι, pr, hI⟩ := components G C hg
  obtain ⟨I', _, Z', ι', pr', hI'⟩ := components G C hg'
  obtain ⟨ω, -, ω₁, -⟩ := exists_coord h (e + e')
  choose Q p₁ p₂ r sq _ hr hP using fun m m' => product_integral st_sheets Chow.Leaves.prime product pushes (pr m) (pr' m') rfl
  have ex (m m') : ∃ l : Q m m' ⟶ pullback g g', l ≫ pullback.fst g g' = p₁ m m' ≫ ι m ∧ l ≫ pullback.snd g g' = p₂ m m' ≫ ι' m' :=
    ⟨pullback.lift _ _ (by rw [Category.assoc, Category.assoc]; exact sq m m'), pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  choose l l₁ l₂ using ex
  refine ⟨∑ m, ∑ m', (r m m' : ℚ_[ℓ])⁻¹ • (ω ∘ₗ primeTrace ℓ (e + e') (p₁ m m' ≫ ι m ≫ g)) ∘ₗ pull (l m m') _, fun x x' => ?_⟩
  rw [hI, hI', one_mul, Finset.sum_mul_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m' _ => ?_
  rw [smul_app, app, (st_cup ℓ).pull_cup, pull_pull (l m m') (pullback.fst g g'), pull_pull (l m m') (pullback.snd g g'), l₁, l₂, ← pull_pull (p₁ m m') (ι m),
    ← pull_pull (p₂ m m') (ι' m'), val ω ω₁ (hP m m' ℓ h hn _ _), smul_eq_mul, mul_assoc, inv_mul_cancel_left₀ (Rat.cast_ne_zero.2 (hr m m'))]

theorem pull_diag {t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]} (D : Dual d t) (ρ : T' ⟶ T) (a b : T ⟶ X) : pull ρ _ (D.diag a b) = D.diag (ρ ≫ a) (ρ ≫ b) := by
  simp only [Dual.diag, map_sum, map_smul, (st_cup ℓ).pull_cup, pull_pull]

theorem support (Δ : St_Diagonal) {f : X ⟶ Sp Qb} (hf : IsSmoothProper d f) {t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]} (D : Dual d t) (a b : T ⟶ X) (w : a ≫ f = b ≫ f)
    {s n : ℕ} (c : 2 * d + s = n) (v : H ℓ T s) (hv : ∀ (F : Scheme.{0}) (i : F ⟶ T), i ≫ a = i ≫ b → pull i s v = 0) : adicCupProduct n c (D.diag a b) v = 0 := by
  have := hf.2
  obtain ⟨F, i, _, hi, range⟩ : ∃ (F : Scheme.{0}) (i : F ⟶ T), IsClosedImmersion i ∧ i ≫ a = i ≫ b ∧
      Set.range i = pullback.lift a b w ⁻¹' Set.range (pullback.diagonal f) := by
    refine ⟨_, pullback.fst (pullback.lift a b w) (pullback.diagonal f), inferInstance, ?_, Scheme.Pullback.range_fst _ _⟩
    have sq := pullback.condition (f := pullback.lift a b w) (g := pullback.diagonal f)
    have s₁ := congrArg (· ≫ pullback.fst f f) sq
    have s₂ := congrArg (· ≫ pullback.snd f f) sq
    simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, pullback.diagonal_fst, pullback.diagonal_snd] at s₁ s₂
    exact s₁.trans s₂.symm
  let U : T.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hU : Set.range U.ι = (Set.range i)ᶜ := U.range_ι
  refine (Chow.Leaves.vanish.1 T U F U.ι i fun x => by rw [hU]; exact (em _).symm).2 ℓ _ _ _ c _ _ ?_ (hv F i hi)
  have w' : (U.ι ≫ a) ≫ f = (U.ι ≫ b) ≫ f := by rw [Category.assoc, Category.assoc, w]
  have lift : pullback.lift _ _ w' = U.ι ≫ pullback.lift a b w :=
    pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, pullback.lift_fst]) (by rw [Category.assoc, pullback.lift_snd, pullback.lift_snd])
  refine (pull_diag D U.ι a b).trans (Δ ℓ d X f hf t D _ _ _ w' (Set.disjoint_left.2 ?_))
  rintro _ ⟨u, rfl⟩ mem
  rw [lift, Scheme.Hom.comp_apply] at mem
  exact hU.le ⟨u, rfl⟩ (range.ge mem)

section

variable {f : X ⟶ Sp Qb} (j : E ⟶ X) (j' : E' ⟶ X) {a m : ℕ} (x : H ℓ E a) (y : H ℓ E' m)

theorem pairing_ne (g : E' ⟶ Sp Qb) (c : 2 * d + (a + m) ≠ 2 * (e + e')) :
    form h e' g (pullTotal ℓ j' (pushTotal h e d f j (lof ℚ_[ℓ] ℕ (H ℓ E) a x))) (lof ℚ_[ℓ] ℕ (H ℓ E') m y) = 0 := by
  by_cases c' : a + 2 * d < 2 * e
  · rw [push_zero h f j c', map_zero, map_zero, LinearMap.zero_apply]
  · rw [push_lof h f j (k := a + 2 * d - 2 * e) (by omega), pull_lof, form_ne h g (by omega)]

theorem pairing_mul (g : E' ⟶ Sp Qb) {i : ℕ} (w : H ℓ E' i) :
    form h e' g (mul w (pullTotal ℓ j' (pushTotal h e d f j (lof ℚ_[ℓ] ℕ (H ℓ E) a x)))) (lof ℚ_[ℓ] ℕ (H ℓ E') m y) =
      (-1) ^ (i * a) * form h e' g (pullTotal ℓ j' (pushTotal h e d f j (lof ℚ_[ℓ] ℕ (H ℓ E) a x))) (lof ℚ_[ℓ] ℕ (H ℓ E') (i + m) (adicCupProduct _ rfl w y)) := by
  by_cases c' : a + 2 * d < 2 * e
  · rw [push_zero h f j c', map_zero, map_zero, map_zero, LinearMap.zero_apply, LinearMap.zero_apply, mul_zero]
  · obtain ⟨k, hk⟩ : ∃ k, a + 2 * d = k + 2 * e := ⟨a + 2 * d - 2 * e, by omega⟩
    have sg : (-1 : ℚ_[ℓ]) ^ (i * k) = (-1) ^ (i * a) := by
      have o := congrArg (fun n => ((-1 : ℚ_[ℓ]) ^ n) ^ i) hk
      simp only [pow_add, pow_mul, neg_one_sq, one_pow, mul_one] at o
      rw [pow_mul', pow_mul', o]
    rw [push_lof h f j hk, pull_lof, form_mul, sg]

theorem pairing (P : St_Perfect) (C : InverseDirectImageCalculus h) (hf : IsSmoothProper d f) (hj : IsSmoothProper e (j ≫ f)) (hj' : IsSmoothProper e' (j' ≫ f))
    (D : Dual d (integral h d f)) (p₁ : T ⟶ E) (p₂ : T ⟶ E') {n s : ℕ} (hn : 2 * e + 2 * e' = n) (τ : H ℓ T n →ₗ[ℚ_[ℓ]] ℚ_[ℓ])
    (hτ : ∀ x x', τ (adicCupProduct _ hn (pull p₁ _ x) (pull p₂ _ x')) = 1 * integral h e (j ≫ f) x * integral h e' (j' ≫ f) x') (hs : 2 * d + s = n) (c : a + m = s) :
    form h e' (j' ≫ f) (pullTotal ℓ j' (pushTotal h e d f j (lof ℚ_[ℓ] ℕ (H ℓ E) a x))) (lof ℚ_[ℓ] ℕ (H ℓ E') m y) =
      τ (adicCupProduct _ hs (D.diag (p₂ ≫ j') (p₁ ≫ j)) (adicCupProduct _ c (pull p₁ a x) (pull p₂ m y))) := by
  have v₁ := (P ℓ e E _ hj).2.2.1
  have v₂ := (P ℓ e' E' _ hj').2.2.1
  by_cases c' : a + 2 * d < 2 * e
  · rw [diag_zero (st_cup ℓ) D j j' p₁ p₂ hn hs c v₁ v₂ x y fun k _ => by omega, map_zero τ, push_zero h f j c', map_zero, map_zero, LinearMap.zero_apply]
  obtain ⟨k, hk⟩ : ∃ k, a + 2 * d = k + 2 * e := ⟨a + 2 * d - 2 * e, by omega⟩
  rw [push_lof h f j hk]
  by_cases c'' : 2 * d < k
  · rw [diag_zero (st_cup ℓ) D j j' p₁ p₂ hn hs c v₁ v₂ x y fun k _ => by omega, map_zero τ, ((P ℓ d X f hf).2.2.1 k c'').elim (push h e d f j a k x) 0,
      map_zero, map_zero, map_zero, LinearMap.zero_apply]
  have c₃ : k + m = 2 * e' := by omega
  have c₄ : a + (2 * d - k) = 2 * e := by omega
  rw [pull_lof, form_lof h _ c₃]
  exact ((diag_cup (st_cup ℓ) D j j' p₁ p₂ hn hs c v₁ v₂ x y (integral h e (j ≫ f)) (integral h e' (j' ≫ f)) τ 1 hτ (not_lt.1 c'') c₄ c₃ (push h e d f j a k x)
    fun y' => (((C.isPush j hf).2 e a k hk _).2 rfl) _ _ c₄ x y').trans (one_mul _)).symm

end

theorem move {k i a m s n : ℕ} (η : H ℓ T k) (w w' : H ℓ T i) (x : H ℓ T a) (y : H ℓ T m) (o : adicCupProduct _ rfl η (w - w') = 0) (hs : k + s = n) (c : i + a + m = s)
    (c' : a + (i + m) = s) : adicCupProduct n hs η (adicCupProduct s c (adicCupProduct _ rfl w x) y) = (-1 : ℚ_[ℓ]) ^ (i * a) • adicCupProduct n hs η (adicCupProduct s c' x (adicCupProduct _ rfl w' y)) := by
  have re (u : H ℓ T i) : adicCupProduct n hs η (adicCupProduct s c (adicCupProduct _ rfl u x) y) = adicCupProduct n (by omega : k + i + (a + m) = n) (adicCupProduct _ rfl η u) (adicCupProduct _ rfl x y) := by
    rw [(st_cup ℓ).assoc rfl rfl c (by omega) u x y, (st_cup ℓ).assoc rfl (by omega : i + (a + m) = s) _ hs η u]
  rw [map_sub, sub_eq_zero] at o
  rw [re, o, ← re, swap c rfl c' rfl, map_smul]

end Linear

end MainClauses.ArithmeticGeometry.ProperChow
