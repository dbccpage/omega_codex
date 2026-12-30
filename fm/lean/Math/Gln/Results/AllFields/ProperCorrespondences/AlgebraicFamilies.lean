import Gln.Results.AllFields.ProperCorrespondences.Steps
import Gln.Results.Clauses.Motives.HomologicalMotives.ChowMain

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits DirectSum ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (bcMap)
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.ProperChow

open Chow (H Hyper Total pullTotal)

namespace Algebraic

section polynomials

open Polynomial

theorem exists_drazin {Q : ℚ[X]} (ne : Q ≠ 0) : ∃ (N : ℕ) (V A B : ℚ[X]), V * (X * V) = V + Q * A ∧ X ^ (N + 1) * V = X ^ N + Q * B := by
  obtain ⟨R, e, hR⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q ne 0
  rw [map_zero, sub_zero] at e hR
  generalize rootMultiplicity 0 Q = N at e
  obtain ⟨W, T, t⟩ := ((irreducible_X.coprime_iff_not_dvd).2 hR).pow_left (m := N + 1)
  refine ⟨N, X ^ N * W, -(W * T), -T, ?_, ?_⟩
  · rw [e]
    linear_combination (X ^ N * W) * t
  · rw [e]
    linear_combination (X ^ N) * t

variable {K : Type} [Field K] [CharZero K] {V T : Type} [AddCommGroup V] [Module K V] [AddCommGroup T] [Module K T]

def ev (u : V →ₗ[K] V) : ℚ[X] →+* Module.End K V := (aeval (R := K) (A := Module.End K V) u).toRingHom.comp (mapRingHom (Rat.castHom K))

theorem ev_apply (u : V →ₗ[K] V) (P : ℚ[X]) : ev u P = aeval (R := K) (A := Module.End K V) u (P.map (Rat.castHom K)) := rfl

theorem ev_X (u : V →ₗ[K] V) : ev u X = u := by rw [ev_apply, map_X, aeval_X]

theorem ev_sum (u : V →ₗ[K] V) (P : ℚ[X]) : ev u P = ∑ n ∈ Finset.range (P.natDegree + 1), (P.coeff n : K) • (u ^ n : Module.End K V) := by
  rw [ev_apply, aeval_eq_sum_range' (Nat.lt_succ_of_le natDegree_map_le)]
  exact Finset.sum_congr rfl fun n _ => by rw [coeff_map, Rat.coe_castHom]

theorem ev_comm {ι : V →ₗ[K] T} {w : T →ₗ[K] T} {u : V →ₗ[K] V} (e : ∀ x, w (ι x) = ι (u x)) (P : ℚ[X]) (x : V) : ev w P (ι x) = ι (ev u P x) := by
  have pow (n : ℕ) : (w ^ n : Module.End K T) (ι x) = ι ((u ^ n : Module.End K V) x) := by
    induction n with
    | zero => rw [pow_zero, pow_zero, Module.End.one_apply, Module.End.one_apply]
    | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, e]
  rw [ev_sum, ev_sum, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun n _ => by rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, pow]

theorem ev_drazin (u : V →ₗ[K] V) {Q W A B : ℚ[X]} {N : ℕ} (hQ : ev u Q = 0) (h₁ : W * (X * W) = W + Q * A) (h₂ : X ^ (N + 1) * W = X ^ N + Q * B) :
    u ∘ₗ ev u W = ev u W ∘ₗ u ∧ ev u W ∘ₗ u ∘ₗ ev u W = ev u W ∧ (u ^ (N + 1) : Module.End K V) ∘ₗ ev u W = (u ^ N : Module.End K V) := by
  have a := congrArg (ev u) (mul_comm X W)
  have b := congrArg (ev u) h₁
  have c := congrArg (ev u) h₂
  simp only [map_mul, map_add, map_pow, ev_X, hQ, zero_mul, add_zero] at a b c
  exact ⟨a, b, c⟩

theorem ev_charpoly (L : Type) [Field L] [CharZero L] [Algebra K L] [Module.Finite K V] {I : Type*} (u : I → Module.End K V) (p : I →₀ ℚ) {Q : ℚ[X]}
    (w : Module.End L (TensorProduct K L V)) (hw : w = p.sum fun c a => Rat.castHom L a • (u c).baseChange L) (e : LinearMap.charpoly w = Q.map (Rat.castHom L)) :
    Q ≠ 0 ∧ ev (p.sum fun c q => (q : K) • u c) Q = 0 := by
  have b : (p.sum fun c q => (q : K) • u c).baseChange L = p.sum fun c a => Rat.castHom L a • (u c).baseChange L := by
    refine (map_finsuppSum (LinearMap.baseChangeHom K L V V) _ _).trans (Finsupp.sum_congr fun c _ => ?_)
    rw [map_smul, LinearMap.baseChangeHom_apply, Rat.coe_castHom, ← algebraMap_smul L, map_ratCast]
  rw [hw, ← b, LinearMap.charpoly_baseChange, Subsingleton.elim (Rat.castHom L) ((algebraMap K L).comp (Rat.castHom K)), ← Polynomial.map_map] at e
  replace e := Polynomial.map_injective _ (algebraMap K L).injective e
  refine ⟨fun z => ?_, by rw [ev_apply, ← e, LinearMap.aeval_self_charpoly]⟩
  rw [z, Polynomial.map_zero] at e
  exact (LinearMap.charpoly_monic _).ne_zero e

theorem ev_prod {M : ℕ → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] {n : ℕ} (top : ∀ i, n < i → Subsingleton (M i)) (w : (⨁ i, M i) →ₗ[K] ⨁ i, M i)
    (u : ∀ i, M i →ₗ[K] M i) (e : ∀ i x, w (lof K ℕ M i x) = lof K ℕ M i (u i x)) {Q : ℕ → ℚ[X]} (hQ : ∀ i, ev (u i) (Q i) = 0) :
    ev w (∏ i ∈ Finset.range (n + 1), Q i) = 0 := by
  refine linearMap_ext K fun i => LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ev_comm (e i), LinearMap.zero_apply]
  by_cases hi : n < i
  · rw [(top i hi).elim (ev _ _ x) 0, map_zero]
  · obtain ⟨R, hR⟩ := Finset.dvd_prod_of_mem Q (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_not_lt hi)))
    rw [hR, map_mul, hQ, zero_mul, LinearMap.zero_apply, map_zero]

theorem sum_lof {I J : Type*} (ι : V →ₗ[K] T) (w : I → T →ₗ[K] T) (u : J → V →ₗ[K] V) (σ : I → J) (e : ∀ c, w c ∘ₗ ι = ι ∘ₗ u (σ c)) (p : I →₀ ℚ) (x : V) :
    (p.sum fun c q => (q : K) • w c) (ι x) = ι (((p.mapDomain σ).sum fun c q => (q : K) • u c) x) := by
  rw [Finsupp.sum_mapDomain_index (fun _ => by rw [Rat.cast_zero, zero_smul]) fun _ _ _ => by rw [Rat.cast_add, add_smul]]
  simp only [Finsupp.sum, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul]
  exact Finset.sum_congr rfl fun c _ => congrArg _ (LinearMap.congr_fun (e c) x)

theorem sum_add {I : Type*} (u : I → V) (a : ℚ) (p p' : I →₀ ℚ) :
    (a : K) • (p.sum fun c q => (q : K) • u c) + (p'.sum fun c q => (q : K) • u c) = (a • p + p').sum fun c q => (q : K) • u c := by
  rw [Finsupp.sum_add_index' (fun _ => by rw [Rat.cast_zero, zero_smul]) fun _ _ _ => by rw [Rat.cast_add, add_smul],
    Finsupp.sum_smul_index fun _ => by rw [Rat.cast_zero, zero_smul], Finsupp.smul_sum]
  simp only [Rat.cast_mul, mul_smul]

omit [CharZero K]

theorem sum_comp {S : Type} [AddCommGroup S] [Module K S] {I J : Type*} (u : I → V →ₗ[K] T) (w : J → T →ₗ[K] S) (p : I →₀ ℚ) (p' : J →₀ ℚ) :
    (p'.sum fun c q => (q : K) • w c) ∘ₗ (p.sum fun c q => (q : K) • u c) = ∑ c ∈ p.support, (p c : K) • ∑ c' ∈ p'.support, (p' c' : K) • (w c' ∘ₗ u c) := by
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.comp_apply, Finsupp.sum, Finsupp.sum, LinearMap.sum_apply p.support, LinearMap.sum_apply p.support, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, LinearMap.sum_apply, LinearMap.sum_apply]
  rfl

theorem sum_adjoint {I : Type*} {B : V →ₗ[K] V →ₗ[K] K} {B' : T →ₗ[K] T →ₗ[K] K} (right : ∀ w, (∀ x, B x w = 0) → w = 0) (a : I → V →ₗ[K] T) (a' : I → T →ₗ[K] V)
    (e : ∀ c x w, B' (a c x) w = B x (a' c w)) (p : I →₀ ℚ) {u : V →ₗ[K] T} {u' : T →ₗ[K] V} (hu : u = p.sum fun c q => (q : K) • a c)
    (e' : ∀ x w, B' (u x) w = B x (u' w)) : u' = ∑ c ∈ p.support, (p c : K) • a' c := by
  refine LinearMap.ext fun w => sub_eq_zero.1 (right _ fun x => ?_)
  rw [map_sub, ← e', hu]
  simp only [Finsupp.sum, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul, e, sub_self]

end polynomials

attribute [local irreducible] EtaleCohomologyTheory.W Chow.gysin Chow.totalPushPull Chow.pullTotal form pushTotal ev

theorem spanCorrespondence₂_adjoint {ℓ : ℕ} [Fact ℓ.Prime] {h : Hyper ℓ Qb} (C : InverseDirectImageCalculus h) {d d' e : ℕ} {Y Y' Z : Scheme.{0}} {y : Y ⟶ Spec (.of Qb)} {y' : Y' ⟶ Spec (.of Qb)}
    {z : Z ⟶ Spec (.of Qb)} {a : Z ⟶ Y} {b : Z ⟶ Y'} (hy : IsVariety d y) (hy' : IsVariety d' y') (hz : Chow.IsPure e z) (ha : a ≫ y = z) (hb : b ≫ y' = z) (x w) :
    form h d' y' (Chow.totalPushPull h e d' y' a b x) w = form h d y x (Chow.totalPushPull h e d y b a w) := by
  rw [C.roof a b hy' (hb ▸ hz), C.roof b a hy (ha ▸ hz), LinearMap.comp_apply, LinearMap.comp_apply, (C.adjoint e b ⟨hy'.1, hy'.isProper⟩ _ _).1,
    (C.adjoint e a ⟨hy.1, hy.isProper⟩ _ _).2, ha, hb]

variable {k : CharactersWithLocalConditions.Fld} {Y Y' Y'' : Chow.Variety k} {r s : ℤ}

def swap (t : s + Y'.d = r + Y.d) (c : Chow.Roof Y Y' r) : Chow.Roof Y' Y s :=
  ⟨c.Z, c.g, c.b, c.a, c.hb, c.ha, c.e, c.pure, by have := c.degree; omega⟩

theorem act_swap (t : s + Y'.d = r + Y.d) {ℓ : ℕ} [Fact ℓ.Prime] {h : Hyper ℓ Qb} (C : InverseDirectImageCalculus h) (c : Chow.Roof Y Y' r) (x w) :
    form (X := Y'.bar) h Y'.d (pullback.snd _ _) (c.act h x) w = form (X := Y.bar) h Y.d (pullback.snd _ _) x ((swap t c).act h w) :=
  spanCorrespondence₂_adjoint (Y := Y.bar) (Y' := Y'.bar) (Z := UnitarySimilitudeShimura.bc c.g (algebraMap k Qb)) (a := bcMap _ c.a c.ha) (b := bcMap _ c.b c.hb) C (Chow.Category.variety_bar Y)
    (Chow.Category.variety_bar Y') (((Chow.st_sheets k c.e c.Z).2 c.g c.pure).2.2.2 Qb (algebraMap k Qb)) (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_snd _ _) (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_snd _ _) x w

theorem act_id (Y : Chow.Variety k) {ℓ : ℕ} [Fact ℓ.Prime] (h : Hyper ℓ Qb) : (Chow.Category.graph (𝟙 Y.X) (Category.id_comp Y.f)).act h = .id :=
  (Chow.Category.act_graph Chow.Leaves.push _ _ h).trans ((congrArg (pullTotal (X := Y.bar) (Z := Y.bar) ℓ) (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_id _)).trans Chow.Category.pullTotal_id)

attribute [local irreducible] Chow.Roof.act Chow.Correspondence.act

variable {u u' : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Hyper ℓ Qb → Total ℓ Y.bar →ₗ[ℚ_[ℓ]] Total ℓ Y'.bar}

theorem congr (a : IsAlgebraic Y Y' r @u) (e : ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h), u' ℓ h = u ℓ h) : IsAlgebraic Y Y' r @u' :=
  a.imp fun _ hp ℓ _ h => (e ℓ h).trans (hp ℓ h)

theorem isAlgebraic_correspondence_act (c : Chow.Roof Y Y' r) : IsAlgebraic Y Y' r fun _ _ h => c.act h :=
  ⟨.single c 1, fun ℓ _ h => by rw [Finsupp.sum_single_index (by rw [Rat.cast_zero, zero_smul]), Rat.cast_one, one_smul]⟩

theorem zero : IsAlgebraic Y Y' r fun _ _ _ => 0 := ⟨0, fun _ _ _ => Finsupp.sum_zero_index.symm⟩

theorem one : IsAlgebraic Y Y 0 fun _ _ _ => .id := congr (isAlgebraic_correspondence_act _) fun _ _ h => (act_id Y h).symm

theorem add (q : ℚ) (a : IsAlgebraic Y Y' r @u) (a' : IsAlgebraic Y Y' r @u') : IsAlgebraic Y Y' r fun ℓ _ h => (q : ℚ_[ℓ]) • u ℓ h + u' ℓ h := by
  obtain ⟨p, hp⟩ := a
  obtain ⟨p', hp'⟩ := a'
  refine ⟨q • p + p', fun ℓ _ h => ?_⟩
  beta_reduce
  rw [hp, hp']
  exact sum_add (K := ℚ_[ℓ]) (fun c : Chow.Roof Y Y' r => c.act h) q p p'

theorem sum {I : Type*} (S : Finset I) (q : I → ℚ) (v : I → ∀ (ℓ : ℕ) [Fact ℓ.Prime], Hyper ℓ Qb → Total ℓ Y.bar →ₗ[ℚ_[ℓ]] Total ℓ Y'.bar)
    (a : ∀ i, IsAlgebraic Y Y' r (@v i)) : IsAlgebraic Y Y' r fun ℓ _ h => ∑ i ∈ S, (q i : ℚ_[ℓ]) • v i ℓ h := by
  induction S using Finset.cons_induction with
  | empty => exact congr zero fun _ _ _ => Finset.sum_empty
  | cons i S hi ih => exact congr (add (q i) (a i) ih) fun _ _ _ => Finset.sum_cons hi

theorem comp {w : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Hyper ℓ Qb → Total ℓ Y'.bar →ₗ[ℚ_[ℓ]] Total ℓ Y''.bar} {t : ℤ} (a : IsAlgebraic Y Y' r @u) (a' : IsAlgebraic Y' Y'' s @w)
    (e : t = r + s) : IsAlgebraic Y Y'' t fun ℓ _ h => w ℓ h ∘ₗ u ℓ h := by
  subst e
  obtain ⟨p, hp⟩ := a
  obtain ⟨p', hp'⟩ := a'
  refine congr (sum p.support p _ fun c => sum p'.support p' (fun c' _ _ h => c'.act h ∘ₗ c.act h) fun c' => (Chow.roofs k Y Y' r c).2 Y'' s c') fun ℓ _ h => ?_
  rw [hp, hp']
  exact sum_comp (fun c : Chow.Roof Y Y' r => c.act h) (fun c : Chow.Roof Y' Y'' s => c.act h) p p'

theorem transpose (C : St_Calc) {w : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Hyper ℓ Qb → Total ℓ Y'.bar →ₗ[ℚ_[ℓ]] Total ℓ Y.bar} (a : IsAlgebraic Y Y' r @u) (t : s + Y'.d = r + Y.d)
    (e : ∀ (ℓ : ℕ) [Fact ℓ.Prime] h x y, form (X := Y'.bar) h Y'.d (pullback.snd _ _) (u ℓ h x) y = form (X := Y.bar) h Y.d (pullback.snd _ _) x (w ℓ h y)) :
    IsAlgebraic Y' Y s @w := by
  obtain ⟨p, hp⟩ := a
  have hY := Chow.Category.variety_bar Y
  exact congr (sum p.support p _ fun c => isAlgebraic_correspondence_act (swap t c)) fun ℓ _ h =>
    sum_adjoint ((C ℓ h).perfect (X := Y.bar) ⟨hY.1, hY.isProper⟩).2.2 (fun c : Chow.Roof Y Y' r => c.act h) (fun c => (swap t c).act h) (act_swap t (C ℓ h)) p (hp ℓ h) (e ℓ h)

variable {v : ∀ (ℓ : ℕ) [Fact ℓ.Prime], Hyper ℓ Qb → Total ℓ Y.bar →ₗ[ℚ_[ℓ]] Total ℓ Y.bar}

theorem pow (a : IsAlgebraic Y Y 0 @v) (n : ℕ) : IsAlgebraic Y Y 0 fun ℓ _ h => (v ℓ h ^ n : Module.End ℚ_[ℓ] _) := by
  induction n with
  | zero => exact congr one fun ℓ _ h => pow_zero (M := Module.End ℚ_[ℓ] (Total ℓ Y.bar)) (v ℓ h)
  | succ n ih => exact congr (comp a ih (add_zero 0).symm) fun ℓ _ h => pow_succ (M := Module.End ℚ_[ℓ] (Total ℓ Y.bar)) (v ℓ h) n

theorem polynomial (a : IsAlgebraic Y Y 0 @v) (P : Polynomial ℚ) : IsAlgebraic Y Y 0 fun ℓ _ h => ev (v ℓ h) P :=
  congr (sum (Finset.range (P.natDegree + 1)) P.coeff _ (pow a)) fun ℓ _ h => ev_sum (v ℓ h) P

set_option maxHeartbeats 2000000 in
theorem exists_degree [NumberField k] (p : Chow.Correspondence Y.d Y.f →₀ ℚ) (i : ℕ) : ∃ Q : Polynomial ℚ, ∀ (ℓ : ℕ) [Fact ℓ.Prime],
    Q ≠ 0 ∧ ev (V := H ℓ Y.bar i) (p.sum fun c q => (q : ℚ_[ℓ]) • c.act ℓ i) Q = 0 := by
  obtain ⟨Q, hQ⟩ := Chow.ringResult.2.2.2.1 k Y.X Y.f Y.d Y.variety ℚ p i
  refine ⟨Q, fun ℓ _ => ?_⟩
  obtain ⟨fin, e⟩ := hQ ℓ (Rat.castHom _)
  exact ev_charpoly (K := ℚ_[ℓ]) (V := Projector.Cohomology Y.f ℓ i) (PadicAlgCl ℓ) (Chow.Correspondence.act ℓ i) p
    (Projector.combination (Chow.Correspondence.act ℓ i) p (Rat.castHom _)) rfl e

theorem exists_polynomial [NumberField k] (a : IsAlgebraic Y Y 0 @v) : ∃ Q : Polynomial ℚ, Q ≠ 0 ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h), ev (v ℓ h) Q = 0 := by
  obtain ⟨p, hp⟩ := a
  choose Q hQ using exists_degree (p.mapDomain Chow.Category.correspondence)
  refine ⟨∏ i ∈ Finset.range (2 * Y.d + 1), Q i, Finset.prod_ne_zero_iff.2 fun i _ => (hQ i 2).1, fun ℓ _ h => ?_⟩
  refine ev_prod (M := H ℓ Y.bar) (EtaleCohomologyTheory.W_fin (l := ℓ) _ Y.d (Chow.Category.variety_bar Y).sp).2 (v ℓ h) _ (fun i x => ?_) fun i => (hQ i ℓ).2
  rw [hp]
  exact sum_lof (lof ℚ_[ℓ] ℕ (H ℓ Y.bar) i) (fun c : Chow.Roof Y Y 0 => c.act h) (Chow.Correspondence.act ℓ i) Chow.Category.correspondence
    (fun c => Chow.Category.act_lof Chow.Leaves.push c h i) p x

end Algebraic

attribute [local irreducible] EtaleCohomologyTheory.W Chow.Roof.act form Algebraic.ev

theorem algebraic (_geo : St_Geo) (C : St_Calc) : St_Alg := fun _ _ =>
  { roof := Algebraic.isAlgebraic_correspondence_act
    id := fun _ => Algebraic.one
    zero := fun _ _ _ => Algebraic.zero
    add := Algebraic.add
    comp := Algebraic.comp
    transpose := Algebraic.transpose C
    drazin := fun a => by
      obtain ⟨Q, ne, hQ⟩ := Algebraic.exists_polynomial a
      obtain ⟨N, W, A, B, h₁, h₂⟩ := Algebraic.exists_drazin ne
      exact ⟨_, Algebraic.polynomial a W, N, fun ℓ _ h => Algebraic.ev_drazin _ (hQ ℓ h) h₁ h₂⟩ }

end MainClauses.ArithmeticGeometry.ProperChow
