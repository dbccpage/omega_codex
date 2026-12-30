import Gln.Results.Clauses.GaloisRepresentations.Covers.EveryPlaceStatement
import Gln.Results.Clauses.GaloisRepresentations.Covers.NumberFieldModels
import Gln.Results.Clauses.AutomorphicForms.Eigenforms.Main
import Gln.Results.Clauses.AutomorphicForms.Eigenforms.Comparison
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.WeilDeligneParameters
import Gln.AutomorphicForms.GeneralLinear.NumberFields.GaloisRepresentations.LanglandsGroupCovers.EmbeddingsTheorem

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix GaussianFoundations LanglandsGroupTheory
open scoped Classical

noncomputable section
namespace MainClauses.ArithmeticGeometry.CoverRepresentations.CoverEveryPlace
open LocalLanglandsTheory MainClauses.ArithmeticGeometry.Param
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob satI cf)
open Lift (U)
open Transfer (Grp)
open FiniteCoverTheory.Statement (HasEigenvalues)
open FormsOfAllRanks.Statement (Eigenform)
open FormsAsCovers.Statement (params)
open GeneralLinearForms.Langlands.Cover (Restricts Everywhere Good)

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {N : Integers.Cover Θ Z} {D : Datum} {f : D.Z ≃ₜ* Z} {k : Fld} [NumberField k] {K : Type} [Field K] [NumberField K]
  {σ : k ≃+* K} {Λ : Labels N K} {y : D.Z}

def move (g : ∀ z, D.gal z ∈ Gal k ↔ f (y * z * y⁻¹) ∈ Λ.group) : Grp D k ≃ₜ* Λ.group where
  toFun z := ⟨f (y * z * y⁻¹), (g z).1 z.2⟩
  invFun u := ⟨y⁻¹ * f.symm u * y, (g _).2 (by simp [mul_assoc])⟩
  left_inv z := Subtype.ext (by simp [mul_assoc])
  right_inv u := Subtype.ext (by simp [mul_assoc])
  map_mul' z z' := Subtype.ext (by simp [mul_assoc])
  continuous_toFun := (f.continuous.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)).subtype_mk _
  continuous_invFun := ((continuous_const.mul (f.symm.continuous.comp continuous_subtype_val)).mul continuous_const).subtype_mk _

theorem congr {n : ℕ} {ρ : Λ.group →ₜ* U n} {a b} (e : a =ᶠ[cofinite] b) : HasEigenvalues Λ ρ a ↔ HasEigenvalues Λ ρ b :=
  eventually_congr (e.mono fun _ x => by rw [x])

theorem eigenform (g : RamanujanSelberg.Form K) {b} (h : ∀ᶠ v in cofinite, RamanujanSelberg.Sat v g.φ (b v)) : ∃ φ : Eigenform g.n K, b =ᶠ[cofinite] params φ := by
  have fin := eventually_cofinite.1 h
  have s v (m : v ∉ fin.toFinset) : RamanujanSelberg.Sat v g.φ (b v) := not_not.1 (mt fin.mem_toFinset.2 m)
  choose! α hα using fun v m => Eigen.exists_family (s v m).1
  exact ⟨⟨g.φ, fin.toFinset, α, Eigen.ram_cusp g.cusp, fun v m => (Eigen.ram_satake.trans Eigen.sat_iff).2 ((hα v m).symm ▸ s v m)⟩,
    fin.toFinset.eventually_cofinite_notMem.mono fun v m => (hα v m).symm⟩

theorem composite (G : Good) (h : D.IsLanglands) {i} (fr : ∀ᶠ v in cofinite, ∃ u, Λ.IsFrob v u)
    (g : ∀ z, D.gal z ∈ Gal k ↔ f (y * z * y⁻¹) ∈ Λ.group)
    (R : ∀ n (ρ : Λ.group →ₜ* U n) α, HasEigenvalues Λ ρ α → Restricts D f ρ i (((D.gal y : Qb →+* Qb).comp (inc k)).comp σ.symm.toRingHom) α)
    (F : ∀ n ≥ 1, ∀ φ : Eigenform n K, ∃ ρ : Λ.group →ₜ* U n, HasEigenvalues Λ ρ (params φ) ∧ ∀ V : Submodule ℂ (Fin n → ℂ), (∀ g, ∀ x ∈ V, (ρ g).val.mulVec x ∈ V) → V = ⊥ ∨ V = ⊤) :
    Composite D f σ Λ y i ∧ (∀ n ≥ 1, ∀ φ : Eigenform n K, ∃! π, IsFormOf σ π φ) ∧ ∀ π : AutomorphicTensorProduct.CF k, π.f.Unitary → ∃ φ : Eigenform π.rk K, IsFormOf σ π φ := by
  have O := globalCorrespondence.2.2 D h k
  have B := Pairs.base h
  have d {n} {A : Isob k} {ρ : Λ.group →ₜ* U n} : IsDual D f y A ρ ↔ IsParameter A (dualAlong (move g) ρ) :=
    ⟨fun ⟨r, p, e⟩ => (ContinuousMonoidHom.ext fun z => Subtype.ext ((e z _ rfl).trans (dualAlong_val (move g) ρ z).symm) : r = _) ▸ p,
      fun p => ⟨_, p, fun z u e => (Subtype.ext e : u = move g z) ▸ dualAlong_val (move g) ρ z⟩⟩
  have C := (LocalLanglandsTheory.localGlobal.2 D h).2.1
  have att {n} {A : Isob k} {ρ : Λ.group →ₜ* U n} : IsParameter A (dualAlong (move g) ρ) ↔ AutomorphicTensorProduct.Unit A ∧ ∀ᶠ v in cofinite, D.Unr (inc k) (mat (dualAlong (move g) ρ)) (AutomorphicRepresentationsGL.plE σ v) (satake σ A v) :=
    ((O.bijection n).characters A _).2.trans (and_congr_right fun _ => (and_iff_right (isRep_mat _ B)).trans (ae σ).symm)
  have same {n} {A A' : Isob k} {ρ : Λ.group →ₜ* U n} (p : IsParameter A (dualAlong (move g) ρ)) (u : AutomorphicTensorProduct.Unit A') (e : satake σ A =ᶠ[cofinite] satake σ A') : IsParameter A' (dualAlong (move g) ρ) :=
    att.2 ⟨u, (e.and (att.1 p).2).mono fun v x => x.1 ▸ x.2⟩
  have form (n) (pos : 1 ≤ n) (φ : Eigenform n K) : ∃ (π : AutomorphicTensorProduct.CF k) (ρ : Λ.group →ₜ* U n), IsFormOf σ π φ ∧ IsParameter {π} (dualAlong (move g) ρ) ∧ HasEigenvalues Λ ρ (params φ) := by
    obtain ⟨ρ, x, irr⟩ := F n pos φ
    obtain ⟨A, p, -⟩ := sum (move g) O ρ
    obtain ⟨π, rfl⟩ := Multiset.card_eq_one.1 ((cuspidal (move g) O B C p).2 ⟨pos, irr⟩)
    obtain ⟨Y, -, -, s⟩ := G L Θ Z N D f K Λ _ ρ _ _ φ pos (R _ ρ _ x)
    have e : mat (dualAlong (move g) ρ) = fun z => GeneralLinearForms.Langlands.Cover.dual D f ρ (y * z * y⁻¹) := funext fun z => by
      by_cases c : z ∈ (Gal k).comap D.gal
      · exact .symm (.trans (dite_eq_left ((g z).1 c)) (mat_coe (dualAlong (move g) ρ) ⟨z, c⟩).symm)
      · exact .symm (.trans (dite_eq_right (mt (g z).2 c)) ((on_mat _).off _ c).symm)
    refine ⟨π, ρ, ⟨p.1 π (Multiset.mem_singleton_self _), ?_⟩, p, x⟩
    filter_upwards [(att.1 p).2, φ.S.eventually_cofinite_notMem] with v a m
    exact LocalLanglandsTheory.Dict.unr_inj B.weil a (e ▸ unr y (unr_model σ (s v m).2))
  have back (π : AutomorphicTensorProduct.CF k) (u : π.f.Unitary) : ∃ φ : Eigenform π.rk K, IsFormOf σ π φ := by
    obtain ⟨ρ, t⟩ := representation (move g) O (Pairs.unit u) rfl
    obtain ⟨s, a, b, c⟩ := exists_forms σ B (dualAlong (move g) ρ)
    choose φ e using fun j => eigenform (a j) (c.mono fun v x => x.1 j)
    choose τ r x p _ using fun j => form _ (a j).pos (φ j)
    have q : IsParameter (Finset.univ.val.map τ) (dualAlong (move g) ρ) := att.2 ⟨fun _ m => let ⟨j, _, z⟩ := Multiset.mem_map.1 m; z ▸ (x j).1, by
      filter_upwards [c, eventually_all.2 e, eventually_all.2 fun j => (x j).2] with v c e e'
      have : ∑ j, b v j = satake σ (Finset.univ.val.map τ) v :=
        (Finset.sum_congr rfl fun j _ => ((e j).trans (e' j).symm).trans (Multiset.singleton_bind (τ j) fun π : AutomorphicTensorProduct.CF k => AutomorphicTensorProduct.sat (π.f.loc (AutomorphicRepresentationsGL.plE σ v)))).trans
          (bind_family τ fun π : AutomorphicTensorProduct.CF k => AutomorphicTensorProduct.sat (π.f.loc (AutomorphicRepresentationsGL.plE σ v))).symm
      exact this ▸ c.2⟩
    obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 ((sum (move g) O ρ).unique ((t ρ).2 ⟨1, fun _ => by simp⟩) q ▸ Multiset.mem_singleton_self π)
    have rk : (τ j).rk = (a j).n := by simpa [AutomorphicTensorProduct.rank] using (O.bijection _).rank _ _ (p j)
    exact rk ▸ ⟨φ j, x j⟩
  have one (π : AutomorphicTensorProduct.CF k) (u : π.f.Unitary) : ∃ ρ : Λ.group →ₜ* U π.rk, IsParameter {π} (dualAlong (move g) ρ) ∧ HasEigenvalues Λ ρ (satake σ {π}) := by
    obtain ⟨φ, a⟩ := back π u
    obtain ⟨π', ρ, b, p, x⟩ := form _ π.2 φ
    exact ⟨ρ, same p (Pairs.unit u) (b.2.trans a.2.symm), (congr a.2).2 x⟩
  have eig (A : Isob k) : ∀ n (ρ : Λ.group →ₜ* U n), IsParameter A (dualAlong (move g) ρ) → HasEigenvalues Λ ρ (satake σ A) := by
    induction A using Multiset.induction_on with
    | empty =>
      intro n ρ p
      obtain rfl : 0 = n := (O.bijection n).rank _ _ p
      exact .of_forall fun v u _ => by rw [charpoly_isEmpty, Polynomial.roots_one]; rfl
    | cons π A ih =>
      intro n ρ p
      obtain ⟨a, b, c⟩ := one π (p.1 π (Multiset.mem_cons_self ..))
      obtain ⟨τ, t⟩ := representation (move g) O (A := A) (fun x m => p.1 x (Multiset.mem_cons_of_mem m)) rfl
      have q := (t τ).2 ⟨1, fun _ => by simp⟩
      rw [← Multiset.singleton_add] at p ⊢
      filter_upwards [c, ih _ τ q] with v x x' u m
      rw [roots (move g) O b q p, x u m, x' u m]
      exact (Multiset.add_bind {π} A fun π : AutomorphicTensorProduct.CF k => AutomorphicTensorProduct.sat (π.f.loc (AutomorphicRepresentationsGL.plE σ v))).symm
  have iff {n} {A : Isob k} {ρ : Λ.group →ₜ* U n} : IsDual D f y A ρ ↔ AutomorphicTensorProduct.Unit A ∧ HasEigenvalues Λ ρ (satake σ A) := by
    refine d.trans ⟨fun p => ⟨p.1, eig _ _ _ p⟩, fun ⟨u, x⟩ => ?_⟩
    obtain ⟨A', p, -⟩ := sum (move g) O ρ
    refine same p u ?_
    filter_upwards [fr, x, eig _ _ _ p] with v ⟨z, m⟩ a b
    exact (b z m).symm.trans (a z m)
  refine ⟨⟨g, fun n ρ => by simpa only [d] using sum (move g) O ρ, fun A u => by simpa only [d] using representation (move g) O u rfl,
    fun n A ρ p => ⟨(O.bijection n).rank _ _ (d.1 p), cuspidal (move g) O B C (d.1 p)⟩, fun _ _ _ => iff, fun n α ρ => R n ρ α, fun n φ π pos p => ?_⟩, fun n pos φ => ?_, back⟩
  · have e (m) (ρ : Λ.group →ₜ* U m) := (congr (ρ := ρ) p.2).symm.trans (iff.trans (and_iff_right (Pairs.unit p.1))).symm
    exact ⟨(F n pos φ).imp fun ρ x => (e n ρ).1 x.1, e⟩
  · obtain ⟨π, ρ, a, p, -⟩ := form n pos φ
    exact ⟨π, a, fun π' b => Multiset.singleton_inj.1 ((sum (move g) O ρ).unique (same p (Pairs.unit b.1) (a.2.trans b.2.symm)) p)⟩

theorem everywhere (G : Good) (h : D.IsLanglands) (a : Everywhere N D f) : ∃ i : ∀ p : Nat.Primes, Qb →+* PadicAlgCl p, (∀ p (a : 𝓞 Qb), a ∈ D.P p ↔ ‖i p a‖ < 1) ∧
    ∀ (K : Type) [Field K] [NumberField K] (Λ : Labels N K) (k : Fld) [NumberField k] (σ : k ≃+* K), ∃ y, Composite D f σ Λ y i ∧
      (∀ n ≥ 1, ∀ φ : Eigenform n K, ∃! π, IsFormOf σ π φ) ∧ ∀ π : AutomorphicTensorProduct.CF k, π.f.Unitary → ∃ φ : Eigenform π.rk K, IsFormOf σ π φ := by
  obtain ⟨i, p, a⟩ := a
  refine ⟨i, p, fun K _ _ Λ k _ σ => ?_⟩
  obtain ⟨fr, ε, g, R, F⟩ := (a K).2 Λ
  obtain ⟨y, e⟩ := (Pairs.base h).weil.embAll K ((inc k).comp σ.symm.toRingHom) (D.e.comp ε)
  obtain rfl : ((D.gal y : Qb →+* Qb).comp (inc k)).comp σ.symm.toRingHom = ε := RingHom.ext fun a => D.e.injective (RingHom.congr_fun e a)
  refine ⟨y, composite G h fr (fun z => (Transfer.Global.mem (Pairs.base h) z).symm.trans (.trans (σ.symm.surjective.forall.trans (forall_congr' fun a => ?_)) (g _))) R
    fun n m φ => (F n m φ).imp fun _ x => ⟨x.1, x.2.1⟩⟩
  simp

theorem result : Result := by
  have G := GeneralLinearForms.Langlands.Cover.oneGroup₂ Collection.Top.transfers
  have E (k : Fld) [NumberField k] (n) (pos : 0 < n) := Eigen.everyRank (fun m p => (Eigen.result.2.1 k m p).forms) pos
  refine ⟨G, weilDeligneParameters, E, fun K _ _ => ?_, fun L _ Θ Z N D f h a => (everywhere G.2.2 h a).imp fun i x => ⟨x.1, fun K _ _ Λ k _ σ => (x.2 K Λ k σ).imp fun _ => And.left⟩⟩
  obtain ⟨L, _, _, Θ, Z, N, _, a, b, -⟩ := G.1.1
  obtain ⟨_, -, D, h, -, -, f, -, c⟩ := G.2.1 L Θ Z N a b
  obtain ⟨_, -, x⟩ := everywhere G.2.2 h c
  obtain ⟨_, -, c⟩ := c
  obtain ⟨Λ⟩ := (c K).1
  refine ⟨exists_model K, fun n pos => ?_, fun k _ σ => (x K Λ k σ).elim fun _ => And.right⟩
  obtain ⟨k, _, ⟨σ⟩⟩ := exists_model K
  obtain ⟨π, -, u, -⟩ := (E k n pos).nonempty
  exact (x K Λ k σ).elim fun _ z => (z.2.2 (cf π pos) u).nonempty

end MainClauses.ArithmeticGeometry.CoverRepresentations.CoverEveryPlace
