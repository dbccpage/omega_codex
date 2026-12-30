import Gln.ZilberPink.SiegelEffective.UniformBounds.FibrePowerStatements
import Gln.ZilberPink.SiegelEffective.AtypicalForm.BoundedDegreeForms
import Gln.ZilberPink.SiegelEffective.ThetaEquations.BoundedDegree
import Gln.ZilberPink.ModularEffective.Relations.Tree
import Gln.ZilberPink.ModularEffective.Relations.Relation
import Gln.ZilberPink.ModularEffective.Relations.Defs
import Gln.ZilberPink.ModularTori.RanksUltrapowersLatticesArcs
import Gln.ZilberPink.Modular.Reduction.Arcs

set_option autoImplicit false
noncomputable section
namespace SiegelEffective.U.ConeIdealTreeStatement
open SiegelZilberPink MvPolynomial Finset ModularTori.RanksUltrapowersArcs
open ZilberPinkTori (td)

variable {A κ L : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} [Field L] [Algebra ℂ L] {n : ℕ}

omit [Fintype κ] in
theorem scale {Q : MvPolynomial κ ℂ} {k : ℕ} (hQ : Q.IsHomogeneous k) {y : κ → L} {u : L} (hu : u ≠ 0) :
    aeval (fun c => y c / u) Q = 0 ↔ aeval y Q = 0 := by
  simp only [div_eq_inv_mul]
  rw [SiegelEffective.X.hom_scale hQ, mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero hu))]

omit [Fintype κ] in
theorem mem_aff {Q : MvPolynomial κ ℂ} {k : ℕ} (hQ : Q.IsHomogeneous k) (c₀ : κ) {W : Set A}
    (h : ∀ τ ∈ W, eval (θ τ) Q = 0) : Q ∈ F.aff θ c₀ W := by
  rintro _ ⟨τ, hτ, rfl⟩
  exact (scale hQ hτ.2).2 (h τ hτ.1)

omit [Fintype κ] in
theorem sub_of {V W : Set A} (hV : F.Closed Y (F.fm θ) V) (hW : F.Closed Y (F.fm θ) W) (h : ∀ (Q : MvPolynomial κ ℂ) k,
    Q.IsHomogeneous k → (∀ τ ∈ V, eval (θ τ) Q = 0) → ∀ τ ∈ W, eval (θ τ) Q = 0) : W ⊆ V := by
  obtain ⟨T, h1, rfl⟩ := hV
  obtain ⟨T', -, rfl⟩ := hW
  refine fun τ hτ => ⟨hτ.1, fun f hf => ?_⟩
  obtain ⟨k, P, a, -, rfl⟩ := h1 hf
  exact h P k a (fun τ' b => b.2 _ hf) τ hτ

def hm (c₀ : κ) (f : MvPolynomial κ ℂ) : MvPolynomial κ ℂ :=
  ∑ k ∈ range (f.totalDegree + 1), X c₀ ^ (f.totalDegree + 1 - k) * homogeneousComponent k f

omit [Fintype κ] in
theorem isHomogeneous_homogenization (c₀ : κ) (f : MvPolynomial κ ℂ) : (hm c₀ f).IsHomogeneous (f.totalDegree + 1) :=
  IsHomogeneous.sum _ _ _ fun k hk => by
    have := (isHomogeneous_X_pow (R := ℂ) c₀ (f.totalDegree + 1 - k)).mul (homogeneousComponent_isHomogeneous k f)
    rwa [Nat.sub_add_cancel (mem_range.1 hk).le] at this

omit [Fintype κ] in
theorem aeval_hm_eq_zero_iff {c₀ : κ} (f : MvPolynomial κ ℂ) {y : κ → L} (h : y c₀ ≠ 0) :
    aeval y (hm c₀ f) = 0 ↔ aeval (fun c => y c / y c₀) f = 0 := by
  rw [← scale (isHomogeneous_homogenization c₀ f) h, hm, map_sum]
  simp only [map_mul, map_pow, aeval_X, div_self h, one_pow, one_mul]
  rw [← map_sum, sum_homogeneousComponent]

omit [Fintype κ] in
theorem eval_homogenization_eq_zero {c₀ : κ} {f : MvPolynomial κ ℂ} (h : f ∈ F.aff θ c₀ Y) : ∀ τ ∈ Y, eval (θ τ) (hm c₀ f) = 0 := fun τ hτ => by
  by_cases u : θ τ c₀ = 0
  · rw [hm, map_sum]
    exact sum_eq_zero fun k hk => by
      rw [map_mul, map_pow, eval_X, u, zero_pow (Nat.sub_ne_zero_of_lt (mem_range.1 hk)), zero_mul]
  · exact (aeval_hm_eq_zero_iff f u).2 (h _ ⟨τ, ⟨hτ, u⟩, rfl⟩)

omit [Fintype κ] in
theorem chi_hom (T : Finset κ) : (∏ i ∈ T, X i : MvPolynomial κ ℂ).IsHomogeneous (∑ _i ∈ T, 1) :=
  IsHomogeneous.prod _ _ _ fun i _ => isHomogeneous_X ℂ i

theorem chart (fx : SiegelBackgroundResults) (hM : F.Model Y θ 𝒯) {y : κ → L} {c₀ : κ} {T : Finset κ} (h0 : y c₀ ≠ 0) (hT : T ∈ 𝒯)
    (h1 : aeval y (∏ i ∈ T, X i : MvPolynomial κ ℂ) ≠ 0) {𝓔 : Set (MvPolynomial κ ℂ)}
    (h2 : ∀ x : κ → ℂ, (∀ f ∈ 𝓔, aeval x f = 0) → ∏ i ∈ T, x i ≠ 0 → ∃ τ ∈ Y, θ τ c₀ ≠ 0 ∧ F.rat θ c₀ τ = x)
    (h3 : ∀ f ∈ 𝓔, aeval y (hm c₀ f) = 0) : ∃ V, F.Subvariety Y (F.fm θ) V ∧ td ℂ y ≤ F.dim Y (F.fm θ) V + 1 ∧
      ∀ (Q : MvPolynomial κ ℂ) k, Q.IsHomogeneous k → (aeval y Q = 0 ↔ ∀ τ ∈ V, eval (θ τ) Q = 0) := by
  obtain ⟨P, hP, p0⟩ : ∃ P : Ideal (MvPolynomial κ ℂ), (∀ G, G ∈ P ↔ aeval (fun c => y c / y c₀) G = 0) ∧ P.IsPrime :=
    ⟨RingHom.ker (aeval fun c => y c / y c₀), fun _ => Iff.rfl, RingHom.ker_isPrime _⟩
  have p1 : ∏ i ∈ T, X i ∉ P := fun h => h1 ((scale (chi_hom T) h0).1 ((hP _).1 h))
  obtain ⟨v1, v2⟩ := (((fx.fK2 A κ Y θ 𝒯 hM).2 c₀).2 P fun G g => (p0.mem_or_mem (p0.isRadical
    ((vanishingIdeal_zeroLocus_eq_radical (K := ℂ) P).le fun x hx => by
      rw [map_mul]
      refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun u => ?_)
      obtain ⟨τ, a, b, rfl⟩ := h2 x (fun f hf => hx f ((hP f).2 ((aeval_hm_eq_zero_iff f h0).1 (h3 f hf)))) (by simpa using u)
      exact g _ ⟨τ, ⟨a, b⟩, rfl⟩))).resolve_left p1).2 p0 ⟨T, hT, p1⟩
  refine ⟨_, v1, ?_, fun Q k hQ => ⟨fun h τ hτ => hτ.2 Q ((hP Q).2 ((scale hQ h0).2 h)) k hQ,
    fun h => (scale hQ h0).1 ((hP Q).1 (v2.le (mem_aff hQ c₀ h)))⟩⟩
  rw [(fx.fKR A κ Y θ 𝒯 hM).2 _ c₀ v1 (by_contra fun u => p0.ne_top ((Ideal.eq_top_iff_one _).2 (v2.le (by
    rintro _ ⟨τ, hτ, rfl⟩
    exact absurd ⟨τ, hτ⟩ u)))), v2]
  obtain ⟨I, -, i1, i2⟩ := ModularEffective.R.basis (k := ℂ) fun c => y c / y c₀
  have a1 : I.card ≤ F.prk P := ((fx.fK1 κ P p0).1 _).2 ⟨fun j => I.equivFin.symm j, fun R h => by
    have := (hP _).1 h
    rw [aeval_rename] at this
    exact (i1.comp _ I.equivFin.symm.injective).eq_zero_of_aeval_eq_zero R this⟩
  refine (trdeg_le_card_of_mem_closure y (fun o : Option I => o.elim (y c₀) fun i => y i / y c₀) fun c => ?_).trans (by simpa using a1)
  rw [← div_mul_cancel₀ (y c) h0]
  exact mul_mem (algClosureIn_le_of_subset (Set.range_subset_iff.2 fun i => subset_algClosureIn _ (by exact ⟨some i, rfl⟩)) (mem_algClosureIn_iff.2 (i2 c)))
    (subset_algClosureIn _ ⟨none, rfl⟩)

theorem dim_le {q : Ideal (MvPolynomial (Fin n) ℂ)} {x : Fin n → L} (h : q.IsPrime) (hq : ∀ G, aeval x G = 0 ↔ G ∈ q) :
    ZilberPinkModular.transcendenceDimension q ≤ td ℂ x := by
  obtain ⟨S, _, g, g1, g2⟩ := ZilberPinkModular.Z.ArcsAndGenericRelations.c_side q
  have := Fintype.ofFinite S
  rw [← g1, Nat.card_eq_fintype_card]
  refine card_le_trdeg_of_algebraicIndependent x g (algebraicIndependent_iff.2 fun G z => g2.eq_zero_of_aeval_eq_zero G ?_)
  have h := comp_aeval_apply X (Ideal.Quotient.mkₐ ℂ q) (rename g G)
  rw [aeval_X_left_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2
    ((hq _).1 ((aeval_rename g x G).trans z)), aeval_rename] at h
  exact h.symm

def Has (θ : A → κ → ℂ) (e : κ ≃ Fin n) (q : Ideal (MvPolynomial (Fin n) ℂ)) (W : Set A) : Prop :=
  ∀ (Q : MvPolynomial κ ℂ) k, Q.IsHomogeneous k → (rename e Q ∈ q ↔ ∀ τ ∈ W, eval (θ τ) Q = 0)
def Hom (q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop := ∀ G ∈ q, ∀ k, homogeneousComponent k G ∈ q

theorem cone (fx : SiegelBackgroundResults) (hM : F.Model Y θ 𝒯) (e : κ ≃ Fin n) {W : Set A} (hW : F.Subvariety Y (F.fm θ) W) :
    ∃ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime ∧ Hom q ∧ Has θ e q W := by
  obtain ⟨τ, hτ⟩ := hW.2.1
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hM.ne τ (by obtain ⟨T, -, rfl⟩ := hW.1; exact hτ.1))
  obtain ⟨p0, p1, -⟩ := ((fx.fK2 A κ Y θ 𝒯 hM).2 c₀).1 W hW ⟨τ, hτ, h0⟩
  obtain ⟨B, _, _, z, hz⟩ := ModularEffective.R.exists_generic_point_of_isPrime (F.aff θ c₀ W)
  have h : ∀ (Q : MvPolynomial (Fin n) ℂ) k, Q.IsHomogeneous k → (aeval (fun i => Polynomial.X *
      Polynomial.C ((z ∘ e.symm) i)) Q = 0 ↔ aeval (z ∘ e.symm) Q = 0) := fun Q k hQ => by
    rw [SiegelEffective.X.cone_hom hQ, mul_eq_zero_iff_left (pow_ne_zero _ Polynomial.X_ne_zero), Polynomial.C_eq_zero]
  refine ⟨RingHom.ker (aeval fun i => Polynomial.X * Polynomial.C ((z ∘ e.symm) i)), RingHom.ker_isPrime _,
    fun G g k => (h _ k (homogeneousComponent_isHomogeneous k G)).2 (SiegelEffective.X.cone_comp g k), fun Q k hQ =>
      (h _ k hQ.rename_isHomogeneous).trans ?_⟩
  rw [aeval_rename, Function.comp_assoc, e.symm_comp_self, Function.comp_id, hz]
  exact ⟨fun u τ' v => (p1.ge v).2 Q u k hQ, mem_aff hQ c₀⟩

def HasBoundedDegreeRelations (θ : A → κ → ℂ) (w : ℕ) (ω : ℝ) (W : Set A) : Prop :=
  ∀ c : Fin (w + 2) → κ, ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 2)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ Form Set.univ e P ∧
    ∀ τ ∈ W, eval (θ τ ∘ c) P = 0
def HasConeEquationsOfDegreeLe (Y : Set A) (θ : A → κ → ℂ) (𝒯 : Finset (Finset κ)) (b : ℕ) : Prop :=
  ∀ c₀, ∃ 𝓔 : Set (MvPolynomial κ ℂ), (∀ f ∈ 𝓔, f.totalDegree ≤ b ∧ f ∈ F.aff θ c₀ Y) ∧ ∀ T ∈ 𝒯,
    ∀ x : κ → ℂ, (∀ f ∈ 𝓔, aeval x f = 0) → ∏ i ∈ T, x i ≠ 0 → ∃ τ ∈ Y, θ τ c₀ ≠ 0 ∧ F.rat θ c₀ τ = x

theorem node (fx : SiegelBackgroundResults) (hM : F.Model Y θ 𝒯) {b d : ℕ} (hE : HasConeEquationsOfDegreeLe Y θ 𝒯 b) (hb : b + 1 ≤ d) (e : κ ≃ Fin n) {K : Set ℂ}
    {p q₀ : Ideal (MvPolynomial (Fin n) ℂ)} (hp : p.IsPrime) (hd : ModularEffective.DegSt K d p) {W₀ : Set A} {τ : A} (t1 : τ ∈ W₀)
    (t2 : τ ∈ Y) (l : p ≤ q₀) (h0 : Has θ e q₀ W₀) :
    (∃ G ∉ p, G.totalDegree ≤ d ∧ ∀ q, ∀ W ⊆ Y, Hom q → Has θ e q W → p ≤ q → G ∈ q) ∨
      ∃ V, F.Subvariety Y (F.fm θ) V ∧ Has θ e p V ∧ HasBoundedDegreeRelations θ (F.dim Y (F.fm θ) V) d V := by
  classical
  refine or_iff_not_imp_left.2 fun no => ?_
  obtain ⟨B, _, _, x, hx⟩ := ModularEffective.R.exists_generic_point_of_isPrime p
  have hy : ∀ Q : MvPolynomial κ ℂ, aeval (x ∘ e) Q = 0 ↔ rename e Q ∈ p := fun Q => by rw [← aeval_rename, hx]
  obtain ⟨c₀, c1⟩ := Function.ne_iff.1 (hM.ne τ t2)
  obtain ⟨T, T1, T2⟩ := hM.chi τ t2
  obtain ⟨𝓔, e1, e2⟩ := hE c₀
  obtain ⟨V, v1, v2, v3⟩ := chart fx hM (y := x ∘ e) (c₀ := c₀) (fun u => c1 ((eval_X c₀).symm.trans
      ((h0 _ 1 (isHomogeneous_X ℂ c₀)).1 (l ((hy _).1 ((aeval_X _ _).trans u))) τ t1))) T1
    (fun u => T2 (by simpa using (h0 _ _ (chi_hom T)).1 (l ((hy _).1 u)) τ t1)) (e2 T T1) fun f hf => (hy _).2
      (by_contra fun u => no ⟨_, u, (totalDegree_rename_le _ _).trans ((isHomogeneous_homogenization c₀ f).totalDegree_le.trans
        ((Nat.succ_le_succ (e1 f hf).1).trans hb)), fun q W a _ h _ => (h _ _ (isHomogeneous_homogenization c₀ f)).2
          fun τ' v => eval_homogenization_eq_zero (e1 f hf).2 τ' (a v)⟩)
  have v4 := (dim_le hp hx).trans ((ModularEffective.R.transcendenceDegree_mono (g := x ∘ e) fun i =>
    subset_algClosureIn _ ⟨e.symm i, congrArg x (e.apply_symm_apply i)⟩).trans v2)
  refine ⟨V, v1, fun Q k hQ => (hy Q).symm.trans (v3 Q k hQ), fun c => ?_⟩
  by_cases inj : Function.Injective c
  · have i2 := e.injective.comp inj
    obtain ⟨S, s1, s2⟩ := exists_subset_card_eq (s := univ.image (e ∘ c)) (n := ZilberPinkModular.transcendenceDimension p + 1) (by
      rw [card_image_of_injective _ i2, card_fin]; omega)
    obtain ⟨G, g1, g2, g3, g4, -⟩ := hd S s2
    obtain ⟨P, rfl⟩ := exists_rename_eq_of_vars_subset_range G _ i2 fun i hi => by simpa using s1 (g4 hi)
    obtain ⟨k, k1, k2⟩ := SiegelEffective.X.exists_comp (AddMonoidHom.id _) g2
    have k3 := homogeneousComponent_isHomogeneous k P
    have k4 := homogeneousComponent_isHomogeneous k (rename (e ∘ c) P)
    have k5 : homogeneousComponent k (rename (e ∘ c) P) ∈ p := by_contra fun u =>
      no ⟨_, u, k4.totalDegree_le.trans (k1.trans g3), fun q W _ a _ h => a _ (h g1) k⟩
    replace k2 : homogeneousComponent k (rename (e ∘ c) P) ≠ 0 := k2
    replace k1 : k ≤ (rename (e ∘ c) P).totalDegree := k1
    rw [← rename_homogeneousComponent] at k2
    rw [← rename_homogeneousComponent, ← rename_rename] at k5
    refine ⟨d, _, le_rfl, fun u => k2 (by rw [u, map_zero]), ⟨⟨k, k1.trans g3, k3⟩, fun _ => trivial⟩, fun τ' v => ?_⟩
    rw [← eval_rename]
    exact (v3 _ k k3.rename_isHomogeneous).1 ((hy _).2 k5) τ' v
  · obtain ⟨i, j, u, ne⟩ := Function.not_injective_iff.1 inj
    exact ⟨d, X i - X j, le_rfl, sub_ne_zero.2 (X_injective.ne ne), ⟨⟨1, by omega,
      (isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)⟩, fun _ => trivial⟩, fun τ' _ => by simp [u]⟩

omit [Fintype κ] in
theorem le_of {e : κ ≃ Fin n} {p q : Ideal (MvPolynomial (Fin n) ℂ)} {W : Set A} (h : Hom q) (h1 : Has θ e q W)
    (h2 : Has θ e p W) : q ≤ p := fun G g => by
  rw [← sum_homogeneousComponent G]
  refine sum_mem fun k _ => ?_
  have a := (homogeneousComponent_isHomogeneous k G).rename_isHomogeneous (f := e.symm)
  have b := (h2 _ k a).trans (h1 _ k a).symm
  rw [rename_rename, e.self_comp_symm, rename_id_apply] at b
  exact b.2 (h G g k)

theorem eqs {g M b : ℕ} (hq : ∀ T, T ∈ QuarterTransversals g M ↔ SiegelHeightBound.Qtr T) (h : ThetaEquationsAt g M b) : HasConeEquationsOfDegreeLe (siegel g) (thetaNull₂ M) (QuarterTransversals g M) b := by
  intro c₀
  obtain ⟨𝓔, h1, h2, h3⟩ := h c₀
  generalize ex (1 / (8 * M ^ 2)) = ζ at h2 h3
  have dg : ∀ f ∈ 𝓔, f.totalDegree ≤ b := fun f hf =>
    (Finset.sup_mono (support_map_of_injective f (RingHom.injective_int (algebraMap ℤ ℂ))).ge).trans
      (QuotientDegreeBound.deg_of_growth (P := map (algebraMap ℤ ℂ) f) fun t ρ u v => by rw [eval_map, ← aeval_def]; exact h1 f hf t ρ u v)
  have ev : ∀ (x : LevelCharacteristic g M → ℂ) (f : MvPolynomial (Option (LevelCharacteristic g M)) ℤ), aeval x (aeval (fun o : Option (LevelCharacteristic g M) =>
      (o.elim (C ζ) X : MvPolynomial (LevelCharacteristic g M) ℂ)) f) = aeval (fun o : Option (LevelCharacteristic g M) => o.elim ζ x) f := fun x f =>
    (comp_aeval_apply _ (aeval x : MvPolynomial (LevelCharacteristic g M) ℂ →ₐ[ℂ] ℂ).toRingHom.toIntAlgHom f).trans
      (congrArg (aeval · f) (_root_.funext fun o => by cases o <;> simp))
  refine ⟨aeval (fun o : Option (LevelCharacteristic g M) => (o.elim (C ζ) X : MvPolynomial (LevelCharacteristic g M) ℂ)) '' 𝓔,
    Set.forall_mem_image.2 fun f hf => ⟨le_trans ?_ (dg f hf), ?_⟩, fun T hT x a b =>
      h3 x (fun f hf => (ev x f).symm.trans (a _ ⟨f, hf, rfl⟩)) ⟨T, (hq T).1 hT, prod_ne_zero_iff.1 b⟩⟩
  · conv_lhs => rw [f.as_sum, map_sum]
    refine totalDegree_finsetSum_le fun m hm => le_trans ?_ (le_totalDegree hm)
    rw [aeval_monomial, ← Algebra.smul_def]
    refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans ?_))
    cases i <;> simp
  · rintro _ ⟨τ, hτ, rfl⟩
    exact (ev _ f).trans (h2 τ hτ.1 hτ.2 f hf)

theorem num {b x : ℕ} {f : ℕ → ℕ} (hb : Big b) (hn : n ≤ b) (f1 : Monotone f) (f2 : ∀ x, x ≤ f x) (hx : b ≤ x) :
    ((fun e => f e ^ 2 ^ (n + 5))^[n + 1] x) ^ (n + 1) ^ 2 ≤ (fun e => E 1 (f e))^[b + 2] x := by
  have m := Function.monotone_iterate_of_id_le (f := fun e => E 1 (f e)) fun e => (f2 e).trans (le_E 1 _)
  have h0 : ∀ k, b ≤ f ((fun e => E 1 (f e))^[k] x) := fun k => hx.trans ((m (Nat.zero_le k) x).trans (f2 _))
  have h : ∀ k, (fun e => f e ^ 2 ^ (n + 5))^[k] x ≤ (fun e => E 1 (f e))^[k] x := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact step0 (hb.mono (h0 k)) (Le.mono (j := 5) (Le.pow (Le.atom (f1 ih)) (Le.pow (j := 1) Le.num
        (Le.add (Le.atom (hn.trans (h0 k))) Le.num))))
  rw [Function.iterate_succ_apply' _ (b + 1)]
  exact step0 (hb.mono (h0 _)) (Le.mono (j := 5) (Le.pow (Le.atom ((h _).trans ((m (Nat.succ_le_succ hn) x).trans (f2 _))))
    (Le.pow (j := 1) (Le.add (Le.atom (hn.trans (h0 _))) Le.num) Le.num)))

theorem coneIdealTreeStatement_holds (hq : ∀ g M, 0 < M → ∀ T, T ∈ QuarterTransversals g M ↔ SiegelHeightBound.Qtr T) (fx : SiegelBackgroundResults) : ConeIdealTreeStatement := by
  rintro g M b f lv eq hb hm f1 f2 pk δ V ⟨𝒢, g1, hV⟩
  have hM := fx.firstAuxiliaryFact g M _ lv.1
  have hE := eqs (hq g M lv.1.1) eq
  obtain ⟨n, hn, ⟨e⟩⟩ : ∃ n ≤ b, Nonempty (LevelCharacteristic g M ≃ Fin n) :=
    ⟨_, le_trans (by simp [two_mul]) hm, ⟨Fintype.equivFin _⟩⟩
  have u := num hb hn f1 f2 (show b ≤ δ + b + 1 by omega)
  have b0 : 65536 ≤ b := hb
  have sY : ∀ W, Opt M V W → W ⊆ siegel g := fun W h τ t => (hV.le (h.2.1 t)).1
  choose! q q1 q2 q3 using fun W (h : Opt M V W) => cone fx hM e h.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ f d → 1 ≤ d → (∀ W, Opt M V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f d ∧ (∀ F ∈ Fs, ModularEffective.IsNonzeroPolynomialOn ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) (f d)
        univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | Opt M V W}, p < r → ∃ F ∈ Fs, F ∈ r := fun {d p} G a1 a2 a3 a4 =>
    ⟨{G}, (card_singleton G).trans_le (a3.trans (f2 d)), fun F hF => by
      rw [mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, mem_singleton_self G, a4 W h l⟩⟩
  obtain ⟨t1, t2, t3⟩ := ModularEffective.tree_holds (ModularEffective.fork_holds ModularEffective.rel_holds ModularEffective.lift_holds) n (δ + b + 1) ⊤ f
    (q '' {W | Opt M V W}) (by omega) (by omega) f1 f2 (Set.forall_mem_image.2 q1) fun d p hd hp hR => by
      by_cases ex : ∃ W, Opt M V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W₀, w1, w2⟩ := ex
      obtain ⟨τ, hτ⟩ := w1.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, v3⟩ := node fx hM hE (show b + 1 ≤ d by omega) e hp hR hτ (sY _ w1 hτ) w2.le
        (q3 _ w1)
      · exact one G a1 (a2.trans (f2 d)) (by omega) fun W h l => a3 _ W (sY W h) (q2 W h) (q3 W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · obtain ⟨Θ, ⟨⟨k, k1, k2⟩, -⟩, ⟨σ, s1, s2⟩, s3⟩ := pk d V' v1 v3
        refine one (rename e Θ) (fun h => s2 ((v2 Θ k k2).1 h σ s1)) ((totalDegree_rename_le _ _).trans
          (k2.totalDegree_le.trans k1)) (by omega) fun W h l => (q3 W h Θ k k2).2 ?_
        have c1 : W ⊆ V' := sub_of v1.1 h.1.1 fun Q k a b => (q3 W h Q k a).1 (l.le ((v2 Q k a).2 b))
        refine s3 W h.1 c1 (h.2.2 V' v1 (c1.ssubset_of_ne fun z => l.not_ge (le_of (q2 W h) (q3 W h) (z ▸ v2)))
          fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => ?_⟩)
        obtain ⟨⟨k, -, k2⟩, -⟩ := g1 P a
        exact (v2 P k k2).1 (c P a) σ s
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, k1, k2⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (k2.totalDegree_le.trans (le_trans (by omega) (f2 d))))
          (by omega) fun W h _ => (q3 W h P k k2).2 fun σ s => (hV.le (h.2.1 s)).2 P a
  have eq : ∀ {W W' r}, Sub M W → Sub M W' → Has (thetaNull₂ M) e r W → Has (thetaNull₂ M) e r W' → W = W' := fun a b c d =>
    (sub_of b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (sub_of a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | Opt M V W} := fun W h W' h' z => eq h.1 h'.1 (q3 W h) (z ▸ q3 W' h')
  have u2 : δ + b + 1 ≤ (fun e => E 1 (f e))^[b + 2] (δ + b + 1) :=
    Function.monotone_iterate_of_id_le (f := fun e => E 1 (f e))
    (fun e => (f2 e).trans (le_E 1 _)) (Nat.zero_le (b + 2)) (δ + b + 1)
  generalize (fun e => E 1 (f e))^[b + 2] (δ + b + 1) = ω at u u2 ⊢
  refine ⟨t1.of_finite_image inj, (inj.ncard_image.ge.trans t2).trans u, fun W h => ?_⟩
  obtain ⟨τ, hτ⟩ := h.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := node fx hM hE (show b + 1 ≤ ω by omega) e (q1 W h) (ModularEffective.R.degSt_mono
    ((Nat.le_self_pow (by positivity) _).trans u) (t3 _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (q3 W h)
  · exact absurd (a3 _ W (sY W h) (q2 W h) (q3 W h) le_rfl) a1
  · obtain rfl := eq h.1 v1 (q3 W h) v2
    exact v3

end SiegelEffective.U.ConeIdealTreeStatement
