import Gln.Functoriality.SmallRank.TraceFormula.UnitaryBaseChange.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.UnitaryGroupDefs
import Gln.Functoriality.SmallRank.Lattices.ClassNumberFiniteness.AdelicLatticeFiniteness

noncomputable section

open NumberField IsDedekindDomain Filter DefiniteUnitaryGroup UnitaryBaseChange
open scoped TensorProduct Matrix

namespace FontaineMazurTheory.Automorphy.Completion.Definite

theorem isIntegral_of_pow_mul_mem {L : Submodule ℤ ℂ} (fg : L.FG) {x y : ℂ} (ne : y ≠ 0) (h : ∀ m : ℕ, x ^ m * y ∈ L) : IsIntegral ℤ x := by
  let N : Submodule ℤ ℂ := ⨅ m : ℕ, L.comap (LinearMap.mulLeft ℤ (x ^ m))
  have mem {z} : z ∈ N ↔ ∀ m : ℕ, x ^ m * z ∈ L := Submodule.mem_iInf _
  exact isIntegral_of_smul_mem_submodule N (N.ne_bot_iff.2 ⟨y, mem.2 h, ne⟩) (fg.of_le fun z hz => by simpa using mem.1 hz 0) x
    fun z hz => mem.2 fun m => by simpa [pow_succ, mul_assoc] using mem.1 hz (m + 1)

section Degree

variable (B : Type) [Ring B] [StarRing B]

def degreeLE (k : ℕ) : Submodule ℂ (unitary B → ℂ) where
  carrier := {f | ∀ L : Submodule ℤ B, L.FG → ∃ M : Submodule ℤ ℂ, M.FG ∧ ∀ (d : ℕ) (γ : unitary B), d • (γ : B) ∈ L → d ^ k * f γ ∈ M}
  zero_mem' _ _ := ⟨⊥, Submodule.fg_bot, by simp⟩
  add_mem' hf hg L fg := by
    obtain ⟨M, hM, h⟩ := hf L fg
    obtain ⟨M', hM', h'⟩ := hg L fg
    exact ⟨_, hM.sup hM', fun d γ k => by simpa [mul_add] using Submodule.add_mem_sup (h d γ k) (h' d γ k)⟩
  smul_mem' c f hf L fg := by
    obtain ⟨M, hM, h⟩ := hf L fg
    exact ⟨_, hM.map (LinearMap.mulLeft ℤ c), fun d γ k => ⟨_, h d γ k, mul_left_comm ..⟩⟩

theorem degreeLE_mono : Monotone (degreeLE B) :=
  monotone_nat_of_le_succ fun k f hf L fg => (hf L fg).imp fun M h => ⟨h.1, fun d γ mem => by
    simpa [pow_succ', mul_assoc] using nsmul_mem (h.2 d γ mem) d⟩

def polynomials : Subalgebra ℂ (unitary B → ℂ) where
  carrier := {f | ∃ k, f ∈ degreeLE B k}
  add_mem' := fun ⟨k, h⟩ ⟨k', h'⟩ => ⟨max k k', add_mem (degreeLE_mono B (le_max_left ..) h) (degreeLE_mono B (le_max_right ..) h')⟩
  mul_mem' := fun ⟨k, hf⟩ ⟨k', hg⟩ => ⟨k + k', fun L fg => by
    obtain ⟨M, hM, h⟩ := hf L fg
    obtain ⟨M', hM', h'⟩ := hg L fg
    refine ⟨_, hM.mul hM', fun d γ mem => ?_⟩
    rw [pow_add, Pi.mul_apply, mul_mul_mul_comm]
    exact Submodule.mul_mem_mul (h d γ mem) (h' d γ mem)⟩
  algebraMap_mem' c := ⟨0, fun _ _ => ⟨_, Submodule.fg_span_singleton c, by simp⟩⟩

variable {B}

theorem entry_mem {n : Type} (ψ : B →+ Matrix n n ℂ) (i j : n) : (fun γ : unitary B => ψ γ i j) ∈ polynomials B :=
  ⟨1, fun _ fg => ⟨_, fg.map (Matrix.entryLinearMap ℤ ℂ i j ∘ₗ ψ.toIntLinearMap), fun d γ k => ⟨_, k, by
    rw [map_nsmul, nsmul_eq_mul, pow_one]; rfl⟩⟩⟩

theorem eval_mem {ι : Type} {f : ι → unitary B → ℂ} (h : ∀ i, f i ∈ polynomials B) (P : MvPolynomial ι ℂ) :
    (fun γ => P.eval (f · γ)) ∈ polynomials B := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact (polynomials B).algebraMap_mem c
  | add P Q hP hQ => simp only [map_add]; exact add_mem hP hQ
  | mul_X P i hP => simp only [map_mul, MvPolynomial.eval_X]; exact mul_mem hP (h i)

end Degree

variable {E B : Type} [Field E] [NumberField E] [IsCMField E] [DivisionRing B] [Algebra E B] [StarRing B] [StarModule E B]
  [FiniteDimensional E B] {N : ℕ} {C : AutomorphyLiftingStatement.AdConj E} {S : Finset (AutomorphyLiftingStatement.Pl E)} {A : UnitaryTraceComparison.Arch N (E := E) B}

theorem exists_degree (l : HighestWeightDatum A) : ∃ k, ∀ y c, (fun γ => (l.ρ γ *ᵥ y) c) ∈ degreeLE B k := by
  have entry (a b) : (fun γ => l.ρ γ a b) ∈ polynomials B := by
    change (fun γ => ∏ i, l.ξ i (Units.map (A.ψ i).toMonoidHom (Unitary.toUnits γ)) (a i) (b i)) ∈ _
    rw [← Finset.prod_fn]
    refine prod_mem fun i _ => ?_
    obtain ⟨m, P, hP⟩ := (l.hw i).1
    have det : (fun γ : unitary B => (A.ψ i (star γ.1)).det) ∈ polynomials B := by
      have := eval_mem (fun x : Fin N × Fin N => entry_mem ((A.ψ i).toAddMonoidHom.comp starAddEquiv.toAddMonoidHom) x.1 x.2)
        (Matrix.mvPolynomialX (Fin N) (Fin N) ℂ).det
      simp only [RingHom.map_det, Matrix.mvPolynomialX_mapMatrix_eval] at this
      exact this
    convert mul_mem (eval_mem (fun x : Fin N × Fin N => entry_mem (A.ψ i).toAddMonoidHom x.1 x.2) (P (a i) (b i))) (pow_mem det m) using 1
    ext γ
    refine .trans ?_ (congrArg (· * (A.ψ i (star γ.1)).det ^ m) (hP (Units.map (A.ψ i).toMonoidHom (Unitary.toUnits γ)) (a i) (b i)))
    change _ = _ * (A.ψ i γ).det ^ m * _
    rw [mul_assoc, ← mul_pow, ← Matrix.det_mul, ← map_mul, γ.2.2]; simp
  have large (a b) : ∀ᶠ k in atTop, (fun γ => l.ρ γ a b) ∈ degreeLE B k :=
    let ⟨k, h⟩ := entry a b
    (eventually_ge_atTop k).mono fun _ le => degreeLE_mono B le h
  obtain ⟨k, hk⟩ := (eventually_all.2 fun a => eventually_all.2 (large a)).exists
  refine ⟨k, fun y c => ?_⟩
  convert (degreeLE B k).sum_smul_mem (t := .univ) y fun b _ => hk c b using 1
  ext γ; simp [Matrix.mulVec, dotProduct, mul_comm]

theorem exists_lattice {X : Set (AutomorphyLiftingStatement.Ad E ⊗[E] B)} (hX : IsCompact X) : ∃ L : Submodule ℤ B, L.FG ∧ ∀ b, 1 ⊗ₜ b ∈ X → b ∈ L := by
  have e := Module.finBasis E B
  obtain ⟨s, hs⟩ := (hX.inter_right (isClosed_closure (s := Set.range fun b : B => (1 : AutomorphyLiftingStatement.Ad E) ⊗ₜ[E] b))).elim_finite_subcover _
    (fun b : B => (isOpen_integral_coordinates e).preimage (continuous_sub_right (1 ⊗ₜ b))) fun x hx => by
      obtain ⟨_, h, b, rfl⟩ := mem_closure_iff.1 hx.2 _ ((isOpen_integral_coordinates e).preimage (continuous_sub_left x)) (by simp)
      exact Set.mem_iUnion.2 ⟨b, h⟩
  refine ⟨_, (Submodule.fg_span s.finite_toSet).sup ((Submodule.fg_span (R := 𝓞 E) (Set.finite_range e)).restrictScalars (R := ℤ)), fun b hb => ?_⟩
  obtain ⟨a, ha, near⟩ := Set.mem_iUnion₂.1 (hs ⟨hb, subset_closure ⟨b, rfl⟩⟩)
  rw [← add_sub_cancel a b]
  refine Submodule.add_mem_sup (Submodule.subset_span ha) ((e.mem_span_iff_repr_mem (𝓞 E) _).2 fun i =>
    HeightOneSpectrum.mem_integers_of_valuation_le_one E _ fun w => ?_)
  have := near w i
  dsimp only at this
  rwa [← TensorProduct.tmul_sub, localComponent_tmul, Module.Basis.baseChange_repr_tmul, show (1 : AutomorphyLiftingStatement.Ad E) w = 1 from rfl,
    ← Algebra.algebraMap_eq_smul_one, v_alg] at this

theorem of_mem_forms {l : HighestWeightDatum A} {f} (hf : f ∈ AlgebraicAutomorphicForms C l) : (∀ γ g, f (jG B C γ * g) = l.ρ γ *ᵥ f g) ∧
    ∃ U : Subgroup (FiniteAdelicUnitaryGroup₄ B C), IsOpen (U : Set (FiniteAdelicUnitaryGroup₄ B C)) ∧ ∀ u ∈ U, act t1 u f = f := by
  induction hf using Submodule.span_induction with
  | mem f h => exact h
  | zero => exact ⟨by simp, ⊤, isOpen_univ, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨h, U, hU, k⟩ := hf
    obtain ⟨h', V, hV, k'⟩ := hg
    exact ⟨by simp [h, h', Matrix.mulVec_add], U ⊓ V, hU.inter hV, fun u hu => by rw [map_add, k u hu.1, k' u hu.2]⟩
  | smul c f _ hf => exact ⟨by simp [hf.1, Matrix.mulVec_smul], hf.2.imp fun U k => ⟨k.1, fun u hu => by rw [map_smul, k.2 u hu]⟩⟩

theorem exists_exponent (F : Frame N B C S) (l : HighestWeightDatum A) : ∃ k : ℕ, ∀ f ∈ AlgebraicAutomorphicForms C l, f ≠ 0 → ∀ (ι : Type) (J : Finset ι) (t : ι → FiniteAdelicUnitaryGroup₄ B C) (q : ℕ) (x : ℂ),
    (∀ i ∈ J, q • (t i).1.1 ∈ F.hat) → ∑ i ∈ J, act t1 (t i) f = x • f → IsIntegral ℤ (q ^ k * x) := by
  obtain ⟨k, degree⟩ := exists_degree l
  refine ⟨k, fun f hf ne ι J t q x small eigen => ?_⟩
  have right (u g) : act t1 u f g = f (g * u) := Matrix.one_mulVec _
  obtain ⟨left, U, hU, fixed⟩ := of_mem_forms hf
  obtain ⟨g₀, c, ne⟩ : ∃ g c, f g c ≠ 0 := by by_contra! h; exact ne (funext₂ h)
  have := (Module.finBasis E B).index_nonempty
  obtain ⟨X, hX⟩ := cls_fin (Module.finBasis E B) C (U ⊓ F.K) (hU.inter F.facts.K_open)
  choose L fg hL using fun a : FiniteAdelicUnitaryGroup₄ B C => exists_lattice (F.hat_cpt.image (f := fun y => g₀.1.1 * y * (a⁻¹).1.1) (by fun_prop))
  choose M fg hM using fun a => degree (f a) c (L a) (fg a)
  suffices h : ∀ (m d : ℕ) (g : FiniteAdelicUnitaryGroup₄ B C), d • g.1.1 ∈ F.hat → (q ^ k * x) ^ m * (d ^ k * f (g₀ * g) c) ∈ X.sup M from
    isIntegral_of_pow_mul_mem (Submodule.fg_finset_sup X M fun a _ => fg a) ne fun m => by simpa using h m 1 1 (by simp)
  intro m
  induction m with
  | zero =>
    intro d g hg
    obtain ⟨_, hγ, a, ha, u, hu, e⟩ := hX (g₀ * g)
    obtain ⟨γ, rfl⟩ := range_jG_eq_rationalPoints.ge hγ
    rw [pow_zero, one_mul, e, ← right, fixed u hu.1, left]
    refine Finset.le_sup (f := M) ha (hM a d γ (hL a _ ⟨_, mul_mem hg (F.K_eq.subset (F.K.inv_mem hu.2)), ?_⟩))
    have : g₀.1.1 * (g.1.1 * (u⁻¹).1.1) * (a⁻¹).1.1 = 1 ⊗ₜ γ.1 :=
      congrArg (·.1.1) (show g₀ * (g * u⁻¹) * a⁻¹ = jG B C γ by rw [← mul_assoc, e]; group)
    simp only [smul_mul_assoc, mul_smul_comm, this, TensorProduct.tmul_smul]
  | succ m ih =>
    intro d g hg
    have h := congrFun₂ eigen (g₀ * g) c
    simp only [Finset.sum_apply, right, mul_assoc, Pi.smul_apply, smul_eq_mul] at h
    convert (X.sup M).sum_mem fun i hi => ih (d * q) (g * t i) (smul_mul_smul_comm d g.1.1 q (t i).1.1 ▸ mul_mem hg (small i hi)) using 1
    rw [← Finset.mul_sum, ← Finset.mul_sum, h]; push_cast; ring

theorem smul_mem_hat (F : Frame N B C S) {w : AutomorphyLiftingStatement.Pl E} (hw : w ∉ S) {g : FiniteAdelicUnitaryGroup₄ B C} (hg : g ∈ LocalUnitarySubgroup₂ B C w) {q : ℕ}
    (h : ∀ i j, Valued.v ((q • (splitPlaceProjection C (F.ψ w hw) g).val) i j) ≤ 1) (h' : ∀ i j, Valued.v ((q • (splitPlaceProjection C (F.ψ w hw) g)⁻¹.val) i j) ≤ 1) :
    q • g.1.1 ∈ F.hat := by
  have here {g : FiniteAdelicUnitaryGroup₄ B C} (h : ∀ i j, Valued.v ((q • (splitPlaceProjection C (F.ψ w hw) g).val) i j) ≤ 1) : DefiniteUnitaryGroup.pr B w (q • g.1.1) ∈ F.O w :=
    (F.O_spl w hw).ge fun i j => by rw [map_nsmul, map_nsmul]; exact h i j
  refine F.mem_hat.2 fun u => ?_
  rcases eq_or_ne u w with rfl | h1
  · exact here h
  rcases eq_or_ne u (AutomorphyLiftingStatement.conjPlace E w) with rfl | h2
  · have := F.stab w _ (here (g := g⁻¹) h')
    rwa [map_nsmul, dagger_eq_inv_of_unitary, inv_inv] at this
  · rw [map_nsmul, (mem_localUnitarySubgroup_iff₂ C).1 hg u h1 h2]
    exact nsmul_mem (one_mem _) q

end FontaineMazurTheory.Automorphy.Completion.Definite
