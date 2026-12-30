import Gln.Motives.AbelianVarieties.Shtukas.Abelian.TateModules.SemisimpleRepresentations
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.TateModules.Frobenius
import Gln.Motives.AbelianVarieties.Shtukas.Abelian.TateModules.RationalEndomorphismRing
import Gln.Motives.Shtukas.AbelianVarieties.Statement.NumberFieldTheorems

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Abelian.TateModuleRepresentations
open Filter Module Weights.Field Representation
open CategoryTheory (IsMonHom)
open Weights.Statement hiding AbsoluteGaloisGroupOfRationals

structure Model (K : Type) [Field K] [NumberField K] where
  A : AbelianVariety K
  abelianVarietyTheorems₂ : A.AbelianVarietyTheorems
  g : ℕ
  dim : topologicalKrullDim A.X.left = g
  ρ (ℓ) [Fact ℓ.Prime] : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) (Fin (2 * g) → ℚ_[ℓ])
  S (ℓ) [Fact ℓ.Prime] : TateModule A (ρ ℓ)
  continuous (ℓ) [Fact ℓ.Prime] : IsContinuous (ρ ℓ)
  r : (A.X ⟶ A.X) → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ
  induces (ℓ) [Fact ℓ.Prime] (φ) : IsMonHom φ → (S ℓ).Induces (S ℓ) φ ((r φ).map Int.cast).toLin'

variable {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module ℚ_[ℓ] V]
  [FiniteDimensional ℚ_[ℓ] V] {ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V}

theorem exists_model (H : NumberFieldAbelianVarietyTheorems) (h : IsTate ρ) : ∃ X : Model K, Nonempty (ρ.Equiv (X.ρ ℓ)) := by
  obtain ⟨A, ⟨T⟩⟩ := h
  obtain ⟨g, r, dim, h⟩ := ((H K).2 A).homology
  choose τ S c i using h
  exact ⟨⟨A, (H K).2 A, g, dim, τ, S, c, r, i⟩, ⟨(T.exists_equiv (S ℓ)).choose⟩⟩

variable (K ℓ) in
def tateChars : AddSubmonoid (NumberFieldGaloisGroup K → ℚ_[ℓ]) where
  carrier := {c | ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℚ_[ℓ] V) (_ : FiniteDimensional ℚ_[ℓ] V)
    (ρ : Representation ℚ_[ℓ] (NumberFieldGaloisGroup K) V), IsTate ρ ∧ ρ.character = c}
  zero_mem' := ⟨Fin 0 → ℚ_[ℓ], _, _, inferInstance, .trivial _ _ _, ⟨_, ⟨.zero _⟩⟩, funext fun _ =>
    (congrArg (LinearMap.trace _ _) (Subsingleton.elim _ 0)).trans (map_zero _)⟩
  add_mem' := by
    rintro _ _ ⟨V, _, _, _, ρ, h, rfl⟩ ⟨W, _, _, _, τ, h', rfl⟩
    exact ⟨_, _, _, inferInstance, _, h.prod h', funext fun _ => LinearMap.trace_prodMap' _ _⟩

theorem model_of_mem (H : NumberFieldAbelianVarietyTheorems) {c} (h : c ∈ tateChars ℓ K) : ∃ X : Model K, (X.ρ ℓ).character = c := by
  obtain ⟨V, _, _, _, ρ, h, rfl⟩ := h
  obtain ⟨X, ⟨e⟩⟩ := exists_model H h
  exact ⟨X, (char_iso e).symm⟩

variable (ℓ) in
theorem eventually_notMem : ∀ᶠ v : Place K in cofinite, ↑ℓ ∉ v.asIdeal :=
  (tendsto_below.eventually_ne_atTop ℓ).mono fun v h => by rwa [natCast_mem_iff hℓ.out]

def up (k : Type) [Field k] [CharZero k] {n : ℕ} : Matrix (Fin n) (Fin n) ℚ →+* End k (Fin n → k) :=
  Matrix.toLinAlgEquiv'.toRingEquiv.toRingHom.comp (Rat.castHom k).mapMatrix

theorem up_apply {k : Type} [Field k] [CharZero k] {n : ℕ} (d : Matrix (Fin n) (Fin n) ℚ) :
    up k d = (d.map (Rat.castHom k)).toLin' := rfl

theorem up_smul {k : Type} [Field k] [CharZero k] {n : ℕ} (q : ℚ) (d : Matrix (Fin n) (Fin n) ℚ) :
    up k (q • d) = (q : k) • up k d := by
  rw [up_apply, up_apply, ← map_smul]
  congr 1
  ext; simp

theorem up_injective (k : Type) [Field k] [CharZero k] {n : ℕ} : Function.Injective (up k (n := n)) :=
  Matrix.toLin'.injective.comp (Matrix.map_injective Rat.cast_injective)

namespace Model
variable (X : Model K) {f : End ℚ_[ℓ] (Fin (2 * X.g) → ℚ_[ℓ])}

variable (ℓ) in
theorem semisimple : (X.ρ ℓ).IsSemisimpleRepresentation := X.abelianVarietyTheorems₂.semisimple (X.S ℓ)

theorem mem_span (h : ∀ σ, Commute (X.ρ ℓ σ) f) : f ∈ Submodule.span ℚ_[ℓ] ((X.S ℓ).algebra : Set _) :=
  Submodule.span_mono (X.S ℓ).ring_le (X.abelianVarietyTheorems₂.tate (X.S ℓ) f h)

theorem exists_matrix (h : f ∈ (X.S ℓ).algebra) :
    ∃ d, up ℚ_[ℓ] d = f ∧ ∀ (q) [Fact q.Prime] (σ), Commute (X.ρ q σ) (up ℚ_[q] d) := by
  obtain ⟨c, φ, g, -, hφ, i, rfl⟩ := TateModule.exists_of_mem h
  have e (q) [Fact q.Prime] : up ℚ_[q] ((X.r φ).map Int.cast) = ((X.r φ).map Int.cast).toLin' := by
    rw [up_apply]; congr 1
  refine ⟨c • (X.r φ).map Int.cast, by rw [up_smul, e, i.unique (X.induces ℓ φ hφ)], fun q _ σ => ?_⟩
  rw [up_smul, e]
  exact ((X.induces q φ hφ).commute σ).smul_right _

theorem rational_trace (h : f ∈ (X.S ℓ).algebra) : IsRat (LinearMap.trace _ _ f) := by
  obtain ⟨d, rfl, -⟩ := X.exists_matrix h
  exact ⟨d.trace, by simp [up_apply, Matrix.trace]⟩

theorem rational_cofiniteFrobeniusFilter₂ (h : f ∈ (X.S ℓ).algebra) : ∀ᶠ σ in cofiniteFrobeniusFilter₂ K, IsRat (LinearMap.trace _ _ (f * X.ρ ℓ σ)) := by
  obtain ⟨c, φ, g, -, hφ, i, rfl⟩ := TateModule.exists_of_mem h
  refine eventually_frobs.2 (((X.abelianVarietyTheorems₂.weil φ).and (eventually_notMem ℓ)).mono fun v ⟨⟨t, h⟩, n⟩ σ hσ => ⟨c * t, ?_⟩)
  rw [smul_mul_assoc, map_smul, h ℓ _ _ (X.S ℓ) g σ n i hσ]
  simp

theorem compatible (ℓ q) [Fact ℓ.Prime] [Fact q.Prime] :
    ∀ᶠ σ in cofiniteFrobeniusFilter₂ K, ∃ t : ℤ, (X.ρ ℓ).character σ = t ∧ (X.ρ q).character σ = t := by
  refine eventually_frobs.2 ?_
  filter_upwards [X.abelianVarietyTheorems₂.weil (CategoryTheory.CategoryStruct.id _), eventually_notMem ℓ, eventually_notMem q]
    with v ⟨t, h⟩ a b σ hσ
  exact ⟨t, h ℓ _ _ (X.S ℓ) 1 σ a (fun _ => CategoryTheory.Category.comp_id _) hσ,
    h q _ _ (X.S q) 1 σ b (fun _ => CategoryTheory.Category.comp_id _) hσ⟩

theorem ker_mem (h : f ∈ (X.S ℓ).algebra) (N : Subrepresentation (X.ρ ℓ)) (e : N.toSubmodule = f.ker) :
    N.toRepresentation.character ∈ tateChars ℓ K := by
  obtain ⟨c, φ, g, ne, hφ, i, rfl⟩ := TateModule.exists_of_mem h
  let g' : (X.ρ ℓ).IntertwiningMap (X.ρ ℓ) := ⟨g, fun σ => (i.commute σ).symm⟩
  obtain rfl : N = g'.ker := Subrepresentation.toSubmodule_injective (e.trans (LinearMap.ker_smul _ _ (by simpa)))
  exact ⟨_, _, _, inferInstance, _, X.abelianVarietyTheorems₂.kernel (X.S ℓ) φ g' i, rfl⟩

theorem central_mem [Chebotarev] {z} (comm : ∀ σ, Commute (X.ρ ℓ σ) ((X.ρ ℓ).asAlgebraHom z))
    (rat : ∀ᶠ σ in cofiniteFrobeniusFilter₂ K, IsRat (LinearMap.trace _ _ ((X.ρ ℓ).asAlgebraHom z * X.ρ ℓ σ))) :
    (X.ρ ℓ).asAlgebraHom z ∈ (X.S ℓ).algebra := by
  obtain ⟨w, hw, s, hs, key⟩ := exists_rational (X.S ℓ).algebra.toAddSubmonoid
    (fun q _ h => TateModule.smul_mem q h) (X.mem_span comm)
  have central (d) (hd : d ∈ (X.S ℓ).algebra) : Commute w d := by
    have c : (X.ρ ℓ).asAlgebraHom z * d = d * (X.ρ ℓ).asAlgebraHom z :=
      linear_eq (LinearMap.mulRight ℚ_[ℓ] d) (LinearMap.mulLeft ℚ_[ℓ] d) (TateModule.commute_of_mem hd) z
    refine sub_eq_zero.1 (LinearMap.toMatrix'.map_eq_zero_iff.1 (Matrix.ext fun i j => ?_))
    let φ := Matrix.entryLinearMap ℚ_[ℓ] ℚ_[ℓ] i j ∘ₗ LinearMap.toMatrix'.toLinearMap ∘ₗ
      (LinearMap.mulRight ℚ_[ℓ] d - LinearMap.mulLeft ℚ_[ℓ] d)
    have hφ (x) : φ x = (x * d - d * x).toMatrix' i j := rfl
    have zero : φ ((X.ρ ℓ).asAlgebraHom z) = 0 := by rw [hφ, c]; simp
    refine (key φ (fun x hx => ?_) ⟨0, by simpa using zero⟩).trans zero
    obtain ⟨m, e, -⟩ := X.exists_matrix (sub_mem (mul_mem (hs x hx : x ∈ (X.S ℓ).algebra) hd) (mul_mem hd (hs x hx)))
    exact ⟨m i j, by rw [hφ, ← e, up_apply]; simp⟩
  obtain ⟨μ, rfl⟩ := exists_of_commute (X.semisimple ℓ) (x := w) fun u hu => Commute.span_right central u (X.mem_span hu)
  let φ (x : End ℚ_[ℓ] (Fin (2 * X.g) → ℚ_[ℓ])) := LinearMap.trace ℚ_[ℓ] _ ∘ₗ LinearMap.mulLeft ℚ_[ℓ] x
  have eq := eq_of_cofiniteFrobeniusFilter₂ (continuous_linear (X.continuous ℓ) (φ ((X.ρ ℓ).asAlgebraHom μ)))
    (continuous_linear (X.continuous ℓ) (φ ((X.ρ ℓ).asAlgebraHom z))) <| by
      filter_upwards [rat, s.eventually_all.2 fun x hx => X.rational_cofiniteFrobeniusFilter₂ (hs x hx)] with σ a b
      exact key (LinearMap.trace ℚ_[ℓ] _ ∘ₗ LinearMap.mulRight ℚ_[ℓ] (X.ρ ℓ σ)) b a
  have := semisimple_iff_trace.1 (X.semisimple ℓ) (μ - z) fun σ => by
    rw [LinearMap.trace_mul_comm, map_sub, sub_mul, map_sub, sub_eq_zero]
    exact congrFun eq σ
  rw [map_sub, sub_eq_zero] at this
  exact this ▸ hw

theorem exists_multiple [Chebotarev] {f : ρ.IntertwiningMap (X.ρ ℓ)} (inj : Function.Injective f)
    (rat : ∀ᶠ σ in cofiniteFrobeniusFilter₂ K, IsRat (ρ.character σ)) : ∃ n : ℕ, n ≠ 0 ∧ n • ρ.character ∈ tateChars ℓ K := by
  classical
  obtain ⟨μ, comm, tr⟩ := exists_central (X.semisimple ℓ) inj
  have char (σ) : LinearMap.trace _ _ ((X.ρ ℓ).asAlgebraHom μ * X.ρ ℓ σ) = ρ.character σ := by
    simpa only [asAlgebraHom_of, character] using tr (MonoidAlgebra.of _ _ σ)
  have mem := X.central_mem comm (by simpa only [char] using rat)
  obtain ⟨split, roots⟩ := roots_rational (f := (X.ρ ℓ).asAlgebraHom μ) (f' := ρ.asAlgebraHom μ) fun j => by
    simpa only [map_pow, pow_succ'] using tr (μ ^ j)
  generalize (X.ρ ℓ).asAlgebraHom μ = z at *
  let N (a) : Subrepresentation (X.ρ ℓ) :=
    ⟨z.maxGenEigenspace a, fun σ => End.mapsTo_maxGenEigenspace_of_comm (comm σ).symm a⟩
  have hN (a) : ∃ n : ℕ, n ≠ 0 ∧ n • a • (N a).toRepresentation.character ∈ tateChars ℓ K := by
    by_cases ha : a ∈ z.charpoly.roots
    · obtain ⟨m, n, ne, e⟩ := roots a ha
      have one : a • 1 ∈ (X.S ℓ).algebra := by simpa [e] using TateModule.smul_mem (m / n) (one_mem (X.S ℓ).algebra)
      refine ⟨n, ne, ?_⟩
      convert nsmul_mem (X.ker_mem (pow_mem (sub_mem mem one) _) (N a)
        ((z.maxGenEigenspace_eq_genEigenspace_finrank a).trans End.genEigenspace_nat)) m using 1
      match_scalars
      rw [e]; field_simp
    have : Subsingleton (N a).toSubmodule := finrank_zero_iff.1 ((LinearMap.finrank_maxGenEigenspace_eq z a).trans
      (by rwa [← Polynomial.count_roots, Multiset.count_eq_zero]))
    have : (N a).toRepresentation.character = 0 := funext fun σ => by
      rw [character, Subsingleton.elim ((N a).toRepresentation σ) 0, map_zero]; rfl
    exact ⟨1, one_ne_zero, by simp [this]⟩
  have fin := WellFoundedGT.finite_ne_bot_of_iSupIndep z.independent_maxGenEigenspace
  have : ρ.character = ∑ a ∈ fin.toFinset, a • (N a).toRepresentation.character := funext fun σ => by
    have hz := End.mapsTo_maxGenEigenspace_of_comm (Commute.refl z)
    rw [← char, ← comm σ, LinearMap.trace_eq_sum_trace_restrict' (f := X.ρ ℓ σ * z)
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top z.independent_maxGenEigenspace (iSup_maxGen split))
      fin fun a _ h => (N a).apply_mem_toSubmodule σ (hz a h), Finset.sum_apply]
    exact Finset.sum_congr rfl fun a _ => LinearMap.trace_comp_eq_mul_of_commute_of_isNilpotent
      (f := (N a).toRepresentation σ) (g := z.restrict (hz a)) a 
      (LinearMap.restrict_commute (comm σ) (fun _ h => (N a).apply_mem_toSubmodule σ h) (hz a))
      (z.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap a)
  rw [this]
  refine Finset.sum_induction _ (fun c => ∃ n : ℕ, n ≠ 0 ∧ n • c ∈ tateChars ℓ K) ?_ ⟨1, by simp⟩ fun a _ => hN a
  rintro a b ⟨m, hm, ha⟩ ⟨n, hn, hb⟩
  exact ⟨m * n, mul_ne_zero hm hn, by
    rw [smul_add, mul_smul, mul_smul, smul_comm m n a]; exact add_mem (nsmul_mem ha _) (nsmul_mem hb _)⟩

end Model
end ShtukaTheory.Abelian.TateModuleRepresentations
