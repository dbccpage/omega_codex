import Gln.Reciprocity.FontaineMazur.Boxes.Defs

noncomputable section

open Real NumberField FontaineMazurTheory.Traces FontaineMazurTheory.Boxes
open scoped NNReal

namespace FontaineMazurTheory.Fine

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ}

variable (B W) in
structure Member extends AdicRep Γ B where
  reader : toAdicRep.Reader
  form_mul : ∀ k g f, reader.form (k * g) (ρ k f) = reader.form g f
  exists_basis : ∃ g, reader.IsBasis g ∧
    ∀ x, reader.form x ∈ Submodule.span B.Adic (Set.range fun i => reader.form (g i))
  vec : M
  span_vec : Submodule.span B.Adic (Set.range fun g => ρ g vec) = ⊤
  w : ℕ
  χ : Γ →* B.Adic
  χ_frob : ∀ {p φ}, W.IsFrob p φ → χ φ = p
  χ_coarse : ∀ k ∈ coarse, B.gen ∣ χ k - 1
  bound : ℝ
  one_le_bound : 1 ≤ bound
  pure : ∀ {p φ}, W.IsFrob p φ → ∀ i : ℕ, ∃ a : 𝓞 B.E,
    algebraMap _ _ a = reader.form (φ ^ i) vec ∧ ‖B.emb a‖ ≤ bound * √((p : ℝ) ^ i) ^ w
  pure_inv : ∀ {p φ}, W.IsFrob p φ → ∃ a : 𝓞 B.E,
    algebraMap _ _ a = (p : B.Adic) ^ w * reader.form φ⁻¹ vec ∧ ‖B.emb a‖ ≤ bound * √p ^ w

theorem algebraMap_adic_injective (B : Base) : Function.Injective (algebraMap (𝓞 B.E) B.Adic) := by
  refine (injective_iff_map_eq_zero _).2 fun a h => by_contra fun ne => ?_
  have unit : ¬IsUnit B.ϖ := fun ⟨u, hu⟩ => by
    have sum := Units.sum_mult_mul_log u
    refine (Finset.sum_pos (fun w _ => mul_pos ?_ (log_pos ?_)) Finset.univ_nonempty).ne' sum
    · exact_mod_cast w.mult_pos
    · exact one_lt_two.trans_le (hu ▸ B.two_le w)
  obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit unit ne
  exact hn (B.gen_pow_dvd_iff.1 (h ▸ dvd_zero _))

namespace Member

variable (T : Member B W) {p : ℕ} {φ : Γ}

def trace (g : Γ) : 𝓞 B.E := Function.invFun (algebraMap _ B.Adic) (T.reader.form g T.vec)

def dualTrace (g : Γ) : 𝓞 B.E :=
  Function.invFun (algebraMap _ B.Adic) (T.χ g ^ T.w * T.reader.form g⁻¹ T.vec)

theorem trace_pow_spec (h : W.IsFrob p φ) (i : ℕ) :
    algebraMap _ _ (T.trace (φ ^ i)) = T.reader.form (φ ^ i) T.vec ∧
      ‖B.emb (T.trace (φ ^ i))‖ ≤ T.bound * √((p : ℝ) ^ i) ^ T.w := by
  obtain ⟨a, e, le⟩ := T.pure h i
  rw [trace, ← e, Function.leftInverse_invFun (algebraMap_adic_injective B)]
  exact ⟨rfl, le⟩

theorem trace_spec (h : W.IsFrob p φ) : algebraMap _ _ (T.trace φ) = T.reader.form φ T.vec ∧
    ‖B.emb (T.trace φ)‖ ≤ T.bound * √p ^ T.w := by simpa using T.trace_pow_spec h 1

theorem dualTrace_spec (h : W.IsFrob p φ) :
    algebraMap _ _ (T.dualTrace φ) = (p : B.Adic) ^ T.w * T.reader.form φ⁻¹ T.vec ∧
      ‖B.emb (T.dualTrace φ)‖ ≤ T.bound * √p ^ T.w := by
  obtain ⟨a, e, le⟩ := T.pure_inv h
  rw [dualTrace, T.χ_frob h, ← e, Function.leftInverse_invFun (algebraMap_adic_injective B)]
  exact ⟨rfl, le⟩

theorem form_apply (k g : Γ) (f : T.M) : T.reader.form g (T.ρ k f) = T.reader.form (k⁻¹ * g) f := by
  rw [← T.form_mul k (k⁻¹ * g), mul_inv_cancel_left]

theorem isBalanced : T.reader.IsBalanced := T.exists_basis.imp fun _ h => h.1

theorem isIntegralVector : T.reader.IsIntegralVector W T.vec := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt T.bound one_lt_two
  refine ⟨n + T.w, fun {p φ} h γ => ⟨_, by rw [T.form_mul, (T.trace_spec h).1], (T.trace_spec h).2.trans ?_⟩⟩
  have two : (2 : ℝ) ≤ p := mod_cast (W.prime_of_isFrob h).two_le
  rw [pow_add]
  gcongr
  · exact hn.le.trans (by gcongr)
  · exact sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩

theorem isIntegral : T.reader.IsIntegral W :=
  top_unique <| T.span_vec.ge.trans <| Submodule.span_mono fun _ ⟨g, e⟩ => ⟨g, _, T.isIntegralVector, e⟩

structure Sees (S : W.Stage) (X : ℝ) : Prop where
  coarse : S.level ≤ T.coarse
  kernel : ∀ n : ℕ, n ≤ X → S.level ≤ T.kernel n
  χ : ∀ n : ℕ, n ≤ X → ∀ k ∈ S.level, B.gen ^ n ∣ T.χ k - 1

theorem exists_coord : ∃ l : T.M →ₗ[B.Adic] B.Adic, l T.vec = 1 := by
  by_contra! none
  have le : (⊤ : Submodule B.Adic T.M) ≤ .comap (T.reader.form 1) (IsLocalRing.maximalIdeal B.Adic) := by
    rw [← T.span_vec, Submodule.span_le]
    rintro _ ⟨g, rfl⟩ ⟨u, hu⟩
    exact none ((u⁻¹ : B.Adicˣ).1 • (T.reader.form 1 ∘ₗ T.ρ g)) (by simp [← hu])
  obtain ⟨f, e⟩ := T.reader.surjective 1 1
  exact le (Submodule.mem_top (x := f)) (e ▸ isUnit_one)

def coord (g : Γ) : T.M →ₗ[B.Adic] B.Adic := T.exists_coord.choose ∘ₗ T.ρ g⁻¹

theorem coord_mul (k g : Γ) (f : T.M) : T.coord (k * g) (T.ρ k f) = T.coord g f := by simp [coord]

@[simp] theorem coord_vec (g : Γ) : T.coord g (T.ρ g T.vec) = 1 := by
  simpa [coord] using T.exists_coord.choose_spec

theorem exists_marked : ∃ (g : Fin T.rank → Γ) (b : Module.Basis (Fin T.rank) B.Adic T.M),
    ∀ i, b i = T.ρ (g i) T.vec := by
  have := Module.finitePresentation_of_finite B.Adic T.M
  obtain ⟨ι, g, b, h⟩ := Module.exists_basis_of_span_of_flat _ T.span_vec
  let e := b.indexEquiv (Module.finBasis B.Adic T.M)
  exact ⟨g ∘ e.symm, b.reindex e, fun i => (b.reindex_apply e i).trans (h _)⟩

def marked : Fin T.rank → Γ := T.exists_marked.choose

def basis : Module.Basis (Fin T.rank) B.Adic T.M := T.exists_marked.choose_spec.choose

theorem basis_apply (i) : T.basis i = T.ρ (T.marked i) T.vec := T.exists_marked.choose_spec.choose_spec i

open Classical in
def elementNoiseWeight (g : Γ) : ℝ≥0 := if ∃ i, (T.marked i)⁻¹ * g ∈ T.coarse then T.coarse.index else 0

end Member

end FontaineMazurTheory.Fine
