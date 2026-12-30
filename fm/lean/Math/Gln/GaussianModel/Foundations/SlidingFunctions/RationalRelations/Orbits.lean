import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Basic

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Relations
open GaussianFoundations.Motives Filter Matrix Function Set
variable {ℓ : ℕ} [Fact ℓ.Prime] {M : Coefs ℓ} {x y : Fin M.s → ℚ_[ℓ]}

variable (M) in
def fn (i : M.TypeIndex) : (Fin M.s → ℚ_[ℓ]) →ₗ[ℚ_[ℓ]] GalQ → ℚ_[ℓ] := mulVecLin (.of fun σ j => (M.form i σ j : ℚ_[ℓ]))

theorem fn_apply (i x σ) : fn M i x σ = ∑ j, (M.form i σ j : ℚ_[ℓ]) * x j := rfl

theorem fn_coe (i) (x : Fin M.s → ℤ_[ℓ]) (σ) : fn M i (x ·) σ = (M.form i σ ⬝ᵥ x : ℤ_[ℓ]) := by simp [fn_apply, dotProduct, PadicInt.coe_sum]

theorem continuous_form (i) : Continuous (M.form i) := continuous_const.matrix_vecMul (map_continuous M.act)

theorem continuous_fn (i x) : Continuous (fn M i x) := by
  rw [funext (fn_apply i x)]
  exact continuous_finsetSum _ fun j _ => .mul_const (continuous_subtype_val.comp ((continuous_apply j).comp (continuous_form i))) _

theorem exists_multiple {s : ℕ} (x : Fin s → ℚ_[ℓ]) : ∃ (n : ℕ) (y : Fin s → ℤ_[ℓ]), n ≠ 0 ∧ (fun j => (y j : ℚ_[ℓ])) = n • x := by
  obtain ⟨n, h⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (Padic.norm_p_lt_one (p := ℓ))).smul_const x).norm.eventually_le_const
    (u := 1) (by simp)).exists
  exact ⟨ℓ ^ n, fun j => ⟨_, (norm_le_pi_norm _ j).trans h⟩, NeZero.ne _, by ext; simp⟩

theorem fn_injective : Injective (fn M 0) := (injective_iff_map_eq_zero _).2 fun x h => by
  obtain ⟨n, y, z, e⟩ := exists_multiple x
  obtain rfl := M.faithful y fun σ => Subtype.ext ((fn_coe 0 y σ).symm.trans (by rw [e, map_nsmul, h, smul_zero]; rfl))
  exact (smul_eq_zero_iff_right z).1 e.symm

theorem act_eq {p σ τ} (g : M.Good p) (h : σ⁻¹ * τ ∈ inertia p) : M.act τ = M.act σ := by
  rw [← mul_inv_cancel_left σ τ, map_mul, g.unramified _ h, mul_one]

variable (M) in
structure Orbit where
  p : Nat.Primes
  F : GalQ
  good : M.Good p
  frob : IsFrobMod p F
  i : M.TypeIndex
  k : ℕ

namespace Orbit
variable (o : Orbit M)

abbrev σ : GalQ := o.F ^ o.k

def form (j : Fin M.s) : ℚ_[ℓ] := M.form o.i o.σ j

def pow (α : ℂ) : ℂ := (α * Real.log o.p).exp ^ o.k

end Orbit

structure Free {n : ℕ} (o : Fin n → Orbit M) : Prop where
  primes : Injective fun j => (o j).p
  forms : LinearIndependent ℚ_[ℓ] fun j => (o j).form

theorem Free.cons_primes {n} {o : Fin n → Orbit M} (h : Free o) {b : Orbit M} (m : b.p ∉ range fun j => (o j).p) :
    Injective fun j => (vecCons b o j).p := by
  convert Fin.cons_injective_of_injective m h.primes using 1
  exact Fin.comp_cons Orbit.p b o

theorem Free.bijective {o : Fin M.s → Orbit M} (h : Free o) : Bijective fun x j => (o j).form ⬝ᵥ x :=
  have u := (linearIndependent_rows_iff_isUnit (A := .of fun j => (o j).form)).1 h.forms
  ⟨mulVec_injective_iff_isUnit.2 u, mulVec_surjective_iff_isUnit.2 u⟩

def Nearly {𝕜 : Type} [NormedField 𝕜] (w : Orbit M → 𝕜) : Prop := ∀ (b : Orbit M) (o : Fin M.s → Orbit M) (a : Fin (M.s + 1) → ℤ), Free o →
  b.p ∉ range (fun j => (o j).p) → (∀ x, ∃ j, (vecCons b o j).form ⬝ᵥ x ≠ a j) → ∀ K ≥ (0 : ℝ), ∀ᶠ N : ℕ in atTop,
    ∃ m : Fin (M.s + 1) → ℤ, (∀ j, |(m j : ℝ)| ≤ (ℓ ^ 6) ^ N) ∧ m ⬝ᵥ a ≠ 0 ∧ K ^ N * ‖∑ j, m j * w (vecCons b o j)‖ < 1

variable [Systems.Densities]

variable (M) in
theorem ext_orbits {E : Set Nat.Primes} (fin : E.Finite) {f g : GalQ → ℚ_[ℓ]} (c : Continuous f) (c' : Continuous g)
    (h : ∀ o : Orbit M, o.p ∉ E → o.i = 0 → f o.σ = g o.σ) : f = g := by
  have e : ∀ᶠ p : ℕ in atTop, p ∉ (·.1) '' E := Nat.cofinite_eq_atTop ▸ (fin.image _).eventually_cofinite_notMem
  refine c.ext_on (Systems.Densities.chebotarev (Systems.usual_le_atTop (e.and (M.unramified.and (eventually_ne_atTop ℓ))))) c' ?_
  rintro σ ⟨p, hp, ⟨n, u, l⟩, F⟩
  simpa [Orbit.σ] using h ⟨⟨p, hp⟩, σ, ⟨hp, l, u hp⟩, F.mod, 0, 1⟩ (fun m => n ⟨_, m, rfl⟩) rfl

variable (M) in
theorem exists_free {E : Set Nat.Primes} (fin : E.Finite) {n} (le : n ≤ M.s) : ∃ o : Fin n → Orbit M, Free o ∧ ∀ j, (o j).p ∉ E := by
  induction n with
  | zero => exact ⟨![], ⟨injective_of_subsingleton _, linearIndependent_empty_type⟩, by simp⟩
  | succ n ih
  obtain ⟨o, f, off⟩ := ih (by omega)
  suffices ∃ b : Orbit M, b.p ∉ E ∪ range (fun j => (o j).p) ∧ b.form ∉ Submodule.span ℚ_[ℓ] (range fun j => (o j).form) by
    obtain ⟨b, m, i⟩ := this
    refine ⟨vecCons b o, ⟨f.cons_primes (m <| .inr ·), ?_⟩, Fin.cases (m <| .inl ·) off⟩
    convert linearIndependent_finCons.2 ⟨f.forms, i⟩ using 1
    exact Fin.comp_cons Orbit.form b o
  by_contra! h
  obtain ⟨x, z, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := mulVecLin (.of fun j => (o j).form)) (by simpa))
  refine n (fn_injective (ext_orbits M (fin.union (finite_range fun j => (o j).p)) (continuous_fn ..) (continuous_fn ..) fun b m e => ?_))
  rw [map_zero, ← e]
  exact Submodule.span_le (p := LinearMap.ker ((dotProductBilin ℚ_[ℓ] ℚ_[ℓ]).flip x)).2 (range_subset_iff.2 (congrFun z)) (h b m)

end GaussianFoundations.SlidingFunctions.Relations
