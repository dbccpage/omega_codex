import Gln.Reciprocity.FontaineMazur.Local.Parameters.WeilDeligne.Main
import Gln.Reciprocity.FontaineMazur.Local.Parameters.AtEll.Decomposition

noncomputable section

open Filter Topology Matrix FontaineMazurTheory.Character FontaineMazurTheory.Local.Monodromy
open IsNilpotent (exp)

namespace FontaineMazurTheory.Local.Parameters

variable {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {ℓ r : ℕ} [hℓ : Fact ℓ.Prime] {p : Nat.Primes}

namespace WeilDeligne

open Polynomial in
theorem exists_exp_eq {A : Type} [Ring A] [Algebra ℚ A] {M : A} (h : IsNilpotent M) : ∃ Y, IsUnit Y ∧ Commute Y M ∧ exp M = 1 + Y * M := by
  obtain ⟨B, eq⟩ := exists_expPolynomial (A := A) h.choose
  have comm (f : ℚ[X]) : Commute (aeval M f) M := by simpa using (Commute.all f X).map (aeval M)
  refine ⟨aeval M (1 + B * X), by simpa using ((comm B).isNilpotent_mul_left h).isUnit_one_add, comm _, ?_⟩
  rw [← sub_eq_iff_eq_add', eq M h.choose_spec, show X + X ^ 2 * B = (1 + B * X) * X by ring, map_mul, aeval_X]

theorem exists_pow_mem {U : Set Gal(Ω/ℚ)} (hU : U ∈ 𝓝 1) (g : Gal(Ω/ℚ)) : ∃ m : ℕ, m ≠ 0 ∧ g ^ m ∈ U := by
  obtain ⟨O, sub, isOpen, one⟩ := mem_nhds_iff.1 hU
  obtain ⟨N, le⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen one
  exact ⟨_, N.toSubgroup.index_ne_zero_of_finite, sub (le (N.toSubgroup.pow_index_mem g))⟩

variable (𝔓 : PrimeAbove Ω p) (ne : (p : ℕ) ≠ ℓ)

include ne in
theorem exists_of_continuous (ρ : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)) (cont : Continuous ρ) :
    ∃ W : WeilDeligne 𝔓 (PadicAlgCl ℓ) (Fin r), W.act = (fun _ φ => ρ φ.val) ∧
      (∀ j (φ : 𝔓.group), 0 < j → HasDegree j φ → IsMonodromy (𝔓.ideal.inertia Gal(Ω/ℚ)) φ.val⁻¹ ((p : ℕ) ^ j) ρ W.N) ∧
      ∀ k v, (∀ᶠ ι : 𝔓.group in 𝓝 1, HasDegree 0 ι → (ρ ι - 1) ^ k *ᵥ v = 0) ↔ W.N ^ k *ᵥ v = 0 := by
  have each {j} {φ : 𝔓.group} (pos : 0 < j) (deg : HasDegree j φ) :=
    (Raises.isInertia deg (pow_ne_zero _ p.2.ne_zero) p.2 𝔓.mem).exists_isMonodromy
      ((Nat.coprime_primes hℓ.out p.2).2 ne.symm) (Nat.one_lt_pow pos.ne' p.2.one_lt) ρ cont
  obtain ⟨N, ⟨nil, near, -⟩, τ, mem, eq⟩ := each one_pos (𝔓.exists_degree 1).choose_spec
  have power (m : ℕ) : ρ (τ ^ m) = exp ((m : PadicAlgCl ℓ) • N) := by rw [Nat.cast_smul_eq_nsmul, exp_nsmul nil, map_pow, eq]
  have all j (φ : 𝔓.group) (pos : 0 < j) (deg : HasDegree j φ) : IsMonodromy (𝔓.ideal.inertia Gal(Ω/ℚ)) φ.val⁻¹ ((p : ℕ) ^ j) ρ N := by
    obtain ⟨N', h, -⟩ := each pos deg
    obtain ⟨m, m0, small⟩ := exists_pow_mem h.eventually τ
    obtain ⟨c, e⟩ := small (pow_mem mem m)
    obtain ⟨log, -, inv⟩ := exists_log (k := PadicAlgCl ℓ) (n := Fin r)
    have same := congrArg log e
    rw [power, inv _ (nil.smul _), inv _ (h.isNilpotent.smul _), ← eq_inv_smul_iff₀ (Nat.cast_ne_zero.2 m0), smul_smul] at same
    exact ⟨nil, near, by rw [same, mul_smul_comm, smul_mul_assoc, h.conj, smul_comm]⟩
  have factor (c : PadicAlgCl ℓ) : ∃ Y, IsUnit Y ∧ Commute (c • Y) N ∧ exp (c • N) = 1 + c • Y * N :=
    (exists_exp_eq (nil.smul c)).imp fun Y h => by simpa only [commute_iff_eq, mul_smul_comm, smul_mul_assoc] using h
  have smooth : ∀ᶠ ι : 𝔓.group in 𝓝 1, HasDegree 0 ι → ∃ X, Commute X N ∧ ρ ι = 1 + X * N :=
    ((continuous_subtype_val.tendsto (1 : 𝔓.group)).eventually near).mono fun ι h zero =>
      have ⟨c, e⟩ := h (isFrobeniusPow_zero.1 zero)
      have ⟨_, _, comm, k⟩ := factor c
      ⟨_, comm, e.trans k⟩
  refine ⟨⟨fun _ φ => ρ φ.val, fun _ _ => map_mul ρ _ _, N, fun {j φ} pos deg => ?_, smooth⟩, rfl, all, fun k v => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← Nat.cast_pow, ← mul_smul_comm, ← (all j φ pos deg).conj, inv_inv, ← mul_assoc, ← mul_assoc, ← map_mul]; simp
  · rw [nhds_subtype, eventually_comap] at h
    obtain ⟨m, m0, small⟩ := exists_pow_mem h τ
    have zero := (isFrobeniusPow_zero (q := p)).2 (pow_mem mem m)
    have : (ρ (τ ^ m) - 1) ^ k *ᵥ v = 0 := small ⟨_, 𝔓.mem_group zero⟩ rfl zero
    obtain ⟨Y, unit, comm, e⟩ := factor m
    rw [power, e, add_sub_cancel_left, comm.mul_pow, ← mulVec_mulVec] at this
    exact mulVec_injective_of_isUnit ((unit.smul (Units.mk0 (m : PadicAlgCl ℓ) (Nat.cast_ne_zero.2 m0))).pow k) (this.trans (mulVec_zero _).symm)
  · refine smooth.mono fun ι s zero => ?_
    obtain ⟨X, comm, e⟩ := s zero
    rw [e, add_sub_cancel_left, comm.mul_pow, ← mulVec_mulVec, show N ^ k *ᵥ v = 0 from h, mulVec_zero]

def restriction [IsAlgClosed Ω] [Inputs.EllipticCurves] (σ : PadicAlgCl ℓ →+* ℂ) : LocalFunctor σ 𝔓 where
  domain := .univ
  trace τ _ φ := τ φ
  add _ _ _ := ⟨trivial, fun _ _ _ _ => rfl⟩
  mul _ _ := ⟨trivial, fun _ _ _ _ => rfl⟩
  permutation _ _ := ⟨trivial, fun _ _ _ _ => rfl⟩
  tate := by
    have : Fact (p : ℕ).Prime := ⟨p.2⟩
    obtain ⟨E⟩ : Nonempty (AtEll.Embedding p 𝔓) := by apply AtEll.nonempty_embedding; rfl
    obtain ⟨ρ, c, curve, -, kummer⟩ := Periods.exists_split_tateCurve ℓ E.e
    refine ⟨ρ, curve, trivial, fun j φ _ deg => ⟨?_, det_eq curve ne deg⟩⟩
    obtain ⟨g, eq⟩ := E.exists_restrict_eq φ
    have a : ρ φ 0 0 = 1 := by simpa [eq] using congrFun₂ (kummer g) 0 0
    have b : ρ φ 1 0 = 0 := by simpa [eq] using congrFun₂ (kummer g) 1 0
    simp [← det_eq curve ne deg, trace_fin_two, det_fin_two, a, b]
  transport ar irr _ := by
    obtain ⟨r, -, ρ, rfl, span, cont, -⟩ := exists_matrices irr
    obtain ⟨W, act, -⟩ := exists_of_continuous 𝔓 ne ρ (cont ar.continuous)
    refine ⟨r, W, ?_, fun _ _ _ _ => by rw [trace, act]⟩
    rintro K _ _ Λ G _ T X r' U - conductor real α ω μ value unit ⟨m, x, indep, h⟩
    obtain rfl : r = r' := by simpa using real.rank_eq
    obtain ⟨φ, one⟩ := 𝔓.exists_degree 1
    rw [act] at h
    refine Tower.ae_le_finrank_of_invariant conductor ρ (cont ar.continuous) span ar real p.2 ne 𝔓.isMaximal 𝔓.mem one value
      unit.ge indep (fun i ι mem => ?_) fun i => (h i).2.2 φ one
    have zero := (isFrobeniusPow_zero (q := p)).2 mem
    exact (h i).2.1 ⟨ι, 𝔓.mem_group zero⟩ zero

end WeilDeligne

open WeilDeligne in
theorem IsComplete.matchesAt [IsAlgClosed Ω] [Inputs.EllipticCurves] {𝔔 : ∀ p, PrimeAbove Ω p} {σ : PadicAlgCl ℓ →+* ℂ}
    {𝒮 : Set (Parameter 𝔔)} (h : IsComplete σ 𝒮) {ρ : Gal(Ω/ℚ) →* GL (Fin r) (PadicAlgCl ℓ)} {bad w P} (cont : Continuous ρ)
    (ar : IsArithmetic bad ⊤ w fun g => (ρ g).val.trace) (belongs : Belongs σ 𝒮 w (fun g => (ρ g).val.trace) P) (ne : (p : ℕ) ≠ ℓ) :
    P.MatchesAt σ ρ w p := by
  obtain ⟨W, act, monodromy, kernel⟩ := exists_of_continuous (𝔔 p) ne ((Units.coeHom _).comp ρ) (Units.continuous_val.comp cont)
  obtain ⟨tempered, eq⟩ := (restriction (𝔔 p) ne σ).traceOn_eq h ar trivial belongs W (by simp)
    (fun _ _ _ _ => by rw [WeilDeligne.trace, act]; rfl) fun j φ pos deg => by
      refine ⟨0, ?_⟩
      simpa only [act, inv_inv, pow_zero, one_smul, mul_zero, add_zero] using (setting (𝔔 p) ne).hasBounds (i := .id _) (σ := φ.val⁻¹) (w := w) .id pos.ne' deg
        ⟨bad, _, by rwa [MonoidHom.range_eq_top.2 Function.surjective_id], fun _ => rfl⟩ (monodromy j φ pos deg)
  refine ⟨tempered, fun k => ?_⟩
  rw [show monodromyKernel ρ (𝔔 p) k = LinearMap.ker (W.N ^ k).mulVecLin from
    (congrArg (Submodule.span _) (Set.ext (kernel k))).trans (Submodule.span_eq (LinearMap.ker (W.N ^ k).mulVecLin))]
  rw [act] at eq
  exact eq k

end FontaineMazurTheory.Local.Parameters
