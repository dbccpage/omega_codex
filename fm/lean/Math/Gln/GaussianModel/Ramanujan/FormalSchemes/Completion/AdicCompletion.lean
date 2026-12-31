import Gln.GaussianModel.Ramanujan.Tube.FormalScheme.Foliations.Completion
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Frobenius.PowerBases

namespace RamanujanBound.Formal.Example

variable {P R : Type} [CommRing P] [CommRing R] {φ : P →+* R} {J : Ideal P} {F : ℕ → Ideal R}

variable (φ J F) in
structure IsCompletion : Prop where
  anti : Antitone F
  mem_iff (N : ℕ) (a : P) : φ a ∈ F N ↔ a ∈ J ^ N
  dense (N : ℕ) (f : R) : ∃ a, φ a - f ∈ F N
  eq_zero (f : R) : (∀ N, f ∈ F N) → f = 0
  limit (f : ℕ → R) : (∀ M N, M ≤ N → f N - f M ∈ F M) → ∃ g, ∀ N, g - f N ∈ F N

namespace IsCompletion

variable (H : IsCompletion φ J F)
include H

theorem exists_proj (N : ℕ) : ∃ q : R →+* P ⧸ J ^ N, ∀ f a, Ideal.Quotient.mk _ a = q f ↔ φ a - f ∈ F N := by
  let e := RingEquiv.ofBijective (Ideal.quotientMap (I := J ^ N) (F N) φ fun a => (H.mem_iff N a).2)
    ⟨Ideal.quotientMap_injective' fun a => (H.mem_iff N a).1, by
      rintro ⟨f⟩; exact (H.dense N f).elim fun a h => ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.eq.2 h⟩⟩
  exact ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk _), fun f a => e.eq_symm_apply.trans Ideal.Quotient.eq⟩

open AdicCompletion in
theorem exists_equiv : ∃ e : R ≃+* AdicCompletion J P, ∀ N f a, Ideal.Quotient.mk _ a = evalₐ J N (e f) ↔ φ a - f ∈ F N := by
  choose q h using H.exists_proj
  let ψ := liftRingHom J q fun {M N} l => RingHom.ext fun f => by
    obtain ⟨a, m⟩ := H.dense N f
    simp [← (h N f a).2 m, ← (h M f a).2 (H.anti l m)]
  have e (N f) : evalₐ J N (ψ f) = q N f := by simp [ψ]
  suffices Function.Bijective ψ from ⟨.ofBijective ψ this, by simp [e, h]⟩
  refine ⟨(injective_iff_map_eq_zero ψ).2 fun f z => H.eq_zero f fun N => ?_, fun x => ?_⟩
  · simpa [← e, z] using h N f 0
  · obtain ⟨a, rfl⟩ := mk_surjective J P x
    obtain ⟨g, m⟩ := H.limit (fun N => φ (a N)) fun M N l => by
      simpa [← map_sub, H.mem_iff, SModEq.sub_mem] using (a.2 l).symm
    exact ⟨g, ext_evalₐ fun N => by rw [e, evalₐ_mk, eq_comm, h, sub_mem_comm_iff]; exact m N⟩

variable [IsNoetherianRing P]

theorem noetherian : IsNoetherianRing R := H.exists_equiv.elim fun e _ => isNoetherianRing_of_ringEquiv _ e.symm

theorem eq_pow (N : ℕ) : F N = J.map φ ^ N := by
  rw [← Ideal.map_pow]
  refine le_antisymm (fun f m => ?_) (Ideal.map_le_iff_le_comap.2 fun a => (H.mem_iff N a).2)
  obtain ⟨e, h⟩ := H.exists_equiv
  have c : e.symm.toRingHom.comp (algebraMap P _) = φ := RingHom.ext fun a => e.symm_apply_eq.2 <|
    AdicCompletion.ext_evalₐ fun N => (AlgHom.commutes ..).trans ((h N _ a).2 (by simp))
  have := Ideal.mem_map_of_mem e.symm.toRingHom (Tube.CompletedPolynomialRing.sub_mem ((h N f 0).2 (by simpa)))
  rw [Ideal.map_map, c] at this
  simpa using this

theorem complete : IsAdicComplete (J.map φ) R where
  haus' f h := H.eq_zero f (by simpa [H.eq_pow, SModEq.zero] using h)
  prec' f h := (H.limit f fun M N l => by simpa [H.eq_pow, SModEq.sub_mem] using (h l).symm).imp fun g m N =>
    SModEq.symm (by simpa [H.eq_pow, SModEq.sub_mem] using m N)

theorem isFrobBasis {p : ℕ} [AddPow P p] [A : AddPow R p] {σ : Type} [Fintype σ] {e : σ → P} (b : IsFrobBasis p e) :
    IsFrobBasis p fun i => φ (e i) := by
  have le (N : ℕ) : ∃ M ≥ N, J ^ M ≤ (J ^ N).map (AddPow.hom P p) := by
    obtain ⟨M, h⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (J := (J ^ N).map (AddPow.hom P p))
      (fun a h => ⟨N * p, pow_mul a .. ▸ Ideal.mem_map_of_mem (AddPow.hom P p) (Ideal.pow_mem_pow h N)⟩) J.fg_of_isNoetherianRing
    exact ⟨max N M, le_max_left .., (Ideal.pow_le_pow_right (le_max_right ..)).trans h⟩
  refine isFrobBasis_iff.2 ⟨fun c z => funext fun i => H.eq_zero _ fun N => ?_, ?_⟩
  · obtain ⟨⟨M, l, h⟩, ⟨D⟩⟩ := And.intro (le N) b.dual
    choose a m using fun i => H.dense M (c i)
    have : φ (∑ i, a i ^ p * e i) - ∑ i, c i ^ p * φ (e i) ∈ F M := by
      simp only [← Ideal.Quotient.eq] at m ⊢
      simp [m]
    rw [z, sub_zero, H.mem_iff] at this
    obtain ⟨n, u, v, E⟩ := Submodule.mem_span_set'.1 (h this)
    have E := congrArg (D.θ i) E
    rw [D.θ_sum, mul_one, map_sum] at E
    refine (Submodule.sub_mem_iff_right _ ((H.mem_iff N _).2 (E ▸ sum_mem fun j _ => ?_))).1 (H.anti l (m i))
    obtain ⟨x, hx, e⟩ := (v j).2
    rw [← e, smul_eq_mul, mul_comm, AddPow.hom_apply, D.θ_mul]
    exact Ideal.mul_mem_right _ _ hx
  · have := H.complete
    have l : (J.map φ).map (AddPow.hom R p) ≤ J.map φ := Ideal.map_le_iff_le_comap.2 fun a h => Ideal.pow_mem_of_mem _ h p A.ne_zero.bot_lt
    have : IsHausdorff ((J.map φ).map (AddPow.hom R p)) R :=
      ⟨fun f h => H.eq_zero f fun N => H.eq_pow N ▸ Ideal.pow_right_mono l N (by simpa [SModEq.zero] using h N)⟩
    refine Tube.CompletedPolynomialRing.exists_sum (I := J.map φ) (AddPow.hom R p) _ fun f => ?_
    obtain ⟨M, -, h⟩ := le 1
    obtain ⟨a, m⟩ := H.dense M f
    obtain ⟨c, rfl⟩ := b.2 a
    have h := Ideal.map_mono (f := φ) h
    rw [Ideal.map_map, show φ.comp (AddPow.hom P p) = (AddPow.hom R p).comp φ by ext; simp, ← Ideal.map_map, Ideal.map_pow, ← H.eq_pow] at h
    exact ⟨fun i => φ (c i), by simpa using h m⟩

end IsCompletion

end RamanujanBound.Formal.Example
