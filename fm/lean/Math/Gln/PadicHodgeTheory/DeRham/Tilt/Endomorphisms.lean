import Gln.PadicHodgeTheory.DeRham.Tilt.FontaineWintenberger

noncomputable section

namespace DeRhamLocal.FixedAux

open Polynomial WittVector Filter Topology

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem q_pos : (0 : ℝ) < 𝐪 := inv_pos.2 (Nat.cast_pos.2 (Fact.out : p.Prime).pos)

theorem q_lt_one : 𝐪 < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)

theorem exists_theta_eq {c : ℂ_[p]} (h : ‖c‖ ≤ 1) : ∃ a, theta p a = c :=
  let ⟨x, hx⟩ := exists_sharp_eq h; ⟨teichmuller p x, hx⟩

theorem sharp_smul (g : PadicAbsoluteGaloisGroup₃ p) (x : Flat p) : sharp p (g • x) = galoisPadicComplex g (sharp p x) := by
  rw [← theta_teichmuller, ← theta_teichmuller, ← theta_map_gal, map_teichmuller]; rfl

theorem smul_root₂ (g : PadicAbsoluteGaloisGroup₃ p) (n : ℕ) (x : Flat p) : g • rt n x = rt n (g • x) := map_root₂ (flatMap g) n x

section
variable {e : Flat p →+* Flat p} (h : e (epsF p) = epsF p)
include h

theorem theta_map_eq_zero {a : Ainf p} (ha : theta p a = 0) : theta p (WittVector.map e a) = 0 := by
  rw [theta_eq_zero_iff, ← associated_xi.dvd_iff_dvd_left] at ha ⊢
  have := map_dvd (WittVector.map e) ha
  simpa only [map_sum, map_pow, map_teichmuller, map_root₂, h] using this

theorem theta_map_congr {a b : Ainf p} (hab : theta p a = theta p b) :
    theta p (WittVector.map e a) = theta p (WittVector.map e b) := by
  rw [← sub_eq_zero, ← map_sub] at hab
  have := theta_map_eq_zero h hab
  rwa [map_sub, map_sub, sub_eq_zero] at this

theorem norm_theta_map_le {a : Ainf p} {n : ℕ} (ha : ‖theta p a‖ ≤ 𝐪 ^ n) :
    ‖theta p (WittVector.map e a)‖ ≤ 𝐪 ^ n := by
  have hq : (0 : ℝ) < 𝐪 ^ n := pow_pos q_pos n
  have hp : ‖(p : ℂ_[p]) ^ n‖ = 𝐪 ^ n := by rw [norm_pow, norm_p_C]
  have hne : (p : ℂ_[p]) ^ n ≠ 0 := by rw [← norm_pos_iff, hp]; exact hq
  obtain ⟨b, hb⟩ := exists_theta_eq (c := theta p a / (p : ℂ_[p]) ^ n)
    (by rw [norm_div, hp]; exact (div_le_one hq).2 ha)
  have : theta p a = theta p ((p : Ainf p) ^ n * b) := by
    rw [map_mul, map_pow, map_natCast, hb, mul_div_cancel₀ _ hne]
  rw [theta_map_congr h this, map_mul, map_pow, map_natCast, map_mul, map_pow, map_natCast, norm_mul, hp]
  exact mul_le_of_le_one_right hq.le (norm_theta_le _)

theorem exists_theta_map_eq_toPadicComplex (z : PadicAlgClIntegers₃ p) :
    ∃ w : PadicAlgClIntegers₃ p, ∀ a, theta p a = toC p z → theta p (WittVector.map e a) = toC p w := by
  obtain ⟨a, ha⟩ := exists_theta_eq (norm_toPadicComplex_le_one z)
  obtain ⟨P, mon, hP⟩ := integralClosure.isIntegral z
  have e1 : (theta p).comp (zW p) = (toC p).comp (algebraMap ℤ_[p] (PadicAlgClIntegers₃ p)) :=
    RingHom.ext fun c => (theta_padicIntToAinf c).trans (toC_algebraMap c).symm
  have e2 : (WittVector.map e).comp (zW p) = zW p := RingHom.ext fun c => map_padicIntToAinf e c
  have h0 : theta p (P.eval₂ (zW p) a) = 0 := by
    rw [hom_eval₂, e1, ha, ← hom_eval₂, hP, map_zero]
  have h1 := theta_map_eq_zero h h0
  rw [hom_eval₂, e2, hom_eval₂, e1, ← eval₂_map] at h1
  have mon' := mon.map (algebraMap ℤ_[p] (PadicAlgClIntegers₃ p))
  rw [(padicAlgInt_splits_of_monic mon').eq_prod_roots_of_monic mon', eval₂_multiset_prod, Multiset.prod_eq_zero_iff,
    Multiset.map_map, Multiset.mem_map] at h1
  obtain ⟨w, -, hw⟩ := h1
  refine ⟨w, fun b hb => (theta_map_congr h (hb.trans ha.symm)).trans ?_⟩
  simpa [sub_eq_zero] using hw

theorem exists_gal_theta : ∃ g : PadicAbsoluteGaloisGroup₃ p, ∀ a, theta p (WittVector.map e a) = galoisPadicComplex g (theta p a) := by
  choose f hf using exists_theta_map_eq_toPadicComplex h
  choose s hs using fun z : PadicAlgClIntegers₃ p => exists_theta_eq (norm_toPadicComplex_le_one z)
  have alg : ∀ c, f (algebraMap ℤ_[p] (PadicAlgClIntegers₃ p) c) = algebraMap ℤ_[p] (PadicAlgClIntegers₃ p) c := fun c => by
    apply toPadicComplex_injective
    rw [← hf _ (zW p c) ((theta_padicIntToAinf c).trans (toC_algebraMap c).symm), map_padicIntToAinf, theta_padicIntToAinf, toC_algebraMap]
  let F : PadicAlgClIntegers₃ p →ₐ[ℤ_[p]] PadicAlgClIntegers₃ p :=
    { toFun := f
      map_one' := by simpa using alg 1
      map_zero' := by simpa using alg 0
      map_mul' := fun x y => toPadicComplex_injective <| by
        rw [map_mul, ← hf _ _ (hs x), ← hf _ _ (hs y), ← hf (x * y) (s x * s y) (by simp [hs]), map_mul,
          map_mul]
      map_add' := fun x y => toPadicComplex_injective <| by
        rw [map_add, ← hf _ _ (hs x), ← hf _ _ (hs y), ← hf (x + y) (s x + s y) (by simp [hs]), map_add,
          map_add]
      commutes' := alg }
  obtain ⟨g, hg⟩ := exists_gal_eq F
  refine ⟨g, fun a => ?_⟩
  have key : ∀ n : ℕ, ‖theta p (WittVector.map e a) - galoisPadicComplex g (theta p a)‖ ≤ 2 * 𝐪 ^ n := fun n => by
    obtain ⟨z, hz⟩ := exists_norm_sub_toPadicComplex_le (norm_theta_le a) (pow_pos (q_pos (p := p)) n)
    have h1 : ‖theta p (WittVector.map e (a - s z))‖ ≤ 𝐪 ^ n :=
      norm_theta_map_le h (by rwa [map_sub, hs])
    have h2 : ‖galoisPadicComplex g (theta p a - toC p z)‖ ≤ 𝐪 ^ n := by rwa [norm_galoisPadicComplex]
    rw [map_sub, map_sub, hf _ _ (hs z)] at h1
    rw [map_sub, galoisPadicComplex_toPadicComplex, hg, norm_sub_rev] at h2
    have := norm_add_le (theta p (WittVector.map e a) - toC p (f z)) (toC p (F z) - galoisPadicComplex g (theta p a))
    rw [show F z = f z from rfl] at h2 this
    rw [sub_add_sub_cancel] at this
    linarith
  have lim : Tendsto (fun n : ℕ => 2 * 𝐪 ^ n) atTop (𝓝 (2 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one q_pos.le q_lt_one).const_mul 2
  have := ge_of_tendsto' lim key
  rwa [mul_zero, norm_le_zero_iff, sub_eq_zero] at this

theorem exists_gal_of_hom : ∃ g ∈ (chi p).ker, ∀ x, g • x = e x := by
  obtain ⟨g, hg⟩ := exists_gal_theta h
  have : ∀ x, g • x = e x := fun x => ext_sharp fun n => by
    rw [← smul_root₂, sharp_smul, ← theta_teichmuller, ← hg, map_teichmuller, map_root₂, theta_teichmuller]
  exact ⟨g, smul_epsFlat_eq_iff.1 ((this _).trans h), this⟩

end

end DeRhamLocal.FixedAux
