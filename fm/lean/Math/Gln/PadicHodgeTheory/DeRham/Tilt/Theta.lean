import Gln.PadicHodgeTheory.DeRham.Cyclotomic.Character
import Gln.PadicHodgeTheory.DeRham.Tilt.ThetaLimit

noncomputable section

namespace DeRhamLocal

open Polynomial WittVector ThetaAux

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

local notation "⟦" x "⟧ₜ" => teichmuller p x

def rt {R : Type} [CommRing R] [Fact (¬ IsUnit (p : R))] (n : ℕ) : PreTilt R p →+* PreTilt R p :=
  (iterateFrobeniusEquiv (PreTilt R p) p n).symm.toRingHom

def flat {R : Type} [CommRing R] [Fact (¬ IsUnit (p : R))] : Perfection R p →* PreTilt R p :=
  Perfection.mapMonoidHom p (Ideal.Quotient.mk (Ideal.span {(p : R)})).toMonoidHom

def tiltMap {R S : Type} [CommRing R] [Fact (¬ IsUnit (p : R))] [CommRing S] [Fact (¬ IsUnit (p : S))]
    (f : ModP R p →+* ModP S p) : PreTilt R p →+* PreTilt S p := Perfection.map p f

section
variable {R S : Type} [CommRing R] [Fact (¬ IsUnit (p : R))] [CommRing S] [Fact (¬ IsUnit (p : S))]
theorem root_pow₂ (n : ℕ) (x : PreTilt R p) : rt n x ^ p ^ n = x :=
  (iterateFrobeniusEquiv (PreTilt R p) p n).apply_symm_apply x
private theorem pow_inj (n : ℕ) {x y : PreTilt R p} (h : x ^ p ^ n = y ^ p ^ n) : x = y :=
  (iterateFrobeniusEquiv (PreTilt R p) p n).injective h
private theorem tilt_ext {x y : PreTilt R p} (h : ∀ n, PreTilt.coeff n x = PreTilt.coeff n y) : x = y :=
  Perfection.ext h
theorem root_succ_pow₃ (n : ℕ) (x : PreTilt R p) : rt (n + 1) x ^ p = rt n x :=
  pow_inj n (by rw [← pow_mul, ← pow_succ', root_pow₂, root_pow₂])
theorem coeff_root₂ (n m : ℕ) (x : PreTilt R p) : PreTilt.coeff m (rt n x) = PreTilt.coeff (m + n) x := by
  conv_rhs => rw [← root_pow₂ n x, map_pow]
  exact (Perfection.coeffMonoidHom_pow_p_pow' (rt n x) m n).symm
theorem coeff_flat (n : ℕ) (y : Perfection R p) : PreTilt.coeff n (flat y) = Ideal.Quotient.mk _ (y.1 n) := rfl
theorem coeff_tiltMap (f : ModP R p →+* ModP S p) (n : ℕ) (x : PreTilt R p) :
    PreTilt.coeff n (tiltMap f x) = f (PreTilt.coeff n x) := rfl
theorem map_root₂ (e : PreTilt R p →+* PreTilt S p) (n : ℕ) (x : PreTilt R p) : e (rt n x) = rt n (e x) :=
  pow_inj n (by rw [← map_pow, root_pow₂, root_pow₂])
theorem exists_eq_teichmuller_add (a : WittVector p (PreTilt R p)) :
    ∃ b, a = teichmuller p (a.coeff 0) + p * b ∧ ∀ n, b.coeff n = rt 1 (a.coeff (n + 1)) := by
  refine ⟨WittVector.mk p fun n => rt 1 (a.coeff (n + 1)), ?_, fun _ => rfl⟩
  ext n : 1
  rw [mul_comm, coeff_add_of_disjoint]
  · cases n with
    | zero => rw [mul_charP_coeff_zero, teichmuller_coeff_zero, add_zero]
    | succ n =>
      rw [mul_charP_coeff_succ, teichmuller_coeff_pos _ _ _ n.succ_pos, zero_add]
      simpa using (root_pow₂ 1 (a.coeff (n + 1))).symm
  · rintro (_ | n)
    · exact .inr (mul_charP_coeff_zero _)
    · exact .inl (teichmuller_coeff_pos _ _ _ n.succ_pos)
end

private theorem coeff_flatMap (g : PadicAbsoluteGaloisGroup₃ p) {x : Flat p} {n : ℕ} {a : PadicAlgClIntegers₃ p}
    (h : PreTilt.coeff n x = Ideal.Quotient.mk _ a) :
    PreTilt.coeff n (flatMap g x) = Ideal.Quotient.mk _ (g • a) :=
  congrArg (modMap p (MulSemiringAction.toRingHom (PadicAbsoluteGaloisGroup₃ p) (PadicAlgClIntegers₃ p) g)) h

private theorem exists_coeff (x : Flat p) (n : ℕ) : ∃ a : PadicAlgClIntegers₃ p, PreTilt.coeff n x = Ideal.Quotient.mk _ a :=
  (Ideal.Quotient.mk_surjective _).imp fun _ => Eq.symm

instance : MulSemiringAction (PadicAbsoluteGaloisGroup₃ p) (Flat p) where
  smul g x := flatMap g x
  one_smul x := tilt_ext fun n => by
    obtain ⟨a, ha⟩ := exists_coeff x n
    exact (coeff_flatMap 1 ha).trans (by rw [one_smul, ha])
  mul_smul g g' x := tilt_ext fun n => by
    obtain ⟨a, ha⟩ := exists_coeff x n
    exact (coeff_flatMap (g * g') ha).trans (by
      rw [mul_smul]; exact (coeff_flatMap g (coeff_flatMap g' ha)).symm)
  smul_zero g := map_zero (flatMap g)
  smul_add g := map_add (flatMap g)
  smul_one g := map_one (flatMap g)
  smul_mul g := map_mul (flatMap g)

theorem smul_flat_def (g : PadicAbsoluteGaloisGroup₃ p) (x : Flat p) : g • x = flatMap g x := rfl

variable (p) in
theorem exists_theta : ∃ θ : Ainf p →+* ℂ_[p], (∀ a, ‖θ a‖ ≤ 1) ∧ RingHom.ker θ = kerTheta p ∧
    ∀ (x : Flat p) (n : ℕ) (a : PadicAlgClIntegers₃ p), PreTilt.coeff n x = Ideal.Quotient.mk _ a →
      ‖θ ⟦x⟧ₜ - toC p a ^ p ^ n‖ ≤ 𝐪 ^ (n + 1) := by
  obtain ⟨θ, h⟩ := exists_hom (p := p)
  refine ⟨θ, fun a => (h a).norm_le, ?_, fun x n a ha => ?_⟩
  · ext w
    rw [RingHom.mem_ker, ← isVal_zero_iff]
    exact ⟨fun e => e ▸ h w, (h w).unique⟩
  · rw [← map_pow]
    exact h _ n _ (thetaMod_teichmuller n x a ha)

variable (p) in
def theta : Ainf p →+* ℂ_[p] := (exists_theta p).choose
theorem norm_theta_le (a : Ainf p) : ‖theta p a‖ ≤ 1 := (exists_theta p).choose_spec.1 a
theorem ker_theta : RingHom.ker (theta p) = kerTheta p := (exists_theta p).choose_spec.2.1

variable (p) in
def sharp : Flat p →* ℂ_[p] := (theta p).toMonoidHom.comp (teichmuller p)
theorem theta_teichmuller (x : Flat p) : theta p ⟦x⟧ₜ = sharp p x := rfl
theorem norm_sharp_sub {x : Flat p} {n : ℕ} {a : PadicAlgClIntegers₃ p} (h : PreTilt.coeff n x = Ideal.Quotient.mk _ a) :
    ‖sharp p x - toC p a ^ p ^ n‖ ≤ 𝐪 ^ (n + 1) := (exists_theta p).choose_spec.2.2 x n a h

theorem sharp_root_flat (y : Perfection (PadicAlgClIntegers₃ p) p) (n : ℕ) : sharp p (rt n (flat y)) = toC p (y.1 n) :=
  eq_of_near fun m => by
    have h := norm_sharp_sub ((coeff_root₂ n m (flat y)).trans (coeff_flat _ y))
    have e : y.1 (n + m) ^ p ^ m = y.1 n := Perfection.coeffMonoidHom_pow_p_pow' y n m
    rwa [← map_pow, add_comm m n, e] at h
theorem exists_sharp_eq {c : ℂ_[p]} (h : ‖c‖ ≤ 1) : ∃ x, sharp p x = c := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  choose r hr using fun z : ℂ_[p] => IsAlgClosed.exists_pow_nat_eq z hp
  have h1 : ∀ n, r^[n + 1] c ^ p = r^[n] c := fun n => by rw [Function.iterate_succ_apply', hr]
  have h2 : ∀ n, r^[n] c ^ p ^ n = c := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_mul, h1, ih]
  have h3 : ∀ n, ‖r^[n] c‖ ≤ 1 := fun n => by
    rw [← h2 n, norm_pow] at h
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) (pow_pos hp n).ne').1 h
  choose a ha using fun n => exists_norm_sub_toPadicComplex_le (h3 n) (pow_pos (q_pos (p := p)) (n + 1))
  have ha' : ∀ n, ‖r^[n] c - toC p (a n)‖ ≤ 𝐪 := fun n =>
    (ha n).trans ((q_pow_le (by omega)).trans (pow_one _).le)
  let x : Flat p := ⟨fun n => Ideal.Quotient.mk _ (a n), fun n => by
    rw [← map_pow, mk_eq_iff, map_pow]
    have := norm_pow_sub_pow (h3 _) (norm_toPadicComplex_le_one _) (ha' (n + 1)) p
    rw [h1, norm_sub_rev] at this
    exact norm_sub_trans this (ha' n)⟩
  refine ⟨x, eq_of_near fun n => ?_⟩
  have := norm_pow_sub_pow (h3 _) (norm_toPadicComplex_le_one _) (ha n) (p ^ n)
  rw [h2] at this
  exact norm_sub_trans' (norm_sharp_sub (x := x) (a := a n) rfl) this
theorem ext_sharp {x y : Flat p} (h : ∀ n, sharp p (rt n x) = sharp p (rt n y)) : x = y :=
  tilt_ext fun n => by
    obtain ⟨a, ha⟩ := exists_coeff x n
    obtain ⟨b, hb⟩ := exists_coeff y n
    have h1 := norm_sharp_sub ((coeff_root₂ n 0 x).trans (by rw [zero_add, ha]))
    have h2 := norm_sharp_sub ((coeff_root₂ n 0 y).trans (by rw [zero_add, hb]))
    rw [pow_zero, pow_one, zero_add, pow_one] at h1 h2
    rw [h n, norm_sub_rev] at h1
    rw [ha, hb, mk_eq_iff]
    exact norm_sub_trans h1 h2
theorem theta_padicIntToAinf (c : ℤ_[p]) : theta p (zW p c) = algebraMap ℚ_[p] ℂ_[p] c := by
  rw [← toC_algebraMap]
  refine hom_ext (f := (theta p).comp (zW p)) (g := (toC p).comp (algebraMap ℤ_[p] (PadicAlgClIntegers₃ p)))
    (fun a => norm_theta_le _) (fun a => norm_toPadicComplex_le_one _) (fun a => ?_) c
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.1 (PadicInt.appr_spec 1 a)
  exact ⟨a.appr 1, b, by rw [pow_one] at hb; rw [← hb]; ring, by rw [map_natCast, map_natCast]⟩
theorem theta_map_gal (g : PadicAbsoluteGaloisGroup₃ p) (a : Ainf p) : theta p (WittVector.map (flatMap g) a) = galoisPadicComplex g (theta p a) := by
  refine hom_ext (f := (theta p).comp (WittVector.map (flatMap g))) (g := (galoisPadicComplex g).comp (theta p))
    (fun a => norm_theta_le _) (fun a => (norm_galoisPadicComplex g _).trans_le (norm_theta_le a)) (fun a => ?_) a
  obtain ⟨b, hb, -⟩ := exists_eq_teichmuller_add a
  refine ⟨_, b, hb, eq_of_near fun n => ?_⟩
  obtain ⟨z, hz⟩ := exists_coeff (a.coeff 0) n
  have h := norm_sharp_sub hz
  rw [← norm_galoisPadicComplex g, map_sub, map_pow, galoisPadicComplex_toPadicComplex] at h
  rw [RingHom.comp_apply, RingHom.comp_apply, map_teichmuller]
  exact norm_sub_trans' (norm_sharp_sub (coeff_flatMap g hz)) h
theorem map_padicIntToAinf (e : Flat p →+* Flat p) (c : ℤ_[p]) : WittVector.map e (zW p c) = zW p c := by
  ext n : 1
  exact RingHom.congr_fun (RingHom.ext_zmod (e.comp (ZMod.castHom (dvd_refl p) (Flat p)))
    (ZMod.castHom (dvd_refl p) (Flat p))) _
theorem frobenius_padicIntToAinf (c : ℤ_[p]) : frobenius (zW p c) = zW p c := by
  rw [frobenius_eq_map_frobenius, map_padicIntToAinf]

def nrm (x : Flat p) : ℝ := ‖sharp p x‖

variable (p) in
def epsF : Flat p := flat (eps p)

variable (p) in
def pF : Flat p := flat (pRoots p)

variable (p) in
def omega : Ainf p := teichmuller p (pF p) - p

end DeRhamLocal
