import Gln.PadicHodgeTheory.DeRham.LocalToGlobal.Statement
import Gln.PadicHodgeTheory.DeRham.LocalIdentity.Gluing

noncomputable section

namespace GlobalDeRham.Main

open DeRhamLocal WittVector Finset Filter

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

def Near (n : ℕ) (x : ℤ_[p]ˣ) : Prop := ‖((x : ℤ_[p]) : ℚ_[p]) - 1‖ ≤ 𝐪 ^ n

theorem near_iff {n : ℕ} {x : ℤ_[p]ˣ} : Near n x ↔ (p : ℤ_[p]) ^ n ∣ (x : ℤ_[p]) - 1 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, Near, PadicInt.norm_def]
  simp

theorem near_chi {n : ℕ} {g : PadicAbsoluteGaloisGroup₃ p} : Near n (chi p g) ↔ ‖cyclotomicCharSubOne g‖ ≤ 𝐪 ^ n := by
  simp [Near, cyclotomicCharSubOne]

theorem zmod_eq_iff {n : ℕ} {x y : ℤ_[p]} :
    PadicInt.toZModPow n x = PadicInt.toZModPow n y ↔ (p : ℤ_[p]) ^ n ∣ x - y := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]

theorem Near.mono {n N : ℕ} {x : ℤ_[p]ˣ} (h : Near N x) (le : n ≤ N) : Near n x :=
  near_iff.2 ((pow_dvd_pow _ le).trans (near_iff.1 h))

theorem near_iff_zmod {n : ℕ} {x : ℤ_[p]ˣ} : Near n x ↔ PadicInt.toZModPow n (x : ℤ_[p]) = 1 := by
  rw [near_iff, ← zmod_eq_iff, map_one]

theorem near_congr {n N : ℕ} {x y : ℤ_[p]ˣ}
    (h : PadicInt.toZModPow N (x : ℤ_[p]) = PadicInt.toZModPow N (y : ℤ_[p])) (le : n ≤ N) : Near n x ↔ Near n y := by
  rw [near_iff_zmod, near_iff_zmod, zmod_eq_iff.2 ((pow_dvd_pow _ le).trans (zmod_eq_iff.1 h))]

theorem near_inv_mul {N : ℕ} {x y : ℤ_[p]ˣ}
    (h : PadicInt.toZModPow N (x : ℤ_[p]) = PadicInt.toZModPow N (y : ℤ_[p])) : Near N (x⁻¹ * y) := by
  rw [near_iff_zmod, Units.val_mul, map_mul, ← h, ← map_mul, Units.inv_mul, map_one]

theorem galoisAinf_mul (g h : PadicAbsoluteGaloisGroup₃ p) (a : Ainf p) : galoisAinf (g * h) a = galoisAinf g (galoisAinf h a) := by
  ext n
  simp only [galoisAinf, map_coeff, ← smul_flat_def, mul_smul]

theorem galoisAinf_padicIntToAinf (g : PadicAbsoluteGaloisGroup₃ p) (c : ℤ_[p]) : galoisAinf g (zW p c) = zW p c := map_padicIntToAinf _ c

theorem pow_mem_modulus (K : ℕ) : (p : Ainf p) ^ K ∈ modulus p K := Ideal.subset_span (by simp)

theorem galoisAinf_mem_modulus {K : ℕ} (g : PadicAbsoluteGaloisGroup₃ p) {a : Ainf p} (h : a ∈ modulus p K) : galoisAinf g a ∈ modulus p K := by
  have : modulus p K ≤ (modulus p K).comap (galoisAinf g) := by
    refine Ideal.span_le.2 ?_
    rintro _ (rfl | rfl)
    · simpa using pow_mem_modulus K
    · obtain ⟨c, hc⟩ : pF p ∣ g • pF p := flat_dvd_iff.2 (nrm_smul ..).le
      change WittVector.map (flatMap g) (teichmuller p (pF p)) ∈ modulus p K
      rw [map_teichmuller, ← smul_flat_def, hc, map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
  exact this h

theorem isSmall_zero : IsSmall (0 : Ainf p) := fun n => by simp

theorem isSmall_galoisAinf (g : PadicAbsoluteGaloisGroup₃ p) {a : Ainf p} (h : IsSmall a) : IsSmall (galoisAinf g a) :=
  isSmall_iff.2 fun n => by
    rw [galoisAinf, map_coeff, ← smul_flat_def, nrm_smul]
    exact isSmall_iff.1 h n

theorem isSmall_mul {a b c : Type} [Fintype b] {X : Matrix a b (Ainf p)} (h : ∀ e e', IsSmall (X e e'))
    (Y : Matrix b c (Ainf p)) (e e') : IsSmall ((X * Y) e e') := by
  rw [Matrix.mul_apply]
  exact Finset.sum_induction _ _ (fun _ _ => IsSmall.add) isSmall_zero fun x _ => by
    rw [mul_comm]; exact (h e x).mul_left _

theorem zW_sub_mem_modulus_of_toZModPow_eq {K : ℕ} {c c' : ℤ_[p]} (h : PadicInt.toZModPow K c = PadicInt.toZModPow K c') :
    zW p c - zW p c' ∈ modulus p K := by
  obtain ⟨y, hy⟩ := zmod_eq_iff.1 h
  rw [← map_sub, hy, map_mul, map_pow, map_natCast]
  exact Ideal.mul_mem_right _ _ (pow_mem_modulus K)

theorem val_sub_padicIntToAinf_mem_modulus (K : ℕ) (c : ℤ_[p]) : ((PadicInt.toZModPow K c).val : Ainf p) - zW p c ∈ modulus p K := by
  rw [← map_natCast (zW p)]
  exact zW_sub_mem_modulus_of_toZModPow_eq (by rw [map_natCast, ZMod.natCast_zmod_val])

def MatrixCongruentModulus {a b : Type} (K : ℕ) (X Y : Matrix a b (Ainf p)) : Prop := ∀ e e', X e e' - Y e e' ∈ modulus p K

section
variable {a b c : Type} {K : ℕ} {X Y Z : Matrix a b (Ainf p)}

theorem cg_iff : MatrixCongruentModulus K X Y ↔ X.map (Ideal.Quotient.mk (modulus p K)) = Y.map (Ideal.Quotient.mk (modulus p K)) := by
  simp only [MatrixCongruentModulus, ← Matrix.ext_iff, Matrix.map_apply, Ideal.Quotient.eq]

theorem MatrixCongruentModulus.rfl : MatrixCongruentModulus K X X := cg_iff.2 (Eq.refl _)

theorem MatrixCongruentModulus.symm (h : MatrixCongruentModulus K X Y) : MatrixCongruentModulus K Y X := cg_iff.2 (cg_iff.1 h).symm

theorem MatrixCongruentModulus.trans (h : MatrixCongruentModulus K X Y) (h' : MatrixCongruentModulus K Y Z) : MatrixCongruentModulus K X Z := cg_iff.2 ((cg_iff.1 h).trans (cg_iff.1 h'))

theorem MatrixCongruentModulus.mul [Fintype b] {X' Y' : Matrix b c (Ainf p)} (h : MatrixCongruentModulus K X Y) (h' : MatrixCongruentModulus K X' Y') : MatrixCongruentModulus K (X * X') (Y * Y') :=
  cg_iff.2 (by rw [Matrix.map_mul, Matrix.map_mul, cg_iff.1 h, cg_iff.1 h'])

theorem MatrixCongruentModulus.map_galoisAinf (h : MatrixCongruentModulus K X Y) (g : PadicAbsoluteGaloisGroup₃ p) : MatrixCongruentModulus K (X.map (galoisAinf g)) (Y.map (galoisAinf g)) := fun e e' => by
  simpa using galoisAinf_mem_modulus g (h e e')

end

variable {d : Type} [Fintype d] [DecidableEq d]

omit [Fintype d] [DecidableEq d] in
theorem map_padicIntToAinf_map_galoisAinf (g : PadicAbsoluteGaloisGroup₃ p) (M : Matrix d d ℤ_[p]) : (M.map (zW p)).map (galoisAinf g) = M.map (zW p) := by
  ext1 e e'
  exact galoisAinf_padicIntToAinf ..

theorem twistedActionAinf_mul (ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]) (g h : PadicAbsoluteGaloisGroup₃ p) (Ψ : Matrix d d (Ainf p)) :
    twistedActionAinf ρ (g * h) Ψ = twistedActionAinf ρ g (twistedActionAinf ρ h Ψ) := by
  have : Ψ.map (galoisAinf (g * h)) = (Ψ.map (galoisAinf h)).map (galoisAinf g) := by
    ext1 e e'
    exact galoisAinf_mul ..
  simp only [twistedActionAinf, mul_inv_rev, map_mul, Matrix.map_mul, map_padicIntToAinf_map_galoisAinf, this, Matrix.mul_assoc]

theorem twistedActionAinf_congr {ρ : PadicAbsoluteGaloisGroup₃ p →* Matrix d d ℤ_[p]} {K N : ℕ} {Ψ : Matrix d d (Ainf p)}
    (inv : ∀ g, Near N (chi p g) → MatrixCongruentModulus K (twistedActionAinf ρ g Ψ) Ψ) {g g' : PadicAbsoluteGaloisGroup₃ p}
    (h : PadicInt.toZModPow N (chi p g : ℤ_[p]) = PadicInt.toZModPow N (chi p g' : ℤ_[p])) :
    MatrixCongruentModulus K (twistedActionAinf ρ g' Ψ) (twistedActionAinf ρ g Ψ) := by
  have := ((inv (g⁻¹ * g') (by simpa using near_inv_mul h)).map_galoisAinf g).mul (MatrixCongruentModulus.rfl (X := (ρ g⁻¹).map (zW p)))
  rwa [← twistedActionAinf, ← twistedActionAinf, ← twistedActionAinf_mul, mul_inv_cancel_left] at this

theorem galoisAinf_sub_mem_modulus {K N : ℕ} {s : Ainf p} (inv : ∀ g, Near N (chi p g) → galoisAinf g s - s ∈ modulus p K) {g g' : PadicAbsoluteGaloisGroup₃ p}
    (h : PadicInt.toZModPow N (chi p g : ℤ_[p]) = PadicInt.toZModPow N (chi p g' : ℤ_[p])) :
    galoisAinf g' s - galoisAinf g s ∈ modulus p K := by
  have := galoisAinf_mem_modulus g (inv (g⁻¹ * g') (by simpa using near_inv_mul h))
  rwa [map_sub, ← galoisAinf_mul, mul_inv_cancel_left] at this

variable {Γ : Type} [Group Γ] (χ : Γ →* ℤ_[p]ˣ) (res : PadicAbsoluteGaloisGroup₃ p →* Γ) (σ : Γ →* Matrix d d ℤ_[p])

structure Pack (ι : Type) (K : ℕ) where
  Ψ : Γ → ι → Matrix d d (Ainf p)
  s : Γ → ι → Ainf p
  h : ι → Matrix (Option d) d (Ainf p)
  R : ι → Matrix (Option d) d (Ainf p)
  S : Set (Ainf p)
  small_Ψ : ∀ γ a e e', IsSmall (Ψ γ a e e')
  small_s : ∀ γ a, IsSmall (s γ a)
  small_h : ∀ a e e', IsSmall (h a e e')
  small_R : ∀ a e e', IsSmall (R a e e')
  level : ∀ γ ν, Near (3 * K) (χ ν) → (σ ν).map (PadicInt.toZModPow K) = 1 → ∀ a,
    MatrixCongruentModulus K (Ψ (γ * ν) a) (Ψ γ a) ∧ s (γ * ν) a - s γ a ∈ modulus p K
  moves : ∀ g γ a, MatrixCongruentModulus K (Ψ (res g * γ) a) ((Ψ γ a).map (galoisAinf g)) ∧ s (res g * γ) a - galoisAinf g (s γ a) ∈ modulus p K
  finite : S.Finite
  near_int : ∀ a ∈ S, ∃ c : ℤ, IsSmall (a - (c : Ainf p))

instance (ι : Type) (K : ℕ) : Nonempty (Pack χ res σ ι K) :=
  ⟨{ Ψ := 0, s := 0, h := 0, R := 0, S := ∅
     small_Ψ := fun _ _ _ _ => isSmall_zero
     small_s := fun _ _ => isSmall_zero
     small_h := fun _ _ _ => isSmall_zero
     small_R := fun _ _ _ => isSmall_zero
     level := fun _ _ _ _ _ => ⟨MatrixCongruentModulus.rfl, by simp⟩
     moves := fun _ _ _ => ⟨fun _ _ => by simp, by simp⟩
     finite := Set.finite_empty
     near_int := by simp }⟩

structure IsTarget (K c j₀ t : ℕ) (A A' : Matrix (Option d) d (Ainf p)) (x : Fin 5 → Ainf p) (ω : d → ℤ) (j : ℕ) :
    Prop where
  thin : teichmuller p (rt j₀ (pF p)) - x 0 * x 1 ∈ modulus p K
  thin' : teichmuller p (rt j₀ (pF p)) - x 2 * x 3 ∈ modulus p K
  rows : ∀ e e', A (some e) e' - (p : Ainf p) ^ (K - c) * x 0 * (1 : Matrix d d (Ainf p)) e e' ∈ modulus p K ∧
    A' (some e) e' - (p : Ainf p) ^ (K - c) * x 0 * (1 : Matrix d d (Ainf p)) e e' ∈ modulus p K
  kills : ∀ e, (p : Ainf p) ^ c * (A none e - A' none e) ∈ modulus p K
  small : IsSmall (x 4 - (p : Ainf p) ^ j)
  le : j + t ≤ K
  range : ∑ e, (A none e - A' none e) * (ω e : Ainf p) - x 2 * x 4 ∈ modulus p K

variable {χ res σ} {ι : Type} [Fintype ι] {K : ℕ}

def Pack.A (Z : Pack χ res σ ι K) (γ : Γ) : Matrix (Option d) d (Ainf p) :=
  (∑ a, Z.h a * Z.Ψ γ a) * (σ γ⁻¹).map (zW p)

def Pack.A' (Z : Pack χ res σ ι K) (γ : Γ) : Matrix (Option d) d (Ainf p) := ∑ a, Z.s γ a • Z.R a

structure Pack.Obeys (Z : Pack χ res σ ι K) (n i c j₀ t m₀ : ℕ) : Prop where
  source : ∀ γ, Near (n + i) (χ γ) → MatrixCongruentModulus K (Z.A γ) (Z.A' γ)
  target : ∀ γ, Near n (χ γ) → ¬ Near (n + m₀) (χ γ) → ∃ (x : Fin 5 → Ainf p) (ω : d → ℤ) (j : ℕ),
    (∀ l, x l ∈ Z.S) ∧ IsTarget K c j₀ t (Z.A γ) (Z.A' γ) x ω j

theorem exists_rep (N : ℕ) : ∃ rep : ZMod (p ^ N) → PadicAbsoluteGaloisGroup₃ p, ∀ x : ℤ_[p]ˣ,
    PadicInt.toZModPow N (chi p (rep (PadicInt.toZModPow N (x : ℤ_[p]))) : ℤ_[p]) = PadicInt.toZModPow N (x : ℤ_[p]) :=
  ⟨Function.invFun fun g => PadicInt.toZModPow N (chi p g : ℤ_[p]), fun x =>
    Function.invFun_eq (f := fun g => PadicInt.toZModPow N (chi p g : ℤ_[p]))
      ((chi_surjective x).imp fun _ h => by simp only [h])⟩

theorem exists_pack (hres : ∀ g, χ (res g) = chi p g) {P n i c j₀ t m₀ : ℕ} (le : n + i ≤ K) (le' : m₀ ≤ i)
    (Ψ : ℕ → Matrix d d (Ainf p)) (s : ℕ → Ainf p) (h R : ℕ → Matrix (Option d) d (Ainf p))
    (small : ∀ a, (∀ e e', IsSmall (Ψ a e e')) ∧ IsSmall (s a) ∧ ∀ e e', IsSmall (h a e e') ∧ IsSmall (R a e e'))
    (inv : ∀ g, ‖cyclotomicCharSubOne g‖ ≤ 𝐪 ^ (3 * K) → ∀ a,
      (∀ e e', (twistedActionAinf (σ.comp res) g (Ψ a) - Ψ a) e e' ∈ modulus p K) ∧ galoisAinf g (s a) - s a ∈ modulus p K)
    (law : ∀ g, ‖cyclotomicCharSubOne g‖ ≤ 𝐪 ^ n → ∀ A A' : Matrix (Option d) d (Ainf p),
      A = ∑ a ∈ range (P + 1), h a * twistedActionAinf (σ.comp res) g (Ψ a) → A' = ∑ a ∈ range (P + 1), galoisAinf g (s a) • R a →
      (∃ u, IsThin K j₀ u ∧ ∀ e e',
        A (some e) e' - (p : Ainf p) ^ (K - c) * u * (1 : Matrix d d (Ainf p)) e e' ∈ modulus p K ∧
        A' (some e) e' - (p : Ainf p) ^ (K - c) * u * (1 : Matrix d d (Ainf p)) e e' ∈ modulus p K) ∧
      (‖cyclotomicCharSubOne g‖ ≤ 𝐪 ^ (n + i) → ∀ e, A none e - A' none e ∈ modulus p K) ∧
      (∀ e, (p : Ainf p) ^ c * (A none e - A' none e) ∈ modulus p K) ∧
      (¬ ‖cyclotomicCharSubOne g‖ ≤ 𝐪 ^ (n + m₀) → ∃ (ω : d → ℤ) (u f : Ainf p) (j : ℕ), IsThin K j₀ u ∧
        IsSmall (f - (p : Ainf p) ^ j) ∧ j + t ≤ K ∧
        ∑ e, (A none e - A' none e) * (ω e : Ainf p) - u * f ∈ modulus p K)) :
    ∃ Z : Pack χ res σ (Fin (P + 1)) K, Z.Obeys n i c j₀ t m₀ := by
  obtain ⟨rep, hrep⟩ := exists_rep (p := p) (3 * K)
  simp only [← near_chi] at inv law
  have key (g : PadicAbsoluteGaloisGroup₃ p) : ∃ x : Fin 5 → Ainf p, (∀ l, ∃ c : ℤ, IsSmall (x l - (c : Ainf p))) ∧ (Near n (chi p g) →
      ¬ Near (n + m₀) (chi p g) → ∃ ω j, IsTarget K c j₀ t (∑ a ∈ range (P + 1), h a * twistedActionAinf (σ.comp res) g (Ψ a))
        (∑ a ∈ range (P + 1), galoisAinf g (s a) • R a) x ω j) := by
    by_cases hg : Near n (chi p g) ∧ ¬ Near (n + m₀) (chi p g)
    · obtain ⟨⟨u, ⟨su, z, sz, thin⟩, rows⟩, -, kills, last⟩ := law g hg.1 _ _ rfl rfl
      obtain ⟨ω, u', f, j, ⟨su', z', sz', thin'⟩, sf, le, range⟩ := last hg.2
      refine ⟨![u, z, u', z', f], fun l => ?_, fun _ _ => ⟨ω, j, thin, thin', rows, kills, sf, le, range⟩⟩
      fin_cases l
      exacts [⟨0, by simpa using su⟩, ⟨0, by simpa using sz⟩, ⟨0, by simpa using su'⟩, ⟨0, by simpa using sz'⟩,
        ⟨p ^ j, by simpa using sf⟩]
    · exact ⟨0, fun _ => ⟨0, by simpa using isSmall_zero⟩, fun a b => (hg ⟨a, b⟩).elim⟩
  choose x hx tx using key
  let g (γ : Γ) : PadicAbsoluteGaloisGroup₃ p := rep (PadicInt.toZModPow (3 * K) (χ γ : ℤ_[p]))
  have hg (γ : Γ) : PadicInt.toZModPow (3 * K) (chi p (g γ) : ℤ_[p]) = PadicInt.toZModPow (3 * K) (χ γ : ℤ_[p]) :=
    hrep _
  let Z : Pack χ res σ (Fin (P + 1)) K :=
    { Ψ := fun γ a => twistedActionAinf (σ.comp res) (g γ) (Ψ a) * (σ γ).map (zW p)
      s := fun γ a => galoisAinf (g γ) (s a)
      h := fun a => h a
      R := fun a => R a
      S := Set.range fun y : ZMod (p ^ (3 * K)) × Fin 5 => x (rep y.1) y.2
      small_Ψ := fun γ a => isSmall_mul (isSmall_mul (fun e e' => isSmall_galoisAinf _ ((small a).1 e e')) _) _
      small_s := fun γ a => isSmall_galoisAinf _ (small a).2.1
      small_h := fun a e e' => ((small a).2.2 e e').1
      small_R := fun a e e' => ((small a).2.2 e e').2
      level := fun γ ν near one a => by
        have e : g (γ * ν) = g γ := by
          simp only [g, map_mul, Units.val_mul, near_iff_zmod.1 near, mul_one]
        rw [e]
        refine ⟨MatrixCongruentModulus.rfl.mul fun e e' => zW_sub_mem_modulus_of_toZModPow_eq ?_, by simp⟩
        have : (σ (γ * ν)).map (PadicInt.toZModPow K) = (σ γ).map (PadicInt.toZModPow K) := by
          rw [map_mul, Matrix.map_mul, one, Matrix.mul_one]
        exact congrFun₂ this e e'
      moves := fun g₀ γ a => by
        have e : PadicInt.toZModPow (3 * K) (chi p (g₀ * g γ) : ℤ_[p]) =
            PadicInt.toZModPow (3 * K) (chi p (g (res g₀ * γ)) : ℤ_[p]) := by
          simp only [hg, map_mul, Units.val_mul, hres]
        refine ⟨?_, by simpa only [galoisAinf_mul] using galoisAinf_sub_mem_modulus (fun g h => (inv g h a).2) e⟩
        refine ((twistedActionAinf_congr (fun g h => (inv g h a).1) e).mul MatrixCongruentModulus.rfl).trans ?_
        rw [twistedActionAinf_mul, twistedActionAinf, Matrix.map_mul, map_padicIntToAinf_map_galoisAinf, Matrix.mul_assoc, ← Matrix.map_mul, MonoidHom.comp_apply,
          ← map_mul, map_inv, inv_mul_cancel_left]
        exact MatrixCongruentModulus.rfl
      finite := Set.finite_range _
      near_int := by rintro _ ⟨y, rfl⟩; exact hx _ _ }
  have eA (γ : Γ) : Z.A γ = ∑ a ∈ range (P + 1), h a * twistedActionAinf (σ.comp res) (g γ) (Ψ a) := by
    rw [Pack.A, Matrix.sum_mul, Finset.sum_range]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Z, Matrix.mul_assoc]
    rw [← Matrix.map_mul, ← map_mul, mul_inv_cancel, map_one, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  have eA' (γ : Γ) : Z.A' γ = ∑ a ∈ range (P + 1), galoisAinf (g γ) (s a) • R a := by
    rw [Pack.A', Finset.sum_range]
  refine ⟨Z, fun γ near => ?_, fun γ near far => ?_⟩
  · have near' := (near_congr (hg γ) (show n + i ≤ 3 * K by omega)).2 near
    obtain ⟨⟨u, -, rows⟩, last, -⟩ := law (g γ) (near'.mono (by omega)) _ _ (eA γ) (eA' γ)
    rintro (_ | e) e'
    · exact last near' e'
    · simpa using sub_mem (rows e e').1 (rows e e').2
  · obtain ⟨ω, j, ht⟩ := tx (g γ) ((near_congr (hg γ) (by omega)).2 near)
      (mt (near_congr (hg γ) (by omega)).1 far)
    exact ⟨x (g γ), ω, j, fun l => ⟨(_, l), rfl⟩, by rwa [eA, eA']⟩

theorem eventually_choice {β : ℕ → Type} [∀ k, Nonempty (β k)] {q : ∀ k, β k → Prop} {l : Filter ℕ}
    (h : ∀ᶠ k in l, ∃ x, q k x) : ∃ f : ∀ k, β k, ∀ᶠ k in l, q k (f k) :=
  ⟨fun k => Classical.epsilon (q k), h.mono fun _ h => Classical.epsilon_spec h⟩

theorem exists_packs (loc : Loc p) (hres : ∀ g, χ (res g) = chi p g) (cont : Continuous (σ.comp res))
    (not : ¬ IsAdmissible (σ.comp res)) (C m₀ : ℕ) {m : ℕ} (pos : 0 < m) :
    ∃ (P Q : ℕ) (ε : ℝ) (n : ℕ → ℕ) (Z : ∀ k, Pack χ res σ (Fin (P + 1)) (m * k)), C < Q ∧ 0 < ε ∧ ε * Q < 1 ∧
      ∀ i κ : ℕ → ℕ, (∀ k, i k = ⌊ε * (m * k : ℕ)⌋₊) → (∀ k, κ k = ⌈((m * k : ℕ) : ℝ) ^ (1 / 3 : ℝ)⌉₊) →
      ∀ᶠ k in atTop, 1 ≤ n k ∧ m₀ ≤ i k ∧ n k + i k ≤ m * k ∧
        (Z k).Obeys (n k) (i k) (Q * i k) (i k + κ k) ((C + 1) * i k) m₀ := by
  obtain ⟨P, Q, ε, K₀, lt, εpos, εlt, h⟩ := loc d _ cont not C m₀
  have top : Tendsto (fun k : ℕ => m * k) atTop atTop := tendsto_id.const_mul_atTop' pos
  have : ∀ᶠ k : ℕ in atTop, ∃ y : ℕ × Pack χ res σ (Fin (P + 1)) (m * k), ∀ i κ : ℕ, i = ⌊ε * (m * k : ℕ)⌋₊ →
      κ = ⌈((m * k : ℕ) : ℝ) ^ (1 / 3 : ℝ)⌉₊ → 1 ≤ y.1 ∧ m₀ ≤ i ∧ y.1 + i ≤ m * k ∧
        y.2.Obeys y.1 i (Q * i) (i + κ) ((C + 1) * i) m₀ := by
    filter_upwards [top.eventually_ge_atTop K₀, (tendsto_nat_floor_atTop.comp
      ((tendsto_natCast_atTop_atTop.comp top).const_mul_atTop εpos)).eventually_ge_atTop m₀] with k le le'
    obtain ⟨n, Ψ, s, h, R, one, le'', small, inv, law⟩ := h (m * k) _ _ le rfl rfl
    obtain ⟨Z, hZ⟩ := exists_pack hres le'' le' Ψ s h R small inv law
    refine ⟨(n, Z), ?_⟩
    rintro _ _ rfl rfl
    exact ⟨one, le', le'', hZ⟩
  obtain ⟨f, hf⟩ := eventually_choice this
  have QPositive : (0 : ℝ) < Q := Nat.cast_pos.2 (by omega)
  exact ⟨P, Q, ε, fun k => (f k).1, fun k => (f k).2, lt, εpos, (lt_div_iff₀ QPositive).1 εlt,
    fun i κ hi hκ => hf.mono fun k h => h _ _ (hi k) (hκ k)⟩

end GlobalDeRham.Main
