import Gln.PadicHodgeTheory.PeriodRings.UltralimitApproximation
import Gln.PadicHodgeTheory.PeriodRings.DieudonneManin

open WittVector NNReal Filter Topology Matrix
noncomputable section
namespace PeriodRingTheory

theorem mul_comm_of_mul_eq {A : Type} [CommRing A] [IsDomain A] {d : ℕ}
    {X Y : Matrix (Fin d) (Fin d) A} {c : A} (hc : c ≠ 0) (h : X * Y = c • 1) :
    IsRegular X ∧ Y * X = c • 1 := by
  have hX : IsRegular X := isRegular_of_isLeftRegular_det (IsRegular.of_ne_zero fun h0 => by
    simpa [h0, hc, eq_comm] using congrArg det h).left
  exact ⟨hX, hX.left (by simp [← Matrix.mul_assoc, h])⟩

variable {p : ℕ} [Fact p.Prime] {F S : Type} [Field F] [CommRing S] [Algebra S F] [CharP S p]
  [PerfectRing S p] {v : Valuation F ℝ≥0} {hv : v.Integers S} {ρ : Set.Ioo (0 : ℝ≥0) 1} {d : ℕ}

local notation "B" => GaussNormCompletionRing p hv ρ
local notation "Mat" => Matrix (Fin d) (Fin d)

theorem map_iterate_mul {A : Type} [CommRing A] (σ : A →+* A) (n : ℕ) (X Y : Mat A) :
    (X * Y).map σ^[n] = X.map σ^[n] * Y.map σ^[n] := Matrix.map_mul (f := σ ^ n)

theorem smul_one_map {A A' : Type} [CommRing A] [CommRing A'] {σ : A → A'} (h : σ 0 = 0) (c : A) :
    (c • 1 : Mat A).map σ = σ c • 1 := by
  simp [smul_one_eq_diagonal, diagonal_map h]

theorem map_iterate_iterate {A : Type} (σ : A → A) (m n : ℕ) (X : Mat A) :
    (X.map σ^[m]).map σ^[n] = X.map σ^[n + m] := by
  rw [Matrix.map_map, Function.iterate_add]

theorem map_ιB_fr (n : ℕ) (X : Mat (WittVector p S)) :
    (X.map (ιB p hv ρ)).map fr^[n] = (X.map frobenius^[n]).map (ιB p hv ρ) := by
  ext
  exact iterate_fr_ιB _ _

theorem mul_frPow {A : Type} [CommRing A] {σ : A →+* A} {U Φ : Mat A} (h : U * Φ = U.map σ)
    (n : ℕ) : U * frPow σ Φ n = U.map σ^[n] := by
  induction n with
  | zero => simp [frPow]
  | succ n ih =>
    rw [frPow, ← Matrix.mul_assoc, h, ← Matrix.map_mul, ih, Matrix.map_map,
      Function.iterate_succ']

theorem frPow_map {A A' : Type} [CommRing A] [CommRing A'] {σ : A → A} {σ' : A' → A'}
    {r : A →+* A'} (h : Function.Semiconj r σ σ') (Φ : Mat A) (n : ℕ) :
    (frPow σ Φ n).map r = frPow σ' (Φ.map r) n := by
  induction n with
  | zero => simp [frPow]
  | succ n ih => rw [frPow, frPow, Matrix.map_mul, ← ih, Matrix.map_map, Matrix.map_map, h.comp_eq]

theorem exists_eigen {k : Type} [Field k] [IsAlgClosed k] [CharP k p] {r : S →+* k}
    (hr : Function.Surjective r) (hr' : ∀ s, r s = 0 ↔ v (algebraMap _ _ s) < 1)
    {U Φ : Mat (WittVector p S)} (hU : U * Φ = U.map frobenius)
    (hΦ : WittVector.map r Φ.det ≠ 0) : ∃ (h m : ℕ) (a : Fin d → ℕ) (Z : Mat B), 0 < h ∧ IsUnit Z ∧
      ((U.map frobenius^[m]).map (ιB p hv ρ) * Z).map fr^[h] =
        (U.map frobenius^[m]).map (ιB p hv ρ) * Z * diagonal fun j => (p : B) ^ a j := by
  have sc : Function.Semiconj (WittVector.map r) (frobenius (p := p)) frobenius := fun x => by
    ext
    simp
  have ker {w : WittVector p S} (h : WittVector.map r w = 0) : ιB p hv ρ w ∈ Bpp p hv ρ ⊤ :=
    ιB_mem_Bpp fun n => (hr' _).1 (by simpa using congrArg (·.coeff n) h)
  obtain ⟨h, a, P₀, hh, hP₀, e⟩ := dieudonne_manin p k (Φ.map (WittVector.map r))
    (by rwa [RingHom.map_det] at hΦ)
  choose s hs using map_surjective (p := p) r hr
  obtain ⟨P, rfl⟩ : ∃ P : Mat (WittVector p S), P.map (WittVector.map r) = P₀ :=
    ⟨P₀.map s, by ext1; exact hs _⟩
  obtain ⟨n, hn⟩ : ∃ n, IsUnit ((P.map (ιB p hv ρ)).map fr^[n]) := by
    obtain ⟨m, u, hu⟩ := exists_eq_pow_p_mul' _ hP₀
    have := mem_Bpp_top.1 (ker (w := s ↑u⁻¹ * P.det - p ^ m) (by
      simp [hs, RingHom.map_det, hu, mul_comm _ u.1]))
    obtain ⟨n, hn⟩ := ((this.add_const ((p : B) ^ m)).eventually (Units.isOpen.mem_nhds
      (by simpa using (isUnit_p_gaussCompletion p hv ρ).pow m))).exists
    refine ⟨n, (isUnit_iff_isUnit_det _).2 ?_⟩
    simp only [map_sub, map_mul, map_pow, map_natCast, iterate_map_sub, iterate_map_mul,
      iterate_map_pow, iterate_fr_p, sub_add_cancel, Set.mem_ofPred_eq] at hn
    convert isUnit_of_mul_isUnit_right hn
    rw [RingHom.map_det, ← RingHom.coe_pow, RingHom.map_det]
    rfl
  obtain ⟨Q, hQ⟩ := hn
  have hD (n) : (diagonal fun j => (p : B) ^ a j).map fr^[n] = diagonal fun j => (p : B) ^ a j := by
    simp [diagonal_map, iterate_fr_p]
  set Ψ := ((frPow frobenius Φ h).map (ιB p hv ρ)).map fr^[n] with hΨ
  obtain ⟨l, Y, hY, e'⟩ := exists_eigenbasis hh a (Q⁻¹.1 * Ψ * Q.1.map fr^[h]) fun i j => by
    have hW (i j) : (Ψ * Q.1.map fr^[h] - Q.1 * diagonal fun j => (p : B) ^ a j) i j ∈
        Bpp p hv ρ ⊤ := by
      have := iterate_fr_mem_Bpp n (ker (w := (frPow frobenius Φ h * P.map frobenius^[h] -
        P * diagonal fun j => (p : WittVector p S) ^ a j) i j) (by
          rw [← frPow_map sc, Matrix.map_map, ← (sc.iterate_right h).comp_eq, ← Matrix.map_map,
            ← Matrix.map_mul] at e
          simpa [← e, sub_eq_zero] using congrFun₂ e i j))
      have c (x) : (fr ^ h) ((fr ^ n) (ιB p hv ρ x)) = (fr ^ n) (ιB p hv ρ
          ((WittVector.frobenius ^ h) x)) := by
        simp only [RingHom.coe_pow, ← iterate_fr_ιB, ← Function.iterate_add_apply, add_comm]
      convert this
      simp [hΨ, hQ, mul_apply, diagonal_apply, ← RingHom.coe_pow, c]
    rw [← Q.inv_mul_cancel_left (diagonal _), Matrix.mul_assoc, ← Matrix.mul_sub, mul_apply]
    exact Finset.sum_induction _ (· ∈ Bpp p hv ρ ⊤) (fun _ _ => add_mem_Bpp)
      (mem_Bpp_top.2 (by simp)) fun l _ => mul_mem_Bpp _ (hW l j)
  refine ⟨h, h * l + n, a, Q.1.map fr^[h * l] * Y, hh,
    (Q.isUnit.map (fr ^ (h * l)).mapMatrix).mul hY, ?_⟩
  have hUΨ : (U.map (ιB p hv ρ)).map fr^[n] * Ψ = ((U.map (ιB p hv ρ)).map fr^[n]).map fr^[h] := by
    rw [hΨ, ← map_iterate_mul, ← Matrix.map_mul, mul_frPow hU, ← map_ιB_fr, map_iterate_iterate,
      map_iterate_iterate, add_comm]
  rw [← map_ιB_fr, ← map_iterate_iterate, Matrix.mul_assoc, Matrix.mul_assoc, ← e',
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← map_iterate_mul,
    ← map_iterate_mul, map_iterate_mul, Matrix.mul_assoc _ Q.1, Matrix.mul_assoc Q⁻¹.1,
    Q.mul_inv_cancel_left, ← Matrix.mul_assoc, hUΨ]
  simp only [map_iterate_mul, map_iterate_iterate, add_comm, add_left_comm, add_assoc]

end PeriodRingTheory
