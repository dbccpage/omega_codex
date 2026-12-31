import Gln.PadicHodgeTheory.PeriodRings.TiltPeriodRing
import Gln.PadicHodgeTheory.PeriodRings.LatticeBases
import Gln.PadicHodgeTheory.PeriodRings.TiltUltralimit
import Gln.PadicHodgeTheory.PeriodRings.ApproximateEigenbases

import Gln.PadicHodgeTheory.PeriodRings.UltralimitLatticeEigenvectors

open WittVector NNReal Filter Topology Matrix
noncomputable section
namespace PeriodRingTheory

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [Fact (¬ IsUnit (p : R))]
  {C : Type} [NormedField C] [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [CharZero C]
  [Algebra R C] [IsC p R C] {d : ℕ}

local notation "B" => BB p R C
local notation "Mat" => Matrix (Fin d) (Fin d)

structure Approx (M M' : Mat (DeRhamPeriodRingPlus₂ p R)) (N h : ℕ) (a : Fin d → ℕ) (c : ℝ) (k : ℕ)
    (E G : Mat B) : Prop where
  bdE : ∀ i j, ‖E i j‖ ≤ c
  bdG : ∀ i j, ‖G i j‖ ≤ c
  eigE : ∀ i j, Eig h (a j) (E i j)
  eigG : ∀ i j, Eig h (N * h - a i) (G i j)
  inv : ∀ i j, ‖(G * E - tB p R C ^ N • 1 : Mat B) i j‖ ≤ ‖(p : B)‖ ^ k
  latE : ∀ l < h, ∃ (X : Mat (DeRhamPeriodRingPlus₂ p R)) (b : Mat (Ainf p R)), ∀ i j,
    jB p R C (fr^[l] (E i j)) - (M * X) i j - p ^ k * iota p R (b i j) ∈ fil p R N
  latG : ∀ l < h, ∃ (X : Mat (DeRhamPeriodRingPlus₂ p R)) (b : Mat (Ainf p R)), ∀ i j,
    jB p R C (fr^[l] (G i j)) - (X * M') i j - p ^ k * iota p R (b i j) ∈ fil p R N

theorem exists_approx (N : ℕ) (M M' : Mat (DeRhamPeriodRingPlus₂ p R)) (h : M * M' = jB p R C (tB p R C) ^ N • 1) :
    ∃ (h : ℕ) (a : Fin d → ℕ) (c : ℝ), 0 < h ∧ ∀ k, ∃ E G : Mat B,
      Approx (jB p R C (tB p R C) • M) (jB p R C (tB p R C) • M') (N + 2) h a c k E G := by
  have := isDomain_deRhamPlus (p := p) (R := R) C
  have tv := (exists_tiltValuation p R C).choose_spec.2
  obtain ⟨μ, ξ, ν, hξ, ⟨w, hw⟩, ⟨u, hu⟩, t0, tn, hν⟩ := exists_mu (p := p) (R := R) (C := C)
  set t := tB p R C
  obtain ⟨F, S, _, _, _, _, _, v, hv, k, _, _, _, r, f, hr, hr', hf, hm⟩ := exists_ultralimit p R C
  replace hf (x) := (hf x).congr fun n => (tv (x n)).symm
  replace hm (s hs) := (hm s hs).imp fun x hx =>
    And.intro (fun n => (tv (x n)).trans_lt (NNReal.coe_lt_coe.1 (hx.1 n) : _ < (1 : ℝ≥0))) hx.2
  obtain ⟨g, hg, hg', gfr, g0⟩ := exists_constB (hv := hv) hf
  have gt0 : g t ≠ 0 := fun h0 =>
    mul_ne_zero t0 u.ne_zero (hu.trans (g0 μ (by rw [← hu, map_mul, h0, zero_mul])))
  have jt0 : jB p R C t ≠ 0 := (map_ne_zero_iff _ toDeRham_injective₂).2 t0
  have gtB : g t ∈ Bpp p hv _ ⊤ := mem_Bpp_top.2 <| by
    simp only [← gfr, tn, map_mul, map_pow, map_natCast]
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : GaussNormCompletionRing p hv (rad p R C)))
      (by rw [norm_p_gaussCompletion]; exact (rad p R C).2.2)).mul_const (g t)
  choose U U₀ Φ Φ' hU hlat hΦ hΦ' using exists_bases C hξ N M (w.1 ^ N • M')
    (by rw [Matrix.mul_smul, h, smul_smul, ← hw, mul_pow, mul_comm])
  obtain ⟨U', hU'⟩ : ∃ U' : ℕ → Mat (Ainf p R), ∀ n, U n * U' n = μ ^ N • 1 :=
    ⟨fun n => ν n ^ N • U₀ n, fun n => by
      rw [Matrix.mul_smul, hU, smul_smul, ← mul_pow, mul_comm, hν]⟩
  have e3 : gM f U * gM f U' = gW f (fun _ => μ) ^ N • 1 := by
    rw [← map_mul, ← map_pow, ← map_one (gM f), ← gM_smul]
    exact congrArg _ (funext hU')
  have : IsDomain S := hv.hom_inj.isDomain _
  obtain ⟨h, m, a, Z, hh, ⟨Z, rfl⟩, hZ⟩ := exists_eigen_lim (hv := hv) hf hr hr' hξ
    (mul_comm_of_mul_eq (pow_ne_zero _ fun h0 => gt0 (by
      simpa [h0, ← hu, (u.isUnit.map g).ne_zero] using hg μ)) e3).1 hΦ hΦ'
  obtain ⟨e, he⟩ : ∃ e : (B)ˣ, ιb p R C (frobenius^[m] μ) = t * e := by
    obtain ⟨e, he⟩ := ((isUnit_p_gaussCompletion p _ _).pow m).mul (u.isUnit.map (fr ^ m))
    exact ⟨e, by rw [← iterate_fr_ιB, ← hu, iterate_map_mul, tn, he, mul_left_comm, mul_assoc]; rfl⟩
  obtain ⟨e', he'⟩ : ∃ e' : (GaussNormCompletionRing p hv (rad p R C))ˣ,
      ιB p hv _ (gW f fun _ => frobenius^[m] μ) = g t * e'.1 :=
    ⟨Units.map (g : B →* _) e, by rw [← hg, he, map_mul]; rfl⟩
  have hj (l) : ∃ c, iota p R (frobenius^[l + m] μ) = jB p R C t * c :=
    ⟨jB p R C (p ^ l * fr^[l] e.1), by rw [Function.iterate_add_apply, ← toDeRham_apply_Ainf (C := C),
      ← iterate_fr_ιB, he, iterate_map_mul, tn, ← map_mul, mul_left_comm, mul_assoc]⟩
  set A := ((gM f U).map frobenius^[m]).map (ιB p hv (rad p R C)) with hA
  set A' := ((gM f U').map frobenius^[m]).map (ιB p hv (rad p R C)) with hA'
  set E₀ := A * Z.1 with hE₀
  set G₀ := e'⁻¹.1 ^ N • (Z⁻¹.1 * A') with hG₀
  have hEG : E₀ * G₀ = g t ^ N • 1 := by
    have : A * A' = (g t * e') ^ N • 1 := by
      rw [← Matrix.map_mul, ← map_iterate_mul, e3, ← he', gW_frobenius_iterate_comm,
        smul_one_map (iterate_map_zero _ _), smul_one_map (map_zero _), iterate_map_pow, map_pow]
    rw [Matrix.mul_smul, Matrix.mul_assoc, Z.mul_inv_cancel_left, this, smul_smul, ← mul_pow,
      mul_left_comm, e'.inv_mul, mul_one]
  obtain ⟨hreg, hGE⟩ := mul_comm_of_mul_eq (pow_ne_zero _ gt0) hEG
  have mem (x) : g t * x ∈ Bpp p hv _ ⊤ := mul_comm (g t) x ▸ mul_mem_Bpp x gtB
  have eigt : Eig h h (g t) := by simp [Eig, ← gfr, tn]
  have eigE (i j) : Eig h (a j) (E₀ i j) := by
    simpa [Eig, mul_comm] using congrFun₂ hZ i j
  have eigG (i j) : Eig h (N * h - a i) (G₀ i j) := by
    have : (diagonal fun j => (p : GaussNormCompletionRing p hv (rad p R C)) ^ a j) * G₀.map fr^[h] =
        ((p : GaussNormCompletionRing p hv (rad p R C)) ^ h) ^ N • G₀ := hreg.left (by
      simp only [← Matrix.mul_assoc, ← hZ, ← map_iterate_mul, hEG, Matrix.mul_smul]
      rw [smul_one_map (iterate_map_zero _ _), iterate_map_pow, ← gfr, tn, map_mul, map_pow,
        map_natCast, mul_pow, smul_smul])
    rw [Eig, _root_.zpow_sub, mul_comm (_ ^ _), Units.val_mul, mul_assoc, Units.eq_inv_mul_iff_mul_eq,
      ← Nat.cast_mul, zpow_natCast, zpow_natCast, mul_comm N, pow_mul]
    simpa using congrFun₂ this i j
  obtain ⟨c, hc1, hc⟩ := ((eventually_ge_atTop (1 : ℝ)).and (eventually_all.2 fun i =>
    eventually_all.2 fun j => (eventually_gt_atTop ‖(g t • E₀) i j‖).and
      (eventually_gt_atTop ‖(g t • G₀) i j‖))).exists
  refine ⟨h, fun j => h + a j, c, hh, fun k => ?_⟩
  have hp := pow_pos (norm_p_tiltCompletion_pos (p := p) (R := R) (C := C)) k
  have hε : 0 < min c (‖(p : B)‖ ^ k / c) := by positivity
  have big (l) : ∀ᶠ n in hyperfilter ℕ, l + m ≤ n :=
    Nat.hyperfilter_le_atTop (eventually_ge_atTop _)
  have mapl (l) (X : Mat (Ainf p R)) : ((frobenius^[m] μ • X.map frobenius^[m]).map
      frobenius^[l]).map (iota p R) = iota p R (frobenius^[l + m] μ) •
        (X.map frobenius^[l + m]).map (iota p R) := by
    ext
    simp [Function.iterate_add_apply]
  obtain ⟨E, hE1, hE2, hE3⟩ := exists_near_lattice hf hm hh (a := fun _ j => h + a j)
    (V := fun n => frobenius^[m] μ • (U n).map frobenius^[m]) (Z := e'⁻¹.1 • Z.1) (E' := g t • E₀)
    (M := jB p R C t • M)
    (by rw [gM_smul, gM_frobenius, Matrix.map_smul' _ _ _ (map_mul _), he', smul_mul_smul_comm,
      e'.mul_inv_cancel_right])
    (fun l => (big l).mono fun n hn => by
      obtain ⟨γ, -, hγ⟩ := hlat n _ hn
      obtain ⟨c, hc⟩ := hj l
      exact ⟨c • γ, by rw [mapl, hγ, hc, smul_mul_smul_comm]⟩)
    (fun i j => mem _) (fun i j => eigt.mul (eigE i j)) k (N + 2) hε
  obtain ⟨G, hG1, hG2, hG3⟩ := exists_near_lattice hf hm hh (a := fun _ j => h + (N * h - a j))
    (V := fun n => frobenius^[m] μ • (U' n)ᵀ.map frobenius^[m])
    (Z := e'⁻¹.1 • e'⁻¹.1 ^ N • Z⁻¹.1ᵀ) (E' := (g t • G₀)ᵀ) (M := (jB p R C t • M')ᵀ)
    (by
      rw [gM_smul, gM_frobenius, Matrix.map_smul' _ _ _ (map_mul _), he', smul_mul_smul_comm,
        e'.mul_inv_cancel_right, hG₀, transpose_smul, transpose_smul, transpose_mul, Matrix.mul_smul]
      rfl)
    (fun l => (big l).mono fun n hn => by
      obtain ⟨γ, ⟨γ, rfl⟩, hγ⟩ := hlat n _ hn
      obtain ⟨c, hc⟩ := hj l
      have : γ.1 * ((U' n).map frobenius^[l + m]).map (iota p R) = c ^ N • M' :=
        (mul_comm_of_mul_eq (pow_ne_zero _ jt0) ‹M * M' = _›).1.left (by
          simp only [← Matrix.mul_assoc, ← hγ, ← Matrix.map_mul, ← map_iterate_mul, hU',
            Matrix.mul_smul, ‹M * M' = _›]
          simp [smul_one_map, hc, mul_pow, mul_comm, smul_smul])
      refine ⟨c • (c ^ N • γ⁻¹.1)ᵀ, ?_⟩
      rw [mapl, hc, transpose_smul, smul_mul_smul_comm, ← transpose_mul, Matrix.smul_mul,
        ← Matrix.mul_smul, ← this, γ.inv_mul_cancel_left]
      rfl)
    (fun i j => mem _) (fun i j => eigt.mul (eigG j i)) k (N + 2) hε
  have hcε : 0 < c * min c (‖(p : B)‖ ^ k / c) := by positivity
  have inv (i j) := ((near_sum hcε Finset.univ fun s => (hG1 s i).mul hf (hE1 s j) (hc i s).2
    (hc s j).1 (min_le_left _ _)).add (near_const hg hg' hcε (-(t ^ (N + 2) • 1 : Mat B) i j))).norm_lt
      hf (r := ‖(p : B)‖ ^ k) (by
        have : g t • G₀ * g t • E₀ = g t ^ (N + 2) • 1 := by
          rw [smul_mul_smul_comm, hGE, smul_smul, pow_add, mul_comm, sq]
        refine (norm_eq_zero.2 ?_).trans_lt hp
        rw [map_neg, add_neg_eq_zero]
        rw [← map_pow, ← smul_one_map (map_zero g)] at this
        exact congrFun₂ this i j)
      ((le_div_iff₀' (by positivity)).1 (min_le_right _ _))
  obtain ⟨n, h1, h2, h3, h4, h5⟩ := ((eventually_all.2 fun i => eventually_all.2 fun j =>
    (hE1 i j).norm_lt hf (hc i j).1 (min_le_left _ _)).and <|
    (eventually_all.2 fun i => eventually_all.2 fun j =>
      (hG1 j i).norm_lt hf (hc i j).2 (min_le_left _ _)).and <|
    (eventually_all.2 fun i => eventually_all.2 (inv i)).and (hE3.and hG3)).exists
  refine ⟨of fun i j => E i j n, of fun i j => G j i n, fun i j => (h1 i j).le,
    fun i j => (h2 i j).le, fun i j => by simpa using hE2 n i j, fun i j => ?_, fun i j => ?_, h4,
    fun l hl => ?_⟩
  · rw [show ((N + 2 : ℕ) * h - (h + a i : ℕ) : ℤ) = h + (N * h - a i) by push_cast; ring]
    exact hG2 n j i
  · simpa [mul_apply, sub_eq_add_neg] using (h3 i j).le
  · obtain ⟨X, b, hX⟩ := h5 l hl
    refine ⟨Xᵀ, bᵀ, fun i j => ?_⟩
    rw [← transpose_transpose (_ • M'), ← transpose_mul]
    exact hX j i

theorem exists_of_approx {N h : ℕ} {M M' : Mat (DeRhamPeriodRingPlus₂ p R)} {a : Fin d → ℕ} {c : ℝ} (hh : 0 < h)
    (hM : M * M' = jB p R C (tB p R C) ^ N • 1)
    (H : ∀ k, ∃ E G : Mat B, Approx M M' N h a c k E G) :
    ∃ E G : Mat B, (∀ i j, Eig h (a j) (E i j)) ∧ G * E = tB p R C ^ N • 1 ∧
      ∀ l < h, ∃ γ, IsUnit γ ∧ (E.map fr^[l]).map (jB p R C) = M * γ := by
  letI := supRing (A := B) (d := d)
  have hc : (0 : ℝ) ≤ max c 1 := by positivity
  obtain ⟨E, G, h1, h2, h3⟩ := exists_of_col (s := fun j => a j) hh hM (le_max_right c 1) fun k => by
    obtain ⟨E, G, H⟩ := H k
    refine ⟨E, G, ⟨(Matrix.norm_le_iff hc).2 fun i j => le_max_of_le_left (H.bdE i j), H.eigE,
      fun l hl => ?_⟩, ⟨(Matrix.norm_le_iff hc).2 fun i j => le_max_of_le_left (H.bdG j i),
      fun i j => H.eigG j i, fun l hl => ?_⟩, (Matrix.norm_le_iff (by positivity)).2 H.inv⟩
    · obtain ⟨X, b, hX⟩ := H.latE l hl
      exact ⟨X, fun i j => ⟨b i j, by simpa using hX i j⟩⟩
    · obtain ⟨X, b, hX⟩ := H.latG l hl
      exact ⟨Xᵀ, fun i j => ⟨b j i, by simpa [← transpose_mul] using hX j i⟩⟩
  exact ⟨E, G, h1, h2, fun l hl => by simpa [Matrix.map_map] using h3 l hl⟩

theorem exists_split (N : ℕ) (M M' : Mat (DeRhamPeriodRingPlus₂ p R)) (h : M * M' = jB p R C (tB p R C) ^ N • 1) :
    ∃ (h : ℕ) (a : Fin d → ℕ) (E G : Mat B), 0 < h ∧ (∀ i j, Eig h (a j) (E i j)) ∧
      G * E = tB p R C ^ (N + 2) • 1 ∧
      ∀ l < h, ∃ γ, IsUnit γ ∧ (E.map fr^[l]).map (jB p R C) = jB p R C (tB p R C) • M * γ := by
  obtain ⟨h', a, c, hh, H⟩ := exists_approx N M M' h
  obtain ⟨E, G, H⟩ := exists_of_approx hh
    (by rw [smul_mul_smul_comm, h, smul_smul]; congr 1; ring) H
  exact ⟨h', a, E, G, hh, H⟩

end PeriodRingTheory
