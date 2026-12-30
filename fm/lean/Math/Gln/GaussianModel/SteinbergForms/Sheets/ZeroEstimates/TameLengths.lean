import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.HarnackMatrices

noncomputable section
namespace SteinbergForms.Sheets.Zeros
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop Finset
open SteinbergRankThree.Half (Cl Coef)
open SteinbergRankThree.Datum (ℓ)

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {Θ δ η : ℝ} {S : Set Site}

variable (K) in
theorem exists_fits {n : ℕ} (h : 0 < n) (p : 0 < η) (c : S.Countable) : ∃ R, Stack.Fits K ⟨n, η, R⟩ S := by
  obtain ⟨R, d, e⟩ := exists_chart_one K (ι := fun i : σ => Fin n × Fin ⌊η * σ.N i⌋₊)
    (((Scale.Poly.const n).mul ((Scale.Poly.const ⌈η⌉₊).mul .N)).mono (.of_forall fun i => by
      simp only [Fintype.card_prod, Fintype.card_fin]; gcongr; exact Nat.floor_le_of_le (by push_cast; gcongr; exact Nat.le_ceil _)))
    (((σ.tendsto_cast.const_mul_atTop p).eventually_ge_atTop 1).mono fun i l => ⟨⟨0, h⟩, 0, Nat.floor_pos.2 l⟩) c
  exact ⟨R, d, e⟩

theorem IsTame.mono {L D} (h : IsTame σ K D L) (l : Θ ≤ D) : IsTame σ K Θ L := fun x k =>
  let ⟨α, β, a, b, S, A, c, n, s⟩ := h x k; ⟨α, β, a, b, S, A, c, n, fun θ m => s θ ⟨m.1, m.2.trans l⟩⟩

theorem IsTame.harnack {L : ℝ → Cl → ℝ} {π : Cl} {B : Set Cl} (pδ : 0 < δ) (nz : π ≠ 0) (lπ : ‖π‖ ≤ 1)
    (inner : ∀ z ∈ B, ‖(z - 1) / π‖ ≤ (ℓ : ℝ) ^ (-δ)) (h : IsTame σ K Θ fun θ w => L θ (1 + π * w)) : HarnackProperty δ B Θ fun θ z => L θ z / θ := by
  classical
  intro θ ε E ρ pθ pε lε lE big thick x hx
  have lδ : (ℓ : ℝ) ^ (-δ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos Bop.one_lt.le (by linarith)
  obtain ⟨α, β, _, _, S, A, cS, nat, slow⟩ := h _ ((inner x hx).trans lδ)
  obtain ⟨T, U, c, pc, dT, oU, sq⟩ := exists_squeeze K α β cS
  have nU (u v) : ‖U u v‖ ≤ 1 := by
    have := sq (.single u v 1) (fun _ _ => by rw [Matrix.single_apply]; split <;> simp) 0
    rw [matLen_eq_zero fun _ _ => by rw [Matrix.single_apply]; split <;> simp] at this
    exact norm_le_one_iff.2 (le_of_len (lattice_within _) (le_of_eq (by simpa [Matrix.single_apply, ite_and, pc.ne', Bop.len] using this.symm)))
  have N : IsNatural (S ∪ T) fun P W => ∑ u, ∑ v, U u v * A P W u v := .sum _ fun u => .sum _ fun v =>
    .mul (.const ((oU u v).mono Set.subset_union_right) (nU u v)) ((nat u v).mono Set.subset_union_left)
  have pπ := norm_pos_iff.2 nz
  replace inner {z} := inner z
  have back (z : Cl) : 1 + π * ((z - 1) / π) = z := by rw [mul_div_cancel₀ _ (norm_pos_iff.1 pπ)]; ring
  have pE := pδ.trans_le lE
  have pΘ : 0 < Θ := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) big) (by positivity)
  have lθ : 32 * θ ≤ Θ := le_of_mul_le_mul_right (by grw [big, lε, lE]; linarith) pE
  refine le_of_forall_pos_le_add fun ξ pξ => ?_
  let m := 4 * θ / (ε * δ)
  have t : Tendsto (fun n : ℕ => m / n) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat _,
    (eventually_gt_atTop 0).mono fun n _ => show 0 < m / n by positivity⟩
  obtain ⟨n, ⟨z, hz⟩, s₁, s₂, ln⟩ := (thick.and_eventually ((t.eventually (slow θ ⟨pθ, by linarith⟩ (ξ / 3 * θ) (by positivity))).and
    ((t.eventually (slow Θ ⟨pΘ, le_rfl⟩ (ξ / 3 * Θ) (by positivity))).and
    ((tendsto_natCast_atTop_atTop.const_mul_atTop pε).eventually_ge_atTop 16)))).exists
  have pn : (0 : ℝ) < n := pos_of_mul_pos_right (by linarith) pε.le
  obtain ⟨R, f⟩ := exists_fits K (n := n) (η := m / n) (mod_cast pn) (by positivity) (cS.union T.countable_toSet)
  have eq (W) := sq (A ⟨n, m / n, R⟩ W) fun u v => ((nat u v).on _ W).mono <|
    Set.union_subset dT.subset_compl_right (f.off.mono_left Set.subset_union_right).subset_compl_left
  have cost : 2 * (E * n) * (m / n) ≤ ε / 4 * Θ := by simp only [m]; field_simp; linarith
  have fl := Nat.floor_le (a := (1 - ε / 4) * n) (by nlinarith)
  have main := N.core (θ := θ) (Θ := Θ) (d := E * n) f (x := (x - 1) / π) (w := fun s => (z s - 1) / π) (n := ⌊(1 - ε / 4) * n⌋₊)
    (ρ := (ρ + ξ / 3) * Θ / c) ((inner hx).trans lδ) pδ.le
    (fun s => by rw [sub_eq_add_neg]; exact add_le (inner (hz s).1.1) (by rw [norm_neg]; exact inner hx)) (by positivity) (by positivity)
    (fun s => (hz s).2.trans (by
      gcongr with t; rw [← sub_div, sub_sub_sub_cancel_right, norm_div]; exact le_div_self (norm_nonneg _) pπ lπ)) pθ
    (Nat.floor_le_of_le (by dsimp only; nlinarith)) (by dsimp only; grw [fl]; simp only [m]; field_simp; linarith) (by dsimp only; nlinarith)
    fun s => by
      have := (s₂ ⟨n, _, R⟩ rfl (f.mono Set.subset_union_left)).2 _ ((inner (hz s).1.1).trans lδ)
      rw [eq] at this; simp only [back] at this
      rw [le_div_iff₀ pc]; linarith [(div_le_iff₀ pΘ).1 (hz s).1.2]
  have low := (s₁ ⟨n, _, R⟩ rfl (f.mono Set.subset_union_left)).1
  rw [eq] at low; simp only [back] at low
  dsimp only at main low
  generalize e : Bop.len (K := K) _ θ = y at main low
  have py : 0 ≤ y := e ▸ Bop.len_nonneg ..
  have p4 : 0 < Θ - ε / 4 * Θ := by nlinarith
  rw [le_div_iff₀ (by linarith)] at main
  grw [cost, ← (Nat.sub_one_lt_floor _).le] at main
  have k : n ≤ (1 + ε) * (1 - ε / 4) * ((1 - ε / 4) * n - 1) := by
    nlinarith [mul_nonneg (mul_pos pε pn).le (mul_nonneg (sub_nonneg.2 lε) (show 0 ≤ 6 - ε by linarith))]
  have : c * y / θ ≤ (1 + ε) * (ρ + ξ / 3) := le_of_mul_le_mul_left (a := (n : ℝ)) (by
    refine (mul_le_mul_of_nonneg_right k (by positivity)).trans ?_
    convert mul_le_mul_of_nonneg_left main (a := (1 + ε) * c / Θ) (by positivity) using 1 <;> field_simp) pn
  rw [div_le_iff₀ pθ] at this ⊢
  nlinarith [mul_pos pξ pθ]

theorem IsTame.harnackProperty_level {L : ℝ → Cl → ℝ} {π : Cl} {Q : ℝ} {k : ℕ} (pδ : 0 < δ) (nz : π ≠ 0) (lπ : ‖π‖ ≤ 1)
    (l : Q ≤ (ℓ : ℝ) ^ (-δ) * ‖π‖ ^ ℓ ^ k) (h : IsTame σ K Θ fun θ w => L θ (1 + π * w)) : HarnackProperty (δ / ℓ ^ k) (discOf Q k) Θ fun θ z => L θ z / θ := by
  have := NeZero.pos ℓ
  refine h.harnack (by positivity) nz lπ fun z m => le_of_pow_le_pow_left₀ (NeZero.ne (ℓ ^ k)) (by positivity) ?_
  rw [← Real.rpow_mul_natCast (by simp), Nat.cast_pow, neg_mul, div_mul_cancel₀ _ (by positivity), norm_div, div_pow, div_le_iff₀ (by positivity)]
  exact le_trans m l

end SteinbergForms.Sheets.Zeros
