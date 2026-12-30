import Gln.GaussianModel.MaassForms.Variety.Volume.HighPowers

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Volume
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  [Nonempty ι] {X : ∀ n, Sys (Ω n)} {ξ η : 𝓕.Cl} {t v C Λ Λ' : ℝ}

theorem hasVolume (x : 𝓕.Rational X) : 𝓕.HasVolume X (𝓕.volume (𝓕.cls X)) := by
  classical exact lists_univ.volume_eq (.cls (𝓕 := 𝓕) X) ▸ lists_univ.hasVolume x

theorem hull_slow (x : 𝓕.Rational X) :
    ∀ᶠ k in 𝓕.slow, ∀ Λ, 0 ≤ Λ → (𝓕.scale k).hull (fun n => X n ^ k n) Λ = min (𝓕.volume (𝓕.cls X)) Λ := by
  classical
  have up (N : ℕ) : ∀ᶠ k in 𝓕.slow, ∀ ε > 0, (𝓕.scale k).hull (fun n => X n ^ k n) N ≤ 𝓕.volume (𝓕.cls X) + ε := by
    refine slow_forall_pos (fun ε e => ?_) fun _ _ _ _ _ _ => by linarith
    obtain ⟨η, p, h⟩ := (eventually_mem_nhdsWithin.and (hasVolume x N N.cast_nonneg _ (half_pos e))).exists
    exact hull_slow_le x.over p N.cast_nonneg (h.mono fun m h => by linarith [le_of_abs_le h, min_le_left (𝓕.volume (𝓕.cls X)) N])
  filter_upwards [eventually_countable_forall.2 up, lists_univ.le_hull x] with k up low Λ l
  have o : (𝓕.scale k).Over _ := x.over.pows k
  exact (le_min ((hull_mono o l (Nat.le_ceil Λ)).trans (le_of_forall_pos_le_add (up _))) (price_hull_le_parameter₂ o l)).antisymm
    (lists_univ.volume_eq (.cls (𝓕 := 𝓕) X) ▸ low Λ l)

theorem volume_up (h : Nef ξ) : ∀ᶠ k in 𝓕.slow, (𝓕.scale k).volume (𝓕.up k ξ) = 𝓕.volume ξ := by
  obtain ⟨X, x, rfl⟩ := h.exists_cls
  filter_upwards [up_cls x, x.slow, slow_pos, slow_mul (hull_slow x)] with k e y p a
  obtain ⟨k', a, b, p'⟩ := (a.and ((hull_slow y.rational).and slow_pos)).exists
  simp only [𝓕.scale_scale p p', ← pow_mul] at b
  obtain ⟨Λ, l, u, v⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop (𝓕.volume (𝓕.cls X))).and
    (eventually_ge_atTop ((𝓕.scale k).volume (𝓕.up k (𝓕.cls X)))))).exists
  simpa only [← e, min_eq_left u, min_eq_left v] using (b Λ l).symm.trans (a Λ l)

theorem volume_nonneg (h : Nef ξ) : 0 ≤ 𝓕.volume ξ := by
  classical exact lists_univ.volume_eq h ▸ pow_nonneg (edge_nonneg ..) _

theorem volume_mono (h : Nef ξ) (h' : Nef η) (l : ξ ≤ η) : 𝓕.volume ξ ≤ 𝓕.volume η := by
  classical
  have u := lists_univ (ι := ι)
  rw [u.volume_eq h, u.volume_eq h']
  exact pow_le_pow_left₀ (edge_nonneg ..) (edge_mono u.nodup h h' l) _

theorem volume_smul (h : Nef ξ) (p : 0 ≤ t) : 𝓕.volume (t • ξ) = t ^ Fintype.card ι * 𝓕.volume ξ := by
  classical rw [lists_univ.volume_eq h, lists_univ.volume_eq (h.smul p), lists_univ.edge_smul h p, mul_pow]

theorem minkowski (h : Nef ξ) (h' : Nef η) :
    𝓕.volume ξ ^ (Fintype.card ι : ℝ)⁻¹ + 𝓕.volume η ^ (Fintype.card ι : ℝ)⁻¹ ≤ 𝓕.volume (ξ + η) ^ (Fintype.card ι : ℝ)⁻¹ := by
  classical simpa only [lists_univ.volume_eq, h, h', h.add h', Real.pow_rpow_inv_natCast (edge_nonneg ..) Fintype.card_ne_zero] using lists_univ.edge_add h h'

theorem tendsto_volume (h : Nef ξ) (h' : Nef η) : Tendsto (fun t : ℝ => 𝓕.volume (ξ + t • η)) (𝓝[>] 0) (𝓝 (𝓕.volume ξ)) := by
  refine tendsto_order.2 ⟨fun b lt => eventually_mem_nhdsWithin.mono fun t (p : 0 < t) =>
    lt.trans_le (volume_mono h (h.add (h'.smul p.le)) (le_add_of_nonneg_right (h'.smul p.le).nonneg)), fun b lt => ?_⟩
  obtain ⟨X, x, rfl⟩ := h.exists_cls
  obtain ⟨Y, y, rfl⟩ := h'.exists_cls
  obtain ⟨t, -, mem, lim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ)
  have p (m) := (mem m).1
  choose Z z c d using fun m => exists_fraction y (p m).le (mem m).2.le
  obtain ⟨k, e, f⟩ := ((hull_slow x).and (eventually_countable_forall.2 fun m => (z m).slow.and (hull_slow (x.mul (z m))))).exists
  have b0 := (volume_nonneg h).trans lt.le
  obtain ⟨δ, d0, small⟩ := hull_mul_le (𝓕 := 𝓕.scale k) (x.over.pows k) b0 (half_pos (sub_pos.2 lt))
  obtain ⟨m, le⟩ := (eventually_all.2 fun i => (lim.mul_const (𝓕.deg Y i)).eventually_le_const (u := δ) (by simpa)).exists
  have small := small _ (f m).1.rational (by simpa [(f m).1.deg_eq, d])
  have f := (f m).2 b b0
  rw [cls_mul x (z m), c] at f
  simp only [Pi.mul_def, mul_pow] at f small
  rw [f, e b b0, min_eq_left lt.le] at small
  filter_upwards [Ioc_mem_nhdsGT (p m)] with s ⟨s0, s1⟩
  refine (volume_mono (h.add (h'.smul s0.le)) (h.add (h'.smul (p m).le)) (add_le_add le_rfl (smul_le_smul_of_nonneg_right s1 h'.nonneg))).trans_lt ?_
  obtain _ | _ := min_le_iff.1 small <;> linarith

theorem BoundsDescents.volume_le {l f} (b : 𝓕.BoundsDescents l f) (nodup : l.Nodup) (all : ∀ i, i ∈ l) (h : Nef ξ) (p : 0 < t) :
    𝓕.volume (ξ + t • 𝓕.rulings) ≤ f l (ξ + t • 𝓕.rulings) := by
  classical
  have u : Lists l := ⟨nodup, by ext; simp [all]⟩
  refine le_trans ?_ (w_le_of_bounds b List.suffix_rfl (nef_ample h p.le))
  rw [u.volume_eq (nef_ample h p.le), ← root_pow u.ne, u.length]
  exact pow_le_pow_left₀ (edge_nonneg ..) (u.edge_ample h p) _

theorem bogomolov {α : Type} {s : Finset α} {c Λ : α → ℝ} (x : 𝓕.Rational X) (p : ∀ j ∈ s, 0 ≤ c j ∧ 0 ≤ Λ j)
    (h : ∀ r, 0 ≤ r → ∑ j ∈ s, c j * min (r ^ Fintype.card ι) (Λ j) ≤ r) :
    (∑ j ∈ s, c j * 𝓕.hull X (Λ j)) ^ Fintype.card ι ≤ 𝓕.volume (𝓕.cls X) := by
  classical
  rw [lists_univ.volume_eq (.cls X)]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun j m => mul_nonneg (p j m).1 (hull_nonneg x.over (p j m).2)) (lists_univ.sum_le ⟨p, h⟩ x) _

theorem hull_pow_le (x : 𝓕.Rational X) (l : 0 ≤ Λ) : 𝓕.hull X Λ ^ Fintype.card ι ≤ 𝓕.volume (𝓕.cls X) * Λ ^ (Fintype.card ι - 1) := by
  obtain rfl | l := l.eq_or_lt
  · rw [(price_hull_le_parameter₂ x.over l).antisymm (hull_nonneg x.over l), zero_pow Fintype.card_ne_zero]
    exact mul_nonneg (volume_nonneg (.cls X)) (by positivity)
  obtain ⟨k, card⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := ι))
  obtain ⟨r, r0, rfl⟩ := exists_root k l
  have := bogomolov x (under_single k r0).1 (card ▸ (under_single k r0).2)
  rw [Finset.sum_singleton, mul_pow, inv_pow, inv_mul_le_iff₀' (by positivity), pow_right_comm] at this
  simpa [card] using this

theorem hull_sub_le (x : 𝓕.Rational X) (l : 0 < Λ) (l' : Λ ≤ Λ') (full : 𝓕.hull X Λ = Λ) :
    𝓕.hull X Λ' - Λ ≤ Λ' / Λ * (𝓕.volume (𝓕.cls X) - Λ) := by
  obtain ⟨k, card⟩ := Nat.exists_eq_add_one.2 (Fintype.card_pos (α := ι))
  obtain rfl | lt := l'.eq_or_lt
  · simpa [full, card, pow_succ', l, l.ne'] using hull_pow_le x l.le
  obtain ⟨a, a0, rfl⟩ := exists_root k l
  obtain ⟨b, b0, rfl⟩ := exists_root k (l.trans lt)
  have lt := lt_of_pow_lt_pow_left₀ _ b0.le lt
  obtain ⟨c, d, -, d0, u, low, -, -, slope⟩ := exists_chord k a0.le lt
  obtain ⟨e, e0, excess⟩ := exists_nonneg_add_of_le (full ▸ hull_mono x.over l.le l')
  have v := bogomolov x u.1 (card ▸ u.2)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, full, ← excess, card] at v ⊢
  rw [show c * a ^ (k + 1) + d * (a ^ (k + 1) + e) = a + d * e by linarith] at v
  have v := (tangent k a0.le (by positivity)).trans v
  rw [div_mul_eq_mul_div, le_div_iff₀ l]
  linear_combination b ^ (k + 1) * v + e * a ^ (k + 1) * slope + (k + 1) * d * e * a ^ k * b ^ k * lt.le

end
end Maass.Varieties
