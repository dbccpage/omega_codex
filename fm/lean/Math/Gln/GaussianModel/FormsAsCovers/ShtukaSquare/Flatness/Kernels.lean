import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.MixedDegrees

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology

variable {R 𝔾 ι : Type} [Sections R] [Group 𝔾] [MulSemiringAction 𝔾 R] [Fintype ι] {Y : Geometry R} {T η δ w : ℝ} {t : ι → ℝ} {a e : R}

theorem exists_gcd (a b : R) : ∃ c ∈ consts R, a + b * c ∣ a ∧ a + b * c ∣ b := by
  have : (Const.incl R).toNHom.Serves := fun g T x c f =>
    let ⟨θ, m, u, l, e⟩ := CField.swaps_const g T x c f; ⟨.mk θ m, Const.isUnit_coe.1 u, Const.lies_coe.1 l, e⟩
  obtain ⟨γ, g⟩ := this.exists_generic (Set.toFinite {a, b}).countable
  exact ⟨γ, γ.mem, g.row⟩

theorem Geometry.lim_sum (Y : Geometry R) (g : ι → R) (b : ℕ → ι → R) : ∀ᶠ L in Y.limits, L (fun n => ∑ j, g j * b n j) = ∑ j, g j * L (b · j) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => exact Y.lim_const 0
  | insert j s n i =>
    filter_upwards [i, Y.lim_const (g j), Y.lim_mul (fun _ => g j) (b · j), Y.lim_add ((fun _ => g j) * (b · j)) fun n => ∑ j ∈ s, g j * b n j] with L i c m a
    simp only [Finset.sum_insert n]; exact a.trans (by rw [i, m, c])

variable (strong : Y.Strong 𝔾)
include strong

theorem exists_long {g p : ι → R} {K : Submodule Y.Λ Y.Amb} (le : K ≤ Y.Γ T)
    (h : ∀ ζ ∈ K, ∃ ξ : ι → Y.Amb, (∀ j, ξ j ∈ Y.Γ (t j)) ∧ ∑ j, g j • ξ j = 0 ∧ ∑ j, p j • ξ j = ζ) :
    ∃ b : ι → R, (∀ j, b j ∈ sec R (t j)) ∧ ∑ j, g j * b j = 0 ∧ Y.len K ≤ ‖∑ j, p j * b j‖ * Y.len (Y.Γ T) := by
  obtain ⟨⟨b, m, e⟩, -, best⟩ := exists_pareto (P := {b : ι → R // (∀ j, b j ∈ sec R (t j)) ∧ ∑ j, g j * b j = 0}) (fun b (_ : Unit) => ‖∑ j, p j * b.1 j‖) 1
    (fun _ => ⟨fun _ => norm_nonneg _, fun _ => GaussianFoundations.Laurent.rank_le_one _⟩) (fun b => by
      obtain ⟨L, m, x, y, z, n⟩ := ((eventually_all.2 fun j => Y.lim_sec fun n => (b n).2.1 j).and <| (Y.lim_sum g (b · |>.1)).and <|
        (Y.lim_sum p (b · |>.1)).and <| (Y.lim_const 0).and <| Y.lim_norm fun n => ∑ j, p j * (b n).1 j).exists
      exact ⟨⟨_, m, x.symm.trans (by simpa only [(b _).2.2])⟩, fun _ => y ▸ n⟩) ⟨0, by simp⟩
  refine ⟨b, m, e, Y.len_le_rank le fun ζ k => ?_⟩
  obtain ⟨q, reg⟩ := OpField.regular (∑ j, p j * b j)
  obtain ⟨ξ, x, y, rfl⟩ := h ζ k
  refine ⟨q • ∑ j, p j • ξ j, trivial, by_contra fun n => ?_⟩
  obtain ⟨b', m', e', ne⟩ := strong.kernel (p := fun j => (1 - (∑ j, p j * b j) * q) * p j) x y <| by
    simp only [mul_smul _ (p _), ← Finset.smul_sum]; rw [sub_smul, one_smul, mul_smul]; exact sub_ne_zero.2 (Ne.symm n)
  obtain ⟨c, const, ⟨u, d⟩, v, d'⟩ := exists_gcd (∑ j, p j * b j) (∑ j, p j * b' j)
  have sum (g : ι → R) : ∑ j, g j * (b j + b' j * c) = ∑ j, g j * b j + (∑ j, g j * b' j) * c := by
    simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, Finset.sum_mul]
  replace best := best ⟨fun j => b j + b' j * c, fun j => add_mem (m j) (mul_const_mem (m' j) const), by simp only [sum, e, e', zero_mul, add_zero]⟩
  simp only [sum, mul_assoc _ (p _), ← Finset.mul_sum] at best ne
  generalize ∑ j, p j * b j + (∑ j, p j * b' j) * c = z at d d' best
  generalize ∑ j, p j * b j = y at d best ne reg
  refine ne ?_
  rw [d', ← mul_assoc, norm_le_zero_iff (a := (1 - y * q) * z) |>.1, zero_mul]
  rw [rank_one_sub_mul (by rw [← mul_assoc, reg]) (y := u * q) (by rw [← mul_assoc, ← d]), rank_mul_quasi reg]
  exact sub_nonpos.2 (best (fun _ => (congrArg _ d).trans_le (rank_mul_le_left ..)) ())

theorem exists_preimage (c : e ∈ consts R) (a : R) (f : ι → R) (t : ι → ℝ) (δ : ℝ) : ∃ τ ∈ sec R δ, ∃ b : ι → R, (∀ j, b j ∈ sec R (t j)) ∧
    a * (e * τ) = ∑ j, f j * b j ∧ Y.len (Y.im e δ) - (Y.G (Y.im (a * e) δ) (⨆ j, Y.im (f j) (t j))).toReal ≤ ‖e * τ‖ * Y.len (Y.Γ δ) := by
  have sub : Y.im e δ ≤ Y.Γ δ := by simpa using Y.im_le (const_mem c) δ
  obtain ⟨b, m, eq, l⟩ := exists_long strong (ι := Option ι) (t := (·.elim δ t)) (g := (·.elim (-(a * e)) f)) (p := (·.elim e 0))
    (K := Y.im e δ ⊓ (⨆ j, Y.im (f j) (t j)).comap (Y.act a)) (inf_le_left.trans sub) <| by
      rintro _ ⟨⟨ξ, x, rfl⟩, y⟩
      obtain ⟨μ, eq⟩ := (Submodule.mem_iSup_finset_iff_exists_sum (s := .univ) (fun j => Y.im (f j) (t j)) (a • e • ξ)).1 (by simpa using y)
      choose ζ m k using fun j => Y.mem_times.1 (μ j).2
      exact ⟨(·.elim ξ ζ), Option.rec x m, by simp [k, eq, mul_smul], by simp⟩
  refine ⟨b none, m none, (b <| some ·), fun j => m j, by simpa [neg_add_eq_zero, mul_assoc] using eq, le_trans ?_ (by simpa using l)⟩
  rw [Space.im.eq_1 _ (a * e), Y.times_mul, Space.times.eq_1 _ a, Y.G.map_left, ← Y.G.self_inf, sub_le_iff_le_add, ← Y.len_sup (inf_le_left.trans sub) sub,
    sup_eq_right.2 inf_le_left]

theorem exists_factor {f : ι → R} (pos : 0 < Y.len (Y.Γ δ)) (p : 0 ≤ η) (h : Y.G (Y.im a δ) (⨆ j, Y.im (f j) (t j)) ≤ .ofReal (η * Y.len (Y.Γ δ))) :
    ∃ τ ∈ sec R δ, 1 - η ≤ ‖τ‖ ∧ ∃ b : ι → R, (∀ j, b j ∈ sec R (t j)) ∧ a * τ = ∑ j, f j * b j := by
  obtain ⟨τ, s, b, m, e, l⟩ := exists_preimage strong (one_mem _) a f t δ
  simp only [one_mul, mul_one, Space.im, Y.times_one] at e l
  exact ⟨τ, s, le_of_mul_le_mul_right (by linarith [ENNReal.toReal_le_of_le_ofReal (by positivity) h]) pos, b, m, e⟩

end FormsAsCovers.Blur
