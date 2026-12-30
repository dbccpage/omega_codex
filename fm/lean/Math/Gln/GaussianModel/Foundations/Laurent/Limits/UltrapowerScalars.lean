import Gln.GaussianModel.Foundations.Laurent.Series.Ultrapower

namespace GaussianFoundations.Laurent
open Set Function Filter Topology MulAction
variable {R ι : Type} [OpField R] [Countable ι] {x a b c e a' b' c' e' : R} {ε : ℝ}

private structure NearlyAgreeingCopiesVote (x : R) (ε : ℝ) (a b c e : R) : Prop where
  mem : a ∈ orbit Sym x ∧ b ∈ orbit Sym x ∧ c ∈ orbit Sym x
  agree : b * (1 - e) = c * (1 - e)
  small : ‖e‖ ≤ ε
  third : a ⫫ e
  two : b ⫫ c

private theorem NearlyAgreeingCopiesVote.copy (v : NearlyAgreeingCopiesVote x ε a b c e) (g : Sym) : NearlyAgreeingCopiesVote x ε (g • a) (g • b) (g • c) (g • e) :=
  ⟨by simp only [mem_orbit_of_mem_orbit, v.mem, and_self], by simpa [smul_sub] using congr(g • $v.agree), by simpa using v.small, v.third.smul g, v.two.smul g⟩

private theorem exists_quasi (h : a ⫫ b) : ∃ q, a * q * a = a ∧ q ⫫ b := by
  obtain ⟨q, r⟩ := OpField.regular a
  obtain ⟨g, e, s⟩ := h.exists_copy q
  exact ⟨_, by simpa [e] using congr(g • $r), s⟩

private theorem NearlyAgreeingCopiesVote.close (h : ∀ g : Sym, ‖g • x - x‖ ≤ ε) (v : NearlyAgreeingCopiesVote x ε a b c e) (w : NearlyAgreeingCopiesVote x ε a' b' c' e') (s : (a, b, c, e) ⫫ (a', b', c', e')) :
    ‖b * (1 - e) + a * e - (b' * (1 - e') + a' * e')‖ ≤ 4 * ε ^ 2 := by
  obtain ⟨⟨ma, mb, mc⟩, v, l, _, _⟩ := v; obtain ⟨⟨ma', mb', mc'⟩, w, l', _, _⟩ := w
  simp only [apart_prod, prod_apart] at s; casesm* _ ∧ _
  have near {a b} : a ∈ orbit Sym x → b ∈ orbit Sym x → ‖a - b‖ ≤ ε := by
    rintro ⟨g, rfl⟩ ⟨k, rfl⟩; rw [← rank_smul k⁻¹]; simpa [smul_sub, mul_smul] using h (k⁻¹ * g)
  have sq {a b : R} (h : ‖a‖ ≤ ε) (k : ‖b‖ ≤ ε) (c) (s : a ⫫ b := by apart) : ‖a * b * c‖ ≤ ε ^ 2 := by
    grw [rank_mul_le_left, s.rank_mul]; nlinarith [norm_nonneg a, norm_nonneg b]
  have o : e * e' = e' * e := Apart.commute (by apart)
  obtain ⟨q, r, s⟩ := exists_quasi (a := b - b') (b := c - c') (by apart)
  have k : (b - b') * ((1 - e) * (1 - e')) = (c - c') * ((1 - e) * (1 - e')) := by
    linear_combination (norm := noncomm_ring) v * (1 - e') - w * (1 - e) + (c' - b') * o
  replace k : (b - b') * (c - c') * (q * ((1 - e) * (1 - e'))) = (b - b') * ((1 - e) * (1 - e')) := by
    rw [mul_assoc, ← s.commute.left_comm, ← k, ← mul_assoc, ← mul_assoc, r]
  refine le_trans (le_of_eq (congrArg _ ?_)) ((norm_add_le_of_le (norm_add_le_of_le (k ▸ sq (near mb mb') (near mc mc') _) (sq (near mb ma') l' (1 - e)))
    (norm_add_le_of_le (sq (near ma mb') l (1 - e')) (sq (near ma ma') l e'))).trans (by linarith))
  linear_combination (norm := noncomm_ring) (a' - b) * o

theorem exists_nearer_copies (h : ∀ g : Sym, ‖g • x - x‖ ≤ ε) : ∃ y : R, ‖y - x‖ ≤ ε ∧ ∀ g : Sym, ‖g • y - y‖ ≤ 8 * ε ^ 2 := by
  obtain ⟨g, s⟩ := exists_apart_copy x x
  obtain ⟨q, r⟩ := OpField.regular (g • x - x)
  obtain ⟨k, t⟩ := exists_apart_copy x (q * (g • x - x))
  obtain ⟨a, c, e, v⟩ : ∃ a c e, NearlyAgreeingCopiesVote x ε a x c e :=
    ⟨_, _, _, by simp, by linear_combination (norm := noncomm_ring) r, (rank_mul_le_right ..).trans (h g), t, s.symm⟩
  refine ⟨x * (1 - e) + a * e, le_of_eq_of_le (by congr 1; noncomm_ring) ((rank_mul_le_right (a - x) e).trans v.small), fun g => ?_⟩
  obtain ⟨k, s⟩ := exists_apart_copy (a, x, c, e) ((a, x, c, e), g • (a, x, c, e))
  rw [apart_prod] at s
  have := norm_sub_le_norm_sub_add_norm_sub .. |>.trans (add_le_add ((v.copy g).close h (v.copy k) s.2.symm) ((v.copy k).close h v s.1))
  simp only [smul_add, smul_mul', smul_sub, smul_one]; linarith

theorem exists_near_scalar (h : ∀ g : Sym, ‖g • x - x‖ ≤ ε) : ∃ s : Scalar R, ‖algebraMap _ R s - x‖ ≤ 16 * ε := by
  obtain l | l := le_total (1 / 16) ε
  · exact ⟨0, (rank_le_one _).trans (by linarith)⟩
  have p := (norm_nonneg _).trans (h 1)
  choose! y d k using @exists_nearer_copies R _
  let u (n : ℕ) : R := n.rec x fun n x => @y x (ε / 2 ^ n)
  have m (n) : ∀ g : Sym, ‖g • u n - u n‖ ≤ ε / 2 ^ n := by
    induction n with
    | zero => simpa [u]
    | succ n q =>
      refine fun g => (k q g).trans ?_
      rw [pow_succ 2, ← div_div]; nlinarith [div_le_self p (one_le_pow₀ one_le_two (n := n)), show 0 ≤ ε / 2 ^ n by positivity]
  have o (n) : dist (u n) (u (n + 1)) ≤ 2 * ε / 2 / 2 ^ n := by simpa [dist_eq_norm'] using d (m n)
  obtain ⟨z, t⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two o)
  obtain ⟨s, rfl⟩ := exists_scalar fun g => sub_eq_zero.1 <| norm_le_zero_iff.1 <|
    le_of_tendsto_of_tendsto' ((t.const_smul g).sub t).norm ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop ε) (m · g)
  exact ⟨s, dist_eq_norm' x _ ▸ (dist_le_of_le_geometric_two_of_tendsto₀ o t).trans (by linarith)⟩

namespace UltraPower
variable (U : Ultrafilter ι)

noncomputable def mkScalar : (ι → Scalar R) →+* Scalar (UltraPower R U) :=
  ((mk U).comp ((algebraMap (Scalar R) R).compLeft ι)).codRestrict (lying _ ∅) fun s => Lies.of_fixed fun g => by simp; rfl

@[simp] theorem algebraMap_mkScalar (s : ι → Scalar R) : algebraMap _ (UltraPower R U) (mkScalar U s) = mk U fun i => algebraMap _ R (s i) := rfl
@[simp] theorem mkScalar_const (s : Scalar R) : mkScalar U (fun _ => s) = (diag U).scalar s := rfl

theorem mkScalar_eq_iff {s r : ι → Scalar R} : mkScalar U s = mkScalar U r ↔ ∀ᶠ i in U, s i = r i := by
  rw [← (algebraMap _ (UltraPower R U)).injective.eq_iff, algebraMap_mkScalar, algebraMap_mkScalar]
  refine ⟨fun h => (((mk_eq_mk U).1 h).eventually_ne zero_ne_one).mono fun i h => ?_, fun h => mk_congr U (h.mono (by simp))⟩
  contrapose h; rw [← map_sub, rank_scalar (sub_ne_zero.2 h)]

theorem mkScalar_surjective : Surjective (mkScalar (R := R) U) := fun s => by
  obtain ⟨x, e⟩ := mk_surjective U (algebraMap _ (UltraPower R U) s)
  obtain ⟨a, -, l⟩ := (Apart.one (R := R) (z := x)).symm.exists_frame
  obtain ⟨f, rfl⟩ := Frame.exists_hom (a := a) fun g h => l.fixed (forall_mem_range.2 (Frame.smul_eq_iff.1 h))
  obtain ⟨k, o⟩ := exists_apart_copy a a
  have same {b c : Frame} (h : b ⫫ c) (i) : ‖f b i - f c i‖ = ‖k • f a i - f a i‖ := by
    obtain ⟨g, rfl, rfl⟩ := Frame.exists_perm₂ o h; simp [← smul_sub]
  choose r d using fun i => exists_near_scalar (x := f a i) (ε := 2 * ‖k • f a i - f a i‖) fun g => by
    obtain ⟨b, h⟩ := Frame.exists_fresh (a, g • a); rw [apart_prod] at h
    have := norm_sub_le_norm_sub_add_norm_sub (f (g • a) i) (f b i) (f a i)
    rw [same h.1, same h.2.symm] at this; simpa [two_mul]
  have t := (mk_eq_mk U).1 ((smul_mk U k (f a)).symm.trans (e ▸ smul_scalar k s))
  exact ⟨r, Subtype.ext (((mk_eq_mk U).2 (squeeze_zero (fun _ => norm_nonneg _) d (by simpa using (t.const_mul 2).const_mul 16))).trans e)⟩

end UltraPower
end GaussianFoundations.Laurent
