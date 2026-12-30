import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.ApproximateIsomorphisms
import Gln.GaussianModel.FormsAsCovers.HallTheorem.PigeonholePrinciple

noncomputable section

namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open Finset

section
variable {L : Lin} [Tensor L] [Complete L] [Products L] {ι A : Type} [Fintype A] {S : Set Site} {u : ι → A → Op L} {q q' : A → Op L} {η : ℝ}

theorem exists_copy_off {α : Type*} [MulAction Laurent.Sym α] [Nominal α] (c : S.Countable) (x : α) : ∃ g : Laurent.Sym, Lies Sᶜ (g • x) := by
  obtain ⟨T, t, l⟩ := exists_lies x
  exact (Site.exists_disjoint t c).imp fun g d => (l.image g).mono d.subset_compl_left

variable (o : ∀ x a, Lies S (u x a))
include o

theorem isTuple_mean (i : OrthogonalIdempotents q) (l : ∀ a, Lies Sᶜ (q a)) : IsTuple (∑ a, q a) fun x => ∑ a, u x a * q a := by
  classical
  refine ⟨i.isIdempotentElem_sum, fun x => ?_, by simp [sum_mul_sum, mul_assoc, i.mul_eq]⟩
  simp [((o x _).apart (l _) disjoint_compl_right).commute.eq, sum_mul_sum, ← mul_assoc, i.mul_eq]

variable [Fintype ι] (c : S.Countable)
include c

theorem nearIso_mean (i : OrthogonalIdempotents q) (i' : OrthogonalIdempotents q') (l : ∀ a, Lies Sᶜ (q a)) (l' : ∀ a, Lies Sᶜ (q' a)) :
    NearIso (∑ a, |‖q a‖ - ‖q' a‖|) (∑ a, q a) (∑ a, q' a) (fun x => ∑ a, u x a * q a) fun x => ∑ a, u x a * q' a := by
  classical
  have this a : ∃ θ, Lies Sᶜ θ ∧ min ‖q a‖ ‖q' a‖ ≤ ‖q' a * θ * q a‖ := by
    obtain ⟨e, ii, r⟩ := exists_idempotent (Op L) (r := min ‖q a‖ ‖q' a‖) (by positivity) (inf_le_left.trans (rank_le_one _))
    obtain ⟨x, y, h⟩ := exists_factor (r.trans_le inf_le_left)
    obtain ⟨x', y', h'⟩ := exists_factor (r.trans_le inf_le_right)
    obtain ⟨g, f, k⟩ := (lies_prod.2 ⟨l a, l' a⟩).exists_copy c (Nominal.lies (y' * x))
    rw [Prod.smul_mk, Prod.mk.injEq] at f
    refine ⟨_, k, r ▸ ?_⟩
    rw [← f.1, ← f.2, ← smul_mul', ← smul_mul', rank_smul]
    exact le_of_eq_of_le (congrArg _ (by rw [← ii, ← congr($h' * $h)]; noncomm_ring)) (rank_mul_le_mid x' _ y)
  choose θ k r using this
  have corner a : q' a * (q' a * θ a * q a) * q a = q' a * θ a * q a := by simp only [← mul_assoc, (i'.idem a).eq]; simp only [mul_assoc, (i.idem a).eq]
  refine ⟨∑ a, q' a * θ a * q a, ?_, ?_⟩
  · rw [sum_mul_sum_diag fun a b n => by simp [← mul_assoc, i'.ortho n], sum_mul_sum_diag fun a b n => by simp [mul_assoc, i.ortho n]]; simp only [corner]
  rw [norm_sum_blocks i i' corner, norm_sum_orth i, norm_sum_orth i', sum_eq_zero (s := univ (α := ι)) fun x _ => ?_]
  · simp only [add_zero, ← sum_sub_distrib, ← sum_add_distrib]; exact sum_le_sum fun a _ => by have := r a; grind
  have m a {z} (l : Lies Sᶜ z) := ((o x a).apart l disjoint_compl_right).commute (R := Op L)
  have e a b : q' a * θ a * q a * (u x b * q b) = u x b * q' a * θ a * (q a * q b) := by
    rw [← (((m b (l' a)).mul_right (m b (k a))).mul_right (m b (l a))).left_comm]; simp only [mul_assoc]
  have e' a b : u x a * q' a * (q' b * θ b * q b) = u x a * (q' a * q' b) * θ b * q b := by simp only [mul_assoc]
  simp [sum_mul_sum, e, e', i.mul_eq, i'.mul_eq]

theorem exists_constants {R : Type} [OpField R] (h : Hall.Relation S u η) (small : η ≤ 1) (I : R →ₒ Op L) :
    ∃ e : Bool → A → R, (∀ b, CompleteOrthogonalIdempotents (e b)) ∧ (∀ b a, Lies Sᶜ (e b a)) ∧ (∀ b a, h.side a ≠ b → e b a = 0) ∧
      NearIso ((3 + Fintype.card ι) * η) 1 1 (fun x => ∑ a, I (e true a) * u x a) fun x => ∑ a, I (e false a) * u x a := by
  classical
  let σ b := ‖∑ a, h.q b a‖
  have near b b' : σ b - ‖h.Φ b'‖ < η * σ true := by
    have := norm_sub_norm_le (∑ a, h.q b a) (h.Φ (!b) * h.Φ b); rw [norm_sub_rev] at this
    have : ‖h.Φ (!b) * h.Φ b‖ ≤ ‖h.Φ b'‖ := by cases b <;> cases b' <;> first | exact rank_mul_le_left .. | exact rank_mul_le_right ..
    linarith [h.inverse b]
  have le b : ‖h.Φ b‖ ≤ σ b := h.corner b ▸ rank_mul_le_right ..
  have pos b : 0 < σ b := by nlinarith [near true b, le b, norm_nonneg (∑ a, h.q true a)]
  let y b x := ∑ a, u x a * h.q b a
  have iso : NearIso ((2 + Fintype.card ι) * η * σ true) (∑ a, h.q true a) (∑ a, h.q false a) (y true) (y false) := ⟨_, h.corner true, by
    have := sum_le_sum (s := univ) fun x _ => (h.comm true x).le
    simp only [sum_const, card_univ, nsmul_eq_mul, Bool.not_true] at this; linarith [near true true, near false true]⟩
  obtain ⟨m, big⟩ := exists_nat_gt (σ true)⁻¹
  have p1 := pos true; have p2 := pos false
  have m0 : (0 : ℝ) < m := big.trans' (by positivity)
  obtain ⟨U, cu, lu⟩ := exists_lies (((∑ a, h.q true a, ∑ a, h.q false a), y true, y false), h.q)
  obtain ⟨d, di, dr, ld⟩ : ∃ d : Op L, d * d = d ∧ ‖d‖ = (σ true)⁻¹ / m ∧ Lies (U ∪ S)ᶜ d := by
    obtain ⟨d, i, r⟩ := exists_idempotent (Op L) (by positivity) ((div_le_one m0).2 big.le)
    obtain ⟨g, l⟩ := exists_copy_off (cu.union c) d
    exact ⟨_, by rw [← smul_mul', i], by rw [rank_smul, r], l⟩
  obtain ⟨a1, a2⟩ := prod_apart.1 (lu.apart ld (Set.disjoint_left.2 fun _ a b => b (.inl a)))
  have this b : ∃ Q : Fin m × A → R, CompleteOrthogonalIdempotents Q ∧ (∀ x, ‖Q x‖ = ‖h.q b x.2‖ * ((σ b)⁻¹ / m)) ∧ ∀ x, Lies Sᶜ (Q x) := by
    have := pos b
    obtain ⟨Q, i, r⟩ := exists_weights R (r := fun x : Fin m × A => ‖h.q b x.2‖ * ((σ b)⁻¹ / m)) (fun _ => by positivity) <| by
      simp only [Fintype.sum_prod_type, ← sum_mul, ← norm_sum_orth (h.idem b), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, σ] at this ⊢; field_simp
    obtain ⟨g, l⟩ := exists_copy_off c Q
    exact ⟨g • Q, i.map (MulSemiringAction.toRingHom _ R g), by simpa using r, l.apply⟩
  choose Q qi qr ql using this
  have oi b t : OrthogonalIdempotents fun a => I (Q b (t, a)) := ((qi b).1.map I.toRingHom).embedding (.sectR t A)
  have ol b t a := I.lies_iff.2 (ql b (t, a))
  have ci b : OrthogonalIdempotents (h.q b · * d) := OrthogonalIdempotents.iff_mul_eq.2 fun s t => by
    rw [((a2.apply b).apply t).commute.symm.mul_mul_mul_comm, di, (h.idem b).mul_eq]; split <;> simp
  have cl b a : Lies Sᶜ (h.q b a * d) := (lying _ _).mul_mem (h.lies b a) (ld.mono fun _ a b => a (.inr b))
  have mid := iso.times di a1
  simp only [y, sum_mul, mul_assoc (u _ _)] at mid
  have orth b : Pairwise fun s t => (∑ a, I (Q b (s, a))) * ∑ a, I (Q b (t, a)) = 0 := fun s t n => by
    simp only [sum_mul_sum, ← map_mul, (qi b).mul_eq]; simp [n]
  have all := NearIso.sum (η := (3 + Fintype.card ι) * η / m) (fun t => (((nearIso_mean o c (oi true t) (ci true) (ol _ _) (cl _)).trans mid
    (ci true).isIdempotentElem_sum).trans (nearIso_mean o c (ci false) (oi false t) (cl _) (ol _ _)) (ci false).isIdempotentElem_sum).mono ?_)
    (fun t => isTuple_mean o (oi _ t) (ol _ t)) (fun t => isTuple_mean o (oi _ t) (ol _ t)) (orth _) (orth _)
  rotate_left
  · simp only [I.rank_map, qr, ((a2.apply _).apply _).rank_mul, dr, sub_self, abs_zero, sum_const_zero, zero_add]
    simp only [← mul_sub, abs_mul, abs_norm, ← sum_mul, ← norm_sum_orth (h.idem _)]
    have : |σ false - σ true| ≤ η * σ true := abs_le.2 ⟨by linarith [near true false, le false], by linarith [near false true, le true]⟩
    rw [← sub_div, inv_sub_inv p1.ne' p2.ne', div_div, abs_div, abs_of_pos (a := _ * _) (by positivity)]
    grw [this]; change _ + σ false * _ ≤ _; exact le_of_eq (by field_simp; ring)
  refine ⟨fun b a => ∑ t, Q b (t, a), fun b => ⟨OrthogonalIdempotents.iff_mul_eq.2 fun a a' => ?_, ?_⟩,
    fun b a => (lying R _).sum_mem fun _ _ => ql .., fun b a n => sum_eq_zero fun t _ => norm_eq_zero.1 (by simp [qr, h.zero n]), ?_⟩
  · split <;> simp [sum_mul_sum, (qi b).mul_eq, ‹_›]
  · rw [← Fintype.sum_prod_type_right, (qi b).complete]
  have one b : ∑ t, ∑ a, I (Q b (t, a)) = 1 := by simp only [← map_sum, ← Fintype.sum_prod_type, (qi b).complete, _root_.map_one]
  have mean b x : ∑ t, ∑ a, u x a * I (Q b (t, a)) = ∑ a, I (∑ t, Q b (t, a)) * u x a := by
    rw [sum_comm]; simp only [map_sum, sum_mul, ((o x _).apart (ol b _ _) disjoint_compl_right).commute.eq]
  simpa only [one, mean, Fintype.card_fin, mul_div_cancel₀ _ m0.ne'] using all

end

theorem exists_constant_relation (c : ℝ) (ι : Type) [Fintype ι] {η : ℝ} (pos : 0 < η) : ∃ n : ℕ,
    ∀ {R : Type} [OpField R] {F : Lin} [Tensor F] [Complete F] [Maass.IsRich F], RamanujanBound.HardWith F c →
    ∀ i : R →+* Op F, (∀ (g : Laurent.Sym) x, i (g • x) = g • i x) → (∀ x, ‖i x‖ = ‖x‖) →
    ∀ {S : Set Site}, S.Countable → ∀ u : ι → Fin n → Op F, (∀ x a, Lies S (u x a)) →
      ∃ (side : Fin n → Bool) (e : Bool → Fin n → R), (∀ b, CompleteOrthogonalIdempotents (e b)) ∧ (∀ b a, Lies Sᶜ (e b a)) ∧
        (∀ b a, side a ≠ b → e b a = 0) ∧ NearIso η 1 1 (fun x => ∑ a, i (e true a) * u x a) fun x => ∑ a, i (e false a) * u x a := by
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt pos (3 + Fintype.card ι)
  refine (Hall.exists_relation c ι (lt_min p one_pos)).imp fun n rel R _ F _ _ _ hard i smul rank S s u o => ?_
  obtain ⟨K, _, _, _, j, π, onto, copy, lim⟩ := Hall.exists_ultrapower F
  have : Maass.IsRich K := ⟨Products.out.rich⟩
  obtain ⟨h⟩ := rel (hard.map j) (A := Fin n) (by simp) s fun x a => π fun _ => u x a
  let I : R →ₒ Op K := ⟨π.comp ((Pi.constRingHom ℕ _).comp i), fun g x => (congrArg (fun z => π fun _ => z) (smul g x)).trans (copy g fun _ => i x),
    fun x => (tendsto_nhds_unique (lim fun _ => i x) tendsto_const_nhds).trans (rank x)⟩
  obtain ⟨e, a, b, z, θ, -, l⟩ := exists_constants (fun x a => (o x a).of fun g e => by rw [← copy]; exact congrArg (fun z => π fun _ => z) e) s h inf_le_right I
  obtain ⟨θ, rfl⟩ := onto θ
  have t := (((lim θ).const_sub 1).add ((lim θ).const_sub 1)).add <| tendsto_finsetSum univ fun x _ =>
    lim (θ * (∑ a, (fun _ => i (e true a)) * fun _ => u x a) - (∑ a, (fun _ => i (e false a)) * fun _ => u x a) * θ)
  obtain ⟨m, k⟩ := (t.eventually_le_const (u := η) <| by
    simp only [map_sub, map_mul, map_sum]; rw [norm_one] at l
    exact l.trans_lt (small.trans_le' (by gcongr; exact inf_le_left))).exists
  exact ⟨_, e, a, b, z, θ m, by simp, by simpa [show ‖(1 : Op F)‖ = 1 by simp [← Op.rk_range]] using k⟩

end FormsAsCovers.Tuples
