import Gln.GaussianModel.QuaternionForms.Disc.Comparison.RowFiniteMatrices
import Gln.GaussianModel.QuaternionForms.ValuedField.Main

noncomputable section
namespace QuaternionForms.DiscComparison
open GaussianFoundations.Laurent Function Filter MulOpposite
open scoped PowerSeries ENNReal Pointwise

variable {A B k F F' : Type} [Ring A] [Ring B] [OpField k] [VField F] [VField F'] {w : ℝ≥0∞}

section
variable {H : Type*} [FunLike H A B] [RingHomClass H A B] {φ : H} {I : RIdeal A}

theorem mem_push_iff (o : Surjective φ) {b} : b ∈ I.push φ ↔ ∃ a ∈ I, φ a = b := by
  refine ⟨fun m => ?_, fun ⟨a, m, e⟩ => e ▸ RIdeal.mem_push φ m⟩
  refine (RIdeal.push_le φ (K := .mk' (φ '' I) ⟨0, by simp⟩ ?_ ?_)).2 (fun a m => ⟨a, m, rfl⟩) m
  · rintro _ ⟨a, m, rfl⟩ _ ⟨b, n, rfl⟩; exact ⟨a + b, I.add_mem m n, by simp⟩
  · rintro _ ⟨a, m, rfl⟩ b; obtain ⟨b, rfl⟩ := o b; exact ⟨a * b, RIdeal.mul_mem m b, by simp⟩

theorem apply_mem_push (o : Bijective φ) {a} : φ a ∈ I.push φ ↔ a ∈ I := by simp [mem_push_iff o.2, o.1.eq_iff]

end

theorem gauge_eq_mul {G : Gauge Aᵐᵒᵖ} {G' : Gauge Bᵐᵒᵖ} {φ : A →+* B} (o : Surjective φ) (h : ∀ I : RIdeal B, G' ⊤ I = w * G ⊤ (I.pull φ))
    {M : Type} [AddCommGroup M] [Module Bᵐᵒᵖ M] (X Y : Submodule Bᵐᵒᵖ M) : G' X Y = w * G.along φ X Y := by
  let H : Gauge Bᵐᵒᵖ := ⟨fun X Y => w * G.along φ X Y, by simp [Gauge.map_left], by simp [Gauge.sup_left, mul_add],
    fun l => by simp [Gauge.eq_zero _ l], fun l => ENNReal.mul_le_of_forall_lt fun a p b q =>
      let ⟨Z, s, f, t⟩ := Gauge.exists_fg_of_lt _ q; (mul_le_mul' p.le t.le).trans (l Z s f)⟩
  suffices G' = H by rw [this]
  refine Gauge.ext_cyclic fun I => ?_
  have s := (opLinearEquiv Bᵐᵒᵖ (M := B)).surjective
  rw [← G'.comap_eq (f := (opLinearEquiv Bᵐᵒᵖ).toLinearMap) s, ← H.comap_eq (f := (opLinearEquiv Bᵐᵒᵖ).toLinearMap) s, Submodule.comap_top, h]
  exact congrArg _ (G.along_eq_pull le_top fun b _ => (o b).imp fun a e => by simp [e]).symm

theorem map_ser (φ : A →+* B) (ψ : ℕ → A) : (ser ψ).map φ = ser (φ ∘ ψ) := by ext; simp

theorem along_push' {G : Gauge Aᵐᵒᵖ} {G' : Gauge Bᵐᵒᵖ} {φ : A →+* B} (o : Bijective φ) (h : ∀ I : RIdeal B, G' ⊤ I = w * G ⊤ (I.pull φ))
    (I J : RIdeal A⟦X⟧) : G'.along MvPowerSeries.C (I.push (PowerSeries.map φ)) (J.push (PowerSeries.map φ)) = w * G.along MvPowerSeries.C I J := by
  let f : (ℕ → A) →ₛₗ[φ.op] ℕ → B := ⟨⟨(φ ∘ ·), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
  have e (I : RIdeal A⟦X⟧) ψ : f ψ ∈ vecs (I.push (PowerSeries.map φ)) ↔ ψ ∈ vecs I := by
    rw [mem_vecs, mem_vecs, ← apply_mem_push (A := A⟦X⟧) (B := B⟦X⟧) (φ := PowerSeries.map φ) o.comp_left (a := ser ψ), map_ser]; rfl
  rw [along_eq, along_eq, gauge_eq_mul o.2 h, Gauge.along, G.comap_apply f (X := vecs I)]
  · congr 2; exact Submodule.ext (e J)
  · exact fun _ m => Submodule.mem_sup_left ((e ..).2 m)
  · intro ψ m; obtain ⟨ψ, rfl⟩ : ∃ χ, f χ = ψ := o.2.comp_left ψ; exact ⟨ψ, (e ..).1 m, by simp⟩

section
variable [MulSemiringAction 𝔖 A] [MulSemiringAction 𝔖 B] {φ : A →ᵣ B}

theorem series_bijective (o : Bijective φ) : Bijective (φ.series (σ := Unit)) := o.comp_left
theorem push_id (I : RIdeal A⟦X⟧) : I.push (NHom.id A).series = I := Submodule.ext fun _ => apply_mem_push (series_bijective (φ := .id A) bijective_id)

theorem along_push {G : Gauge Aᵐᵒᵖ} {G' : Gauge Bᵐᵒᵖ} (o : Bijective φ) (h : ∀ I : RIdeal B, G' ⊤ I = w * G ⊤ (I.pull φ)) (I J : RIdeal A⟦X⟧) :
    G'.along MvPowerSeries.C (I.push φ.series) (J.push φ.series) = w * G.along MvPowerSeries.C I J := along_push' (φ := φ.toRingHom) o h I J

end

theorem iInf_pull {φ : A →+* B} (o : Surjective φ) {ℓ : A → ℝ≥0∞} {ℓ' : B → ℝ≥0∞} (h : ∀ a, ℓ' (φ a) = w * ℓ a) (p : w ≠ 0) (q : w ≠ ∞)
    (I : RIdeal B) : ⨅ b ∈ I, ℓ' b = w * ⨅ a ∈ I.pull φ, ℓ a := by
  rw [← o.iInf_comp]; simp only [ENNReal.mul_iInf_of_ne p q, h]; rfl

theorem len_push {y : 𝒪 F →ᵣ 𝒪 F'} (o : Bijective y) (p : y.depth ≠ 0) (I J : RIdeal (𝒪 F)⟦X⟧) :
    Len.along MvPowerSeries.C (I.push y.series) (J.push y.series) = y.depth * Len.along MvPowerSeries.C I J :=
  along_push o (fun I => by
    rw [Len_top, Len_top]; exact iInf_pull (φ := y.toRingHom) o.2 (fun _ => y.len_depth (.inl p)) p (y.depth_ne_top_iff.2 o.1) I) I J

theorem rk_push {k' : Type} [OpField k'] {y : k →ᵣ k'} (o : Bijective y) (I J : RIdeal k⟦X⟧) :
    Rk.along MvPowerSeries.C (I.push y.series) (J.push y.series) = Rk.along MvPowerSeries.C I J := by
  refine (along_push o (fun I => ?_) I J).trans (one_mul _)
  simp only [← img_one, img, Rk_span, op_smul_eq_mul, one_mul (_ : k), one_mul (_ : k')]
  exact iInf_pull (φ := y.toRingHom) o.2 (fun a => by rw [rkOf_field, rank_ringHom]; simp) one_ne_zero ENNReal.one_ne_top I

theorem gauge_img (G : Gauge Aᵐᵒᵖ) (θ : k →+* A) {I : RIdeal A} (h : ∀ a, θ a ∈ RIdeal.stab I) (e : k) :
    G (img (θ e)) I = .ofReal ‖e‖ * G ⊤ I := by
  set w := fun a => G (img (θ a)) I
  have mono {x y : k} (l : ‖x‖ ≤ ‖y‖) : w x ≤ w y := by
    obtain ⟨a, b, rfl⟩ := exists_factor l
    exact (G.mono (by simp) (RIdeal.smul_le.2 (h a))).trans (G.smul_le (θ a) _ I)
  have add {x y : k} (i : x * x = x) (j : y * y = y) (p : x * y = 0) (q : y * x = 0) : w (x + y) = w x + w y := by
    have : img (θ (x + y)) = img (θ x) ⊔ img (θ y) := le_antisymm (img_le.2 (mem_img_sup_img.2 ⟨1, 1, by simp⟩))
      (sup_le (img_le_img.2 (map_dvd θ ⟨x, by simp [add_mul, i, q]⟩)) (img_le_img.2 (map_dvd θ ⟨y, by simp [add_mul, j, p]⟩)))
    simp only [w, this, G.sup_left, G.img_left (θ y)]
    congr 2; ext b
    refine ⟨fun m => ?_, Submodule.mem_sup_right (T := I)⟩
    obtain ⟨c, m⟩ := mem_img_sup.1 (RIdeal.mem_colon.1 m)
    simpa [-map_mul, mul_sub, ← mul_assoc, ← map_mul θ, j, q] using h y _ m
  have sum {n} {e : Fin n → k} (o : OrthogonalIdempotents e) (s : Finset (Fin n)) :
      ‖∑ i ∈ s, e i‖ = ∑ i ∈ s, ‖e i‖ ∧ w (∑ i ∈ s, e i) = ∑ i ∈ s, w (e i) := by
    induction s using Finset.cons_induction with
    | empty => simp [w]
    | cons i s m h =>
      have z : (∑ j ∈ s, e j) * e i = 0 := by rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun j l => o.ortho (ne_of_mem_of_not_mem l m)
      simp only [Finset.sum_cons, ← h.1, ← h.2]
      exact ⟨rank_add (o.idem i) o.isIdempotentElem_sum (o.mul_sum_of_notMem m) z, add (o.idem i) o.isIdempotentElem_sum (o.mul_sum_of_notMem m) z⟩
  have between {r s : ℝ} (p : 0 ≤ r) (h : r < s) (l : s ≤ 1) : ∃ x : k, w x = .ofReal ‖x‖ * G ⊤ I ∧ r < ‖x‖ ∧ ‖x‖ < s := by
    obtain ⟨q, a, b⟩ := exists_rat_btwn h
    lift q to ℚ≥0 using mod_cast p.trans a.le
    have : Nonempty (Fin q.den) := ⟨⟨0, q.den_pos⟩⟩
    rw [Rat.cast_nnratCast, NNRat.cast_def] at a b
    obtain ⟨e, u, s, r⟩ := exists_matrix_units k (Fin q.den)
    have o : OrthogonalIdempotents fun i => e i i := ⟨fun i => by simp [IsIdempotentElem, u], fun i j d => by simp [u, d]⟩
    have r' i : w (e i i) = (q.den : ℝ≥0∞)⁻¹ * G ⊤ I := by
      have c j : w (e j j) = w (e i i) := (mono (by simp [r])).antisymm (mono (by simp [r]))
      rw [show G ⊤ I = w 1 by simp [w], ← s, (sum o _).2, Finset.sum_congr rfl fun j _ => c j]
      simp [ENNReal.inv_mul_cancel_left]
    obtain ⟨t, -, c⟩ := Finset.exists_subset_card_eq (s := (.univ : Finset (Fin q.den))) (n := q.num)
      (by simpa using (div_le_one (by simp)).1 (b.le.trans l))
    have n : ‖∑ i ∈ t, e i i‖ = q.num / q.den := by simp [sum o, r, c, div_eq_mul_inv]
    exact ⟨_, by rw [n, ENNReal.ofReal_div_of_pos (by simp)]; simp [sum o, r', c, div_eq_mul_inv, mul_assoc], n ▸ a, n ▸ b⟩
  obtain rfl | n := eq_or_ne e 0
  · simp
  refine le_antisymm (ENNReal.le_mul_of_forall_lt (.inl (by simpa)) (.inl (by simp)) fun a p b q => ?_) (ENNReal.mul_le_of_forall_lt fun a p b q => ?_)
  · obtain l | l := le_total 1 a
    · exact ((G.mono_left le_top).trans q.le).trans (le_mul_of_one_le_left' l)
    have t := ne_top_of_le_ne_top ENNReal.one_ne_top l
    obtain ⟨x, c, r, s⟩ := between (norm_nonneg e) ((ENNReal.ofReal_lt_iff_lt_toReal (norm_nonneg e) t).1 p) (ENNReal.toReal_mono ENNReal.one_ne_top l)
    exact (mono r.le).trans (c.trans_le (mul_le_mul' (ENNReal.ofReal_le_of_le_toReal s.le) q.le))
  · obtain ⟨x, c, r, s⟩ := between a.toReal_nonneg (ENNReal.toReal_lt_of_lt_ofReal p) (rank_le_one e)
    exact ((mul_le_mul' ((ENNReal.lt_ofReal_iff_toReal_lt p.ne_top).2 r).le q.le).trans c.ge).trans (mono s.le)

theorem gauge_img_apart {Z : Type} [NRing Z] (G : Gauge Zᵐᵒᵖ) (θ : k →ᵣ Z) {I : RIdeal Z} {z : Frame} (h : ∀ a, a ⫫ z → θ a ∈ RIdeal.stab I) {e : k}
    (p : e ⫫ z) : G (img (θ e)) I = .ofReal ‖e‖ * G ⊤ I := by
  have mono {x y : k} (p : x ⫫ z) (q : y ⫫ z) (l : ‖x‖ ≤ ‖y‖) : G (img (θ x)) I ≤ G (img (θ y)) I := by
    obtain ⟨a, b, r⟩ := exists_factor l
    obtain ⟨⟨a, b⟩, rfl, s⟩ := (p.prod q).exists_fresh (P := fun a : k × k => x = a.1 * y * a.2) ⟨(a, b), by simp [r]⟩ fun g f a r => by
      simp only [Prod.smul_mk, Prod.mk.injEq] at f; simpa [f] using congrArg (g • ·) r
    exact (G.mono (by simp) (RIdeal.smul_le.2 (h a (prod_apart.1 s).1))).trans (G.smul_le (θ a) _ I)
  refine Eq.trans ?_ (gauge_img G (θ.toRingHom.comp (freshHom z 0)) (fun a => h _ (by simp)) e)
  exact le_antisymm (mono p (by simp) (by simp)) (mono (by simp) p (by simp))

end QuaternionForms.DiscComparison
