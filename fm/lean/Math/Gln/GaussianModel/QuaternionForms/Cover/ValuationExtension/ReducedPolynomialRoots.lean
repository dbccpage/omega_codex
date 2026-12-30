import Gln.GaussianModel.QuaternionForms.Cover.ValuationExtension.ConjugateSums
import Gln.GaussianModel.QuaternionForms.Specialisation.Points.Results
import Gln.GaussianModel.QuaternionForms.Rings.TensorPowers
import Gln.GaussianModel.Foundations.Nullstellensatz.MeanField.Main
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Ultrapower

noncomputable section
namespace QuaternionForms.Extend
open GaussianFoundations GaussianFoundations.Laurent Set Function Filter Topology

variable {F L E Δ : Type} [CField F] [OpField L] [OpField E] [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ] [CompactSpace Δ]
  {ρ : OpAction Δ L} {φ : F →ₒ L} {x y a : L} {b : E}

scoped instance pairAction : MulSemiringAction 𝔖 (L × E) where
  smul_one _ := by ext <;> simp
  smul_mul _ _ _ := by ext <;> simp

@[simp] theorem sub_smul (g : 𝔖) : sub (g • x) = g • sub x := by simp [sub]; rfl

theorem sub_mul_of_apart (h : x ⫫ y) : sub (x * y) = sub x ⊓ sub y :=
  eq_of_le_of_rk_le (le_inf (by simp) (by simp [h.commute.eq])) <| by
    rw [Converse.rk_inf ((h.of (y := sub x) fun g e => by rw [← sub_smul, e]).symm.of fun g e => by rw [← sub_smul, e])]
    simp [h.rank_mul, mul_comm]

theorem exists_of_fixed (o : ρ.Over φ) {X : (lin L).Sub Unit} (h : ρ.toAction.fixed X) : ∃ p : Entire F, p * p = p ∧ sub (φ p) = X := by
  rw [OpAction.over_iff.1 o, Galois.SitedFieldEmbedding.range_apply, sub_surjective.exists] at h
  obtain ⟨x, rfl⟩ := h
  obtain ⟨p, m, e, ⟨c, d⟩, -⟩ := exists_entire_idem x
  exact ⟨.mk p m, CSubring.Ty.ext (show p * p = p by nth_rw 2 [d]; rw [← mul_assoc, e, d]),
    by rw [← toLin_sub]; exact congrArg _ (le_antisymm (sub_le_sub.2 ⟨c, d⟩) (sub_le_sub.2 ⟨x, e.symm⟩))⟩

variable (φ) in
def IsRoot (β : Entire F →ᵣ E) (a : L) (b : E) : Prop := ∀ ⦃m q⦄, IsPow (a, b) m q → ∀ f : Entire F, φ f * q.1 = 0 → β f * q.2 = 0

theorem exists_root (o : ρ.Over φ) (z : Special F E) (a : L) :
    ∃ (E' : Type) (_ : OpField E') (j : E →ₒ E') (b : E'), ‖a‖ ≤ ‖b‖ ∧ IsRoot φ (j.toNHom.comp z.hom) a b := by
  obtain ⟨S, c, l⟩ := exists_lies (sub a)
  obtain ⟨P, rfl, -⟩ := Nullstellensatz.exists_spins c countable_empty
  change On _ (sub a) at l
  choose p idem span using fun d => exists_of_fixed o (ρ.toAction.fixed_span (A := P.power (sub a) d))
  have rich := (Products.out (L := lin E)).rich
  obtain ⟨Ω, X, flat, ⟨l', solves⟩, lim, -⟩ := Nullstellensatz.theoremA (lin E) rich P (fun d => z.point (sub (p d : F))) fun d _ => z.point.on <|
    Lies.of (y := sub (p d : F)) (ρ.toAction.on_span (V := univ) (P.on_power l d)) fun g e =>
      φ.toLin.eq_iff.1 (by rw [← Converse.perm_eq, Galois.SitedFieldEmbedding.map_perm, toLin_sub, span]; exact e)
  have big : ‖a‖ ≤ rk X := ge_of_tendsto lim <| (eventually_ne_atTop 0).mono fun m n => by
    rw [← Real.pow_rpow_inv_natCast (norm_nonneg a) n, ← rk_sub, ← P.rk_power l]
    refine Real.rpow_le_rpow (rk_nonneg _) ?_ (by positivity)
    calc _ ≤ rk (φ.toLin (P.hilbert (fun d => sub (p d : F)) m)) := rk_mono ?_
      _ = rk (z.point (P.hilbert (fun d => sub (p d : F)) m)) := by simp
      _ ≤ _ := rk_mono (Finset.le_inf fun d i => Finset.le_inf fun π k => ?_)
    · simp only [Nullstellensatz.Spins.hilbert, Hom.map_finsetInf, Galois.SitedFieldEmbedding.map_perm, toLin_sub, span]
      refine Finset.le_inf fun d i => Finset.le_inf fun π _ => le_trans ?_ ((perm _).mono (ρ.toAction.self_le_span (mem_univ _)))
      rw [Nullstellensatz.Spins.power.eq_1 P _ d, Hom.map_finsetInf]
      exact Finset.le_inf fun n k => (P.power_le _ ((Nullstellensatz.Spins.ofFin_lt π).2 (by grind))).trans (P.move_copy l _ n).ge
    · rw [← z.point.map_perm]; exact z.point.mono (P.hilbert_le _ i π)
  obtain ⟨K, _, _, _, ⟨i⟩⟩ := exists_products (flat.same.rich rich)
  replace i := (toOp (Op K)).toSitedFieldEmbedding.comp i
  obtain ⟨j, hj⟩ := OpHom.exists_toLin (i.comp Ω.j)
  obtain ⟨b, hb⟩ := sub_surjective (i X)
  refine ⟨_, _, j, b, by simpa [← rk_sub (x := b), hb] using big, fun m q w f zero => ?_⟩
  replace l' := hb ▸ i.on l'
  obtain ⟨g, e⟩ : ∃ g : 𝔖, g • (sub q.1, sub q.2) = (P.power (sub a) m, P.power (sub b) m) := by
    clear zero
    induction w with
    | zero => exact ⟨1, by simp [sub]⟩
    | @succ m q h _ k ih =>
      obtain ⟨g, e⟩ := ih
      have f (q : L × Op K) (g : 𝔖) (e : g • q = q) : g • (sub q.1, sub q.2) = (sub q.1, sub q.2) := by
        conv_rhs => rw [← e]
        simp
      obtain ⟨s, e₁, e₂⟩ := ((k.of (f _)).symm.of (f _)).symm.exists_glue (g := g) (h := P.move (.swap 0 m) * h⁻¹) <| by
        rw [e]
        simp only [Prod.smul_mk, sub_smul, mul_smul, inv_smul_smul]
        exact ⟨_, lies_prod.2 ⟨P.on_power l m, P.on_power l' m⟩, lies_prod.2 ⟨P.on_compl (P.on_copy l m), P.on_compl (P.on_copy l' m)⟩⟩
      rw [e] at e₁
      obtain ⟨x, y⟩ := q
      simp only [Prod.smul_mk, prod_apart, apart_prod, sub_smul, mul_smul, inv_smul_smul, Prod.mk.injEq] at k e₁ e₂
      exact ⟨s, by simp [sub_mul_of_apart k.1.1, sub_mul_of_apart k.2.2, P.power_succ, e₁, e₂, Converse.perm_eq]⟩
  simp only [Prod.smul_mk, Prod.mk.injEq, ← sub_smul] at e
  have kills : g • f * p m = 0 := by
    have mem (x : L) w : w ∈ (toOp L x).ker ↔ x * w () = 0 := Op.mem_ker
    have : sub (φ (p m)) ≤ (toOp L (φ ↑(g • f))).ker := by
      rw [span, Galois.Action.span_le_iff, ← e.1]
      intro d _ w h
      rw [OpAction.toAction_apply, toLin_sub] at h
      obtain ⟨c, h : _ * c = _⟩ := Op.mem_range.1 h
      rw [mem, ← h, ← mul_assoc, ← o.fixes d⁻¹, ← map_mul, CSubring.Ty.coe_smul, map_smul, ← smul_mul', zero]; simp
    exact CSubring.Ty.ext (φ.injective (by simpa using (mem _ fun _ => φ (p m)).1 (this (Op.mem_range.2 ⟨1, mul_one _⟩))))
  have value : z.point (sub (p m : F)) = sub (z (p m)) := z.isPoint_point.range_eq (by simp) (congrArg CSubring.Ty.val (idem m))
  obtain ⟨c, h⟩ : j.toNHom.comp z.hom (p m) ∣ g • q.2 := by
    change j (z (p m)) ∣ _
    rw [← sub_le_sub, e.2, ← toLin_sub, hj, hb, ← P.map_power, ← value]
    obtain rfl | n := m.eq_zero_or_pos
    · have : sub (p 0 : F) = ⊤ := top_unique (φ.toLin.le_iff.1 (by simpa [span, Lax.map_top] using ρ.toAction.self_le_span (A := (⊤ : (lin L).Sub Unit)) (mem_univ _)))
      simp [this]
    · exact i.mono (solves m n)
  rw [← smul_eq_zero_iff_eq g, smul_mul', h, ← mul_assoc, ← map_smul, ← map_mul, kills, map_zero, zero_mul]

theorem exists_polynomial (o : ρ.Over φ) {O : Set Δ} (h : O ∈ 𝓝 1) :
    ∃ N : ℝ, ∀ y : L, ∃ p : Entire F, ‖(p : F)‖ ≤ N * ‖y‖ ∧ ∀ x, (∀ d ∈ O, y ∣ ρ d x) → φ p * x = x := by
  obtain ⟨s, cover⟩ := CompactSpace.elim_nhds_subcover (fun d : Δ => (d * ·⁻¹) ⁻¹' O) fun d =>
    Continuous.tendsto' (f := (d * ·⁻¹)) (by fun_prop) d 1 (by simp) h
  refine ⟨s.card, fun y => ?_⟩
  obtain ⟨A, cl, le⟩ := Galois.exists_sum sub {x | ∀ d ∈ O, y ∣ ρ d x}
  obtain ⟨p, i, e⟩ := exists_of_fixed o (ρ.toAction.fixed_span (A := A))
  have : sub (φ p) ≤ s.sup fun d => sub (ρ d⁻¹ y) := e.trans_le <| ρ.toAction.span_le_iff.2 fun g n => by
    obtain ⟨d, i, j⟩ := mem_iUnion₂.1 (cover.ge n)
    refine Finset.le_sup_of_le i (closure_minimal ?_ (isClosed_le (ρ.toAction g).continuous continuous_const) cl)
    rintro _ ⟨t, l, rfl⟩
    simpa using fun x m => show ρ d⁻¹ y ∣ ρ g⁻¹ x by simpa [ρ.mul_apply] using map_dvd (ρ d⁻¹) (l (Finset.mem_coe.2 m) _ j)
  refine ⟨p, by simpa using (rk_mono this).trans (Finset.apply_sup_le_sum (f := rk) rk_bot (rk_sup_le _ _) s), fun x m => ?_⟩
  obtain ⟨c, rfl⟩ := sub_le_sub.1 ((le x m).trans ((ρ.toAction.self_le_span (mem_univ _)).trans e.ge))
  rw [← mul_assoc, ← map_mul, ← CSubring.Ty.coe_mul, i]

theorem IsRoot.rank_le {β : Entire F →ᵣ E} (root : IsRoot φ β a b) (o : ρ.Over φ) {κ : Type} [Fintype κ] (f : κ → Entire F) (g : κ → 𝔖) (r : κ → E)
    (h : ∀ᶠ d in 𝓝 1, ∀ k, y ∣ ρ d (φ (f k) * g k • a)) : ‖∑ k, β (f k) * g k • b * r k‖ ≤ ‖y‖ := by
  obtain ⟨O, n, h⟩ := h.exists_mem
  obtain ⟨N, poly⟩ := exists_polynomial o n
  generalize hc : ∑ k, β (f k) * g k • b * r k = c
  have powers m : ∃ (ι : Type) (_ : Fintype ι) (f : ι → Entire F) (A : ι → L) (B r : ι → E) (Y : L), ‖Y‖ = ‖y‖ ^ m ∧
      ‖∑ i, β (f i) * B i * r i‖ = ‖c‖ ^ m ∧ ∀ i, IsPow (a, b) m (A i, B i) ∧ ∀ d ∈ O, Y ∣ ρ d (φ (f i) * A i) := by
    induction m with
    | zero => exact ⟨Unit, inferInstance, 1, 1, 1, 1, 1, by simp, by simp, fun _ => ⟨.zero, by simp⟩⟩
    | succ m ih =>
      obtain ⟨ι, _, f', A, B, r', Y, nY, nC, w⟩ := ih
      obtain ⟨s, ap⟩ := exists_apart_copy (y, c, fun k => (f k, g k • a, g k • b, r k)) (Y, ∑ i, β (f' i) * B i * r' i, fun i => (f' i, A i, B i, r' i))
      simp only [Prod.smul_mk, prod_apart] at ap
      have far i k := ((apart_prod.1 (apart_prod.1 ap.2.2).2).2.apply k).symm.apply i
      have far' i := (apart_prod.1 (apart_prod.1 ap.1).2).2.symm.apply i
      simp only [Pi.smul_apply, Prod.smul_mk, prod_apart, apart_prod] at far far' ap
      refine ⟨ι × κ, inferInstance, fun i => f' i.1 * s • f i.2, fun i => A i.1 * s • g i.2 • a, fun i => B i.1 * s • g i.2 • b,
        fun i => r' i.1 * s • r i.2, Y * s • y, by rw [ap.1.1.symm.rank_mul, nY, rank_smul, pow_succ], ?_, fun (i, k) => ?_⟩
      · rw [pow_succ, ← nC, ← rank_smul s c, ← ap.2.1.2.1.symm.rank_mul, ← hc, Finset.smul_sum, Finset.sum_mul_sum, Fintype.sum_prod_type]
        congr! 3 with i - k
        obtain ⟨⟨-, -, _, _⟩, -, ⟨-, -, -, _⟩, -⟩ := far i k
        rw [smul_mul', smul_mul', ← map_smul, (show r' i ⫫ β (s • f k) * s • g k • b by apart).commute.mul_mul_mul_comm,
          (show B i ⫫ β (s • f k) by apart).commute.mul_mul_mul_comm, map_mul]
      obtain ⟨⟨-, _, -⟩, ⟨-, _, _, -⟩, ⟨-, _, _, -⟩, -⟩ := far i k
      obtain ⟨_, _, -⟩ := far' i
      refine ⟨by simpa [mul_smul] using (w i).1.succ (s * g k) (by simp only [mul_smul, Prod.smul_mk]; exact .prod (by apart) (by apart)), fun d m => ?_⟩
      dsimp only
      rw [CSubring.Ty.coe_mul, map_mul φ, (show φ ↑(s • f k) ⫫ A i by apart).commute.mul_mul_mul_comm, CSubring.Ty.coe_smul, map_smul, ← smul_mul',
        map_mul, map_smul]
      refine dvd_trans ?_ (mul_dvd_mul_left _ (map_dvd (MulSemiringAction.toRingHom 𝔖 L s) (h d m k)))
      change _ ∣ _ * s • y
      rw [(show ρ d (φ (f' i) * A i) ⫫ s • y by apart).commute.eq, ← ap.1.1.commute.eq]
      exact mul_dvd_mul_left _ ((w i).2 d m)
  have le m : ‖c‖ ^ m ≤ N * ‖y‖ ^ m := by
    obtain ⟨ι, _, f, A, B, r, Y, nY, nC, w⟩ := powers m
    obtain ⟨p, l, e⟩ := poly Y
    have k i : β p * (β (f i) * B i * r i) = β (f i) * B i * r i := by
      have := root (w i).1 (p * f i - f i) (by simp [sub_mul, mul_assoc, e _ (w i).2])
      simp only [map_sub, map_mul, sub_mul, sub_eq_zero] at this
      simp only [← mul_assoc, this]
    rw [← nY, ← nC, ← Finset.sum_congr rfl fun i _ => k i, ← Finset.mul_sum]
    exact (rank_mul_le_left ..).trans ((β.tp.rank_le p).trans l)
  by_contra! l
  have pos := (norm_nonneg y).trans_lt l
  obtain ⟨m, k⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one pos).2 l)).const_mul N).eventually_lt_const (u := 1) (by simp)).exists
  rw [div_pow, ← mul_div_assoc, div_lt_one (by positivity)] at k
  exact k.not_ge (le m)

end QuaternionForms.Extend
