import Gln.GaussianModel.Foundations.Moduli.PrimeMultiplicityOne.ApproximateIdentity
import Gln.GaussianModel.Foundations.Moduli.Regular.Main
import Gln.GaussianModel.Foundations.Moduli.Tripod.Tangent

namespace GaussianFoundations.Moduli.Once
open Lin.Sub Filter Topology Sheaf Places MeasureTheory Set GaussianFoundations.Flow SmoothCurve Rules
variable {L : Lin} [World L] [Sheaves L] [Places L] {c : SmoothCurve L} {v : L.Place} {J : L.Place → ℝ} {ψ β : line → ℝ} {a s t ℓ : ℝ}

theorem Turned.spans (T : Turned c J t) (r : c.Regular J) (h : line.HasLength (c.stab v) ℓ) (p : 0 < t) (n : 0 ≤ a) (l : a / Real.exp t + 1 < a) (f : c.square.Fin ψ)
    (q : IsProfile β) (m : mass ψ = 1) (m' : mass β = 1) (near : ∀ θ σ, β θ ≠ 0 → ψ σ ≠ 0 → line.pos θ - line.pos σ ∈ Ico s (s + ℓ)) :
    Spans c v J (strip a 0 ℓ) (c.K 2 ψ) (c.K 2 β) := fun g d => by
  obtain ⟨b, b0, big⟩ := f.adj.1.bdd.exists_ge 0
  have st := T.stable h p n l (add_nonneg n b0)
  rw [← part_strip h (add_nonneg n b0) s] at st; rw [← part_strip h n s] at st ⊢
  refine tendsto_of_le (by simp) ((∫ v, J v) + 2) fun ε pos => ?_
  obtain ⟨η, η0, η1, small⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η ≤ ε := ⟨min 1 ε, by simpa⟩
  have e : mass ((1 - η) • β) = 1 - η := (integral_const_mul ..).trans (by rw [← mass, m', mul_one])
  have lead := IsRegular.eventually_leading (c := c) (k' := 2) (c.isRegular_place v) d f (profile_strip (s := s) (t := s + ℓ) n)
    (q.smul (sub_nonneg.2 η1)) (profile_strip (s := s) (t := s + ℓ) (add_nonneg n b0)) (fun θ z σ => by
      simp only [Pi.add_apply, strip_apply]; split_ifs with i
      · exact add_le_add le_rfl (big _ ⟨_, rfl⟩)
      · have : ψ (σ * θ⁻¹)⁻¹ = 0 := by_contra fun z' => i (by simpa [line.pos_mul] using near θ _ (right_ne_zero_of_mul z) z')
        simp only [Flow.shift, Flow.adj, this]; simp) (by rw [m, e]; push_cast; linarith) pos
  filter_upwards [lead, st.le pos, corank_van v r] with k lead st deg
  replace lead := lead _ (on_van c v J k)
  simp only [Curve.place_apply, e] at lead
  have total := (excess_mono₃ (le_top (a := val v (c.K k (strip (a + b) s (s + ℓ))))) le_rfl).trans_eq ((Fibres.corank_eq_excess_top _).symm.trans deg)
  set M := part c v J (strip a s (s + ℓ)) k
  have size : rk M - rk (van c v J k) ≤ ε + exc (val v (c.K k (strip (a + b) s (s + ℓ)))) (van c v J k) := by
    have := rk_le_rk_add_excess M (part c v J (strip (a + b) s (s + ℓ)) k)
    rw [exc, ← part]; linarith
  replace lead := lead.trans (excess_mono₃ (inf_le_inf_left _ (left_mono (le_sup_left : _ ≤ M))) (sup_le_sup_left (right_mono ((val v).mono ((perm g).mono
    (c.K_anti (q.smul (sub_nonneg.2 η1)) q (fun z => mul_le_of_le_one_left (q.1 z) (by linarith)) 2)))) _))
  set X := val v (perm g (c.K 2 β)); set Y := val v (c.σ.Γ k (sheaf (perm g (c.K 2 ψ)))) ⊓ M.left (Fin 2)
  have rank {Z : (Fib v).Sub (Fin k)} (o : On c.σ.sites Z) : rk (Z.left (Fin 2) ⊔ X.right _) = k + rk Z := by
    rw [rk_left_sup_right (On.indep o (on_val v (On.image (c.on_K ..) g)) d.symm), Spec.rk_eq, Emb.rk_eq, c.rk_K q, ← mass, m']; norm_num; ring
  have le := rk_mono (sup_le le_sup_left (sup_le (sup_le_sup_right inf_le_right _) (le_sup_of_le_left (left_mono le_sup_right))) :
    M.left (Fin 2) ⊔ (Y ⊔ X.right _ ⊔ (van c v J k).left _) ≤ M.left (Fin 2) ⊔ X.right _)
  rw [rank (on_part ..)] at le
  change _ ≤ exc Y _ at lead
  rw [exc.eq_1 Y, rank (on_van ..), ← sup_assoc, sup_right_comm] at lead
  rw [exc]; linarith [mul_le_mul small total (exc_nonneg ..) pos.le]

variable [Converges] [Tripod.Theory]

theorem degree_le (rigid : c.Rigid) : ∃ Λ > 0, ∀ (v : L.Place) (ℓ t J), line.HasLength (c.stab v) ℓ → Λ < ℓ → 0 < t → line.real t ∈ c.stab v →
    c.IsAtom Λ t J → ∫ v, J v ≤ Real.exp t / (Real.exp t - 1) * ℓ := by
  obtain ⟨ψ, tame, one, supp⟩ := exists_bump c (r := 1 / 4) (by simp)
  obtain ⟨Λ, rigid⟩ := rigid (c.alg_K 2 (onLine ψ)) 1 one_pos
  refine ⟨|Λ| + 3, by positivity, fun v ℓ t J h long p period A => ?_⟩
  have q := sub_pos.2 (Real.one_lt_exp_iff.2 p)
  refine (div_le_iff₀ h.pos).1 (le_of_forall_gt_imp_ge_of_dense fun a l => (div_le_iff₀ h.pos).2 ?_)
  have n : 0 ≤ a := le_trans (by positivity) l.le
  replace l : a / Real.exp t + 1 < a := by rw [div_lt_iff₀ q] at l; rw [← lt_sub_iff_add_lt, div_lt_iff₀ (Real.exp_pos t)]; linarith
  suffices zero : Nearly (part c v J (strip a 0 ℓ)) (van c v J) by
    refine le_of_forall_pos_le_add fun ε pos => ?_
    obtain ⟨k, l, e⟩ := ((zero.le pos).and (corank_van v A.regular)).exists
    have := (rk_mono le_sup_left).trans (rk_le_rk_add_excess (part c v J (strip a 0 ℓ) k) (van c v J k))
    rw [Spec.rk_eq, c.rk_K (profile_strip n), integral_strip h.pos.le, max_le_iff] at this
    rw [Fibres.corank, Nat.card_fin] at e; linarith [this.1]
  by_contra big
  obtain ⟨Ω, _, _, j, y, E⟩ := exists_eigenvalue v _ A.regular big
  have free : c.Free (|Λ| + 1) (c.place v) := fun ξ i m => by
    obtain ⟨z, e⟩ := h.dvd _ m
    rw [line.pos_real] at e
    have : (1 : ℝ) ≤ z := mod_cast Int.cast_pos.1 (pos_of_mul_pos_left (e ▸ i.1) h.pos.le)
    nlinarith [i.2, h.pos]
  have free' : c.Free (|Λ| + 1) y := (E.free A).mono (by linarith)
  have regular := (c.isRegular_place v).extend j
  obtain ⟨τ, same⟩ := (Tripod.Moved.extend ⟨c.isRegular_place v, _, by positivity, free⟩ j).exists_shift_of_period ⟨E.isRegular, _, by positivity, free'⟩ p
    ((c.sameType_extend j _).periods ▸ period) (E.period A)
  have le : Λ ≤ |Λ| + 1 := by linarith [le_abs_self Λ]
  obtain ⟨ξ, near⟩ := rigid Ω _ _ (fun _ _ C k => by simpa [c.tr_const k] using E.const C k) regular (E.isRegular.shift τ) ((free.mono le).extend j)
    ((free'.mono le).shift τ) same
  have m u : mass (line.shift (line.real u) (onLine ψ)) = 1 := (line.integral_shift _).trans (mass_onLine.trans one)
  have r u : rk (c.K 2 (line.shift (line.real u) (onLine ψ))) = 1 := by rw [c.rk_K (tame.profile.shift _), ← mass, m]; norm_num
  have f := (tame.shift (ξ + τ)).fin
  rw [onLine_shift] at f
  have top := E.spans (c.alg_K _ _) (c.finiteHeight_K_of_fin f 2) (c.on_K ..) (c.on_K ..) (by rw [r, r]; norm_num) <|
    (turned A).spans (s := -τ - 1) A.regular h p n l f (tame.profile.shift (line.real ξ)) (m _) (m _) fun θ σ z z' => by
      have i := supp (subset_tsupport ψ z); have i' := supp (subset_tsupport ψ z')
      simp only [line.pos_mul, line.pos_inv, line.pos_real] at i i'
      constructor <;> linarith [i.1, i.2, i'.1, i'.2, abs_nonneg Λ]
  simp only [extend_apply, SmoothCurve.shift_apply, Curve.place_apply, flow, c.tr_tr, ← line.real_add] at near
  rw [← c.K_shift tame.profile, ← c.K_shift tame.profile, dist_comm] at near
  replace top := congrArg rk top
  rw [rk_sup_eq_dist, y.rk_eq (c.alg_K _ _), j.rk_eq, Spec.rk_eq, r, r, rk_top, Nat.card_fin] at top
  push_cast at top; linarith

instance countsOnce : CountsOnce := ⟨fun _ => degree_le⟩

end GaussianFoundations.Moduli.Once
