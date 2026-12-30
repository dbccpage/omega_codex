import Gln.GaussianModel.Foundations.MovingDivisors.Defs
import Gln.GaussianModel.Foundations.Places.Values
import Gln.GaussianModel.Foundations.RiemannRoch.Regular
import Gln.GaussianModel.Foundations.Sheaves.Slopes.Bundles

noncomputable section
namespace GaussianFoundations.Integers.Interpolation
open Filter Topology MeasureTheory Sheaf Places
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {J J' B B' V : L.Place → ℝ} {X S : L.Sub Unit} {s ε : ℝ}

def defect (B : L.Place → ℝ) (F : L.Sheaf Unit) : ℝ := height F - rk (sat F) * (∫ v, B v) + lenMod B F

theorem defect_nonneg (h : Integrable B) (F) : 0 ≤ defect B F := by
  unfold defect; linarith [add_le_height h F, hiddenDegree_nonneg F]

theorem defect_sheaf (h : 0 ≤ B) (b : Bdl X) : defect B (sheaf X) = ht X := by simp [defect, b, lenMod_sheaf (.of_forall h) b]

theorem defect_sup_add_inf (h : Integrable B) (F G) : defect B (F ⊔ G) + defect B (F ⊓ G) ≤ defect B F + defect B G := by
  simp only [defect, Hom.map_sup, Hom.map_inf]
  linear_combination lenMod_sup_add_inf h F G + height_sup_add_inf F G - (∫ v, B v) * rk_sup_add_inf (sat F) (sat G)

theorem defect_anti (h : Integrable B) (h' : Integrable B') (l : B ≤ B') (F) : defect B' F ≤ defect B F := by
  have := le_of_abs_le (abs_lenMod_sub_le h' h F)
  simp only [fun v => abs_of_nonneg (sub_nonneg.2 (l v)), integral_sub h' h] at this
  unfold defect; linarith

theorem lenMod_max (h : Integrable B) (h' : Integrable V) (F : L.Sheaf Unit) : lenMod (B ⊔ V) F + lenMod (B ⊓ V) F = lenMod B F + lenMod V F := by
  unfold lenMod
  rw [← integral_add (integrable_lenTo F (h.sup h')) (integrable_lenTo F (h.inf h')), ← integral_add (integrable_lenTo F h) (integrable_lenTo F h')]
  congr with v
  rcases le_total (B v) (V v) with l | l <;> simp [l, add_comm]

theorem defect_inf_le (hB : Integrable B) (hV : Integrable V) (hJ : Integrable J) (p : 0 ≤ J) (l : J ≤ B ⊔ V) (n : Neutral S) (I : L.Sheaf Unit)
    {H} (h : H ≤ sheaf X) : defect B (H ⊓ (sheaf S ⊔ I)) ≤ defect B H + defect J I + (lenMod V (sheaf X ⊔ sheaf S) - lenMod V (sheaf S)) := by
  have h1 := defect_sup_add_inf hJ (sheaf S) I
  have h2 := lenMod_sup_sub_le hV (le_sup_right : sheaf S ≤ sheaf X ⊔ _) I
  rw [defect_sheaf p n.1, n.2] at h1
  rw [sup_assoc] at h2
  generalize sheaf S ⊔ I = G at *
  have h3 := defect_anti hJ (hB.sup hV) l G
  have h4 := defect_nonneg (hB.sup hV) (H ⊔ G)
  have h5 := defect_sup_add_inf hB H G
  have h6 := defect_nonneg hJ (sheaf S ⊓ I)
  have m : G ≤ H ⊔ G := le_sup_right
  unfold defect at *
  linarith [lenMod_max hB hV G, lenMod_max hB hV (H ⊔ G), lenMod_mono (hB.inf hV) m, lenMod_mono hV (sup_le_sup_right h G),
    mul_nonneg (sub_nonneg.2 (rk_mono (sat.mono m))) (sub_nonneg.2 (integral_mono hB (hB.sup hV) le_sup_left))]

structure Cuts (c : Curve L Z) (X : L.Sub Unit) (s ε : ℝ) (J B : L.Place → ℝ) : Prop where
  integrable : Integrable J
  bad : Integrable B
  nonneg : 0 ≤ B
  out {η} : 0 < η → ∃ G : L.Sheaf Unit, c.CurveSheaves G ∧ sheafCorank G ≤ η ∧ lenMod J G ≤ s * (∫ v, J v) + η ∧
    ∀ B' ≥ B, Integrable B' → ∀ H ≤ sheaf X, defect B' (H ⊓ G) ≤ defect B' H + ε * (∫ v, J v) + η

theorem Cuts.zero : Cuts c X s ε 0 0 := ⟨integrable_zero .., integrable_zero .., le_rfl, fun p => ⟨⊤, by simp [p.le]⟩⟩

theorem Cuts.add (h : Cuts c X s ε J B) (h' : Cuts c X s ε J' B') (d : ∀ᵐ v, J v = 0 ∨ J' v = 0) : Cuts c X s ε (J + J') (B + B') := by
  refine ⟨h.1.add h'.1, h.2.add h'.2, add_nonneg h.3 h'.3, fun p => ?_⟩
  obtain ⟨G, m, k, l, e⟩ := h.out (half_pos p)
  obtain ⟨G', m', k', l', e'⟩ := h'.out (half_pos p)
  have sum (F : L.Sheaf Unit) : lenMod (J + J') F = lenMod J F + lenMod J' F :=
    (integral_congr_ae (d.mono fun v z => by rcases z with z | z <;> simp [z])).trans (integral_add (integrable_lenTo F h.1) (integrable_lenTo F h'.1))
  rw [integral_add' h.1 h'.1]
  refine ⟨G ⊓ G', c.CurveSheaves.inf m m', by linarith [cork_sup_add_cork_inf G G', sheafCorank_nonneg (G ⊔ G')], ?_, fun D b i H x => ?_⟩
  · linarith [sum (G ⊓ G'), lenMod_mono h.1 (inf_le_left : G ⊓ G' ≤ _), lenMod_mono h'.1 (inf_le_right : G ⊓ G' ≤ _)]
  rw [← inf_assoc]
  linarith [e D (le_of_add_le_of_nonneg_left b h'.3) i H x, e' D (le_of_add_le_of_nonneg_right b h.3) i (H ⊓ G) (inf_le_left.trans x)]

theorem eventually_cuts {Ω : Set L.Place} {ε' : ℝ} (b : Bdl X) (i : Integrable J) (p : 0 ≤ J) (reg : ∀ h > (0 : ℝ), c.Regular (h • J))
    (k : c.C S) (r : rk S ≤ s) (m : MeasurableSet Ω) (e : 0 ≤ ε) (e' : ε < ε') (near : ∀ v ∈ Ω, J v ≠ 0 → exc (val v X) (val v S) ≤ ε) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Cuts c X s ε' (h • J) (h • Ωᶜ.indicator J) := by
  have n := c.C.neutral k
  have pos (Ω : Set L.Place) : 0 ≤ Ω.indicator J := Set.indicator_nonneg fun v _ => p v
  set V := Ω.indicator J
  have iV : Integrable V := i.indicator m
  have le : ∫ v, V v ≤ ∫ v, J v := integral_mono iV i (Set.indicator_le_self' fun v _ => p v)
  have thin : ∀ᶠ h : ℝ in 𝓝[>] 0, lenMod (h • V) (sheaf X ⊔ sheaf S) ≤ h * (rk S * (∫ v, V v) + ε' * ∫ v, J v) := by
    obtain z | z := (integral_nonneg p (μ := volume)).eq_or_lt
    · filter_upwards [self_mem_nhdsWithin] with h (o : 0 < h)
      simpa [← z, integral_const_mul, (le.trans z.ge).antisymm (integral_nonneg (pos Ω))] using
        lenMod_le_rk (iV.smul h) (.of_forall (smul_nonneg o.le (pos Ω))) (sheaf X ⊔ sheaf S)
    have : ∫ v, V v * rk (image v (sheaf X ⊔ sheaf S)) ≤ ∫ v, V v * (rk S + ε) := by
      refine integral_mono_of_nonneg (.of_forall fun v => mul_nonneg (pos Ω v) (rk_nonneg _)) (iV.mul_const _) (.of_forall fun v => ?_)
      by_cases o : V v = 0
      · simp [o]
      obtain ⟨a, a'⟩ := Set.indicator_apply_ne_zero.1 o
      exact mul_le_mul_of_nonneg_left (by simpa [exc, b, n.1, add_comm] using near v a a') (pos Ω v)
    rw [integral_mul_const] at this
    filter_upwards [self_mem_nhdsWithin, (tendsto_lenMod_div iV (.of_forall (pos Ω)) _).eventually_le_const
      (this.trans_lt (by nlinarith : _ < rk S * (∫ v, V v) + ε' * ∫ v, J v))] with h o l using (div_le_iff₀' o).1 l
  filter_upwards [thin, self_mem_nhdsWithin] with h thin (o : 0 < h)
  refine ⟨i.smul h, (i.indicator m.compl).smul h, smul_nonneg o.le (pos _), fun {η} z => ?_⟩
  obtain ⟨I, auxiliaryTransform, t⟩ := reg h o
  have lim : Tendsto (fun n => defect (h • J) (I n)) atTop (𝓝 0) := by
    simpa [defect, sheafCorank] using (t.height.sub ((t.cork.const_sub 1).mul_const (∫ v, (h • J) v))).add t.lenMod
  obtain ⟨j, h1, h2, h3⟩ := ((t.cork.eventually_le_const z).and ((t.lenMod.eventually_le_const z).and (lim.eventually_le_const z))).exists
  refine ⟨sheaf S ⊔ I j, c.CurveSheaves.sup (Constants.sheaves_const k) (auxiliaryTransform j), (sheafCorank_anti le_sup_right).trans h1, ?_, fun B l iB H x => ?_⟩
  · linarith [lenMod_sup_le t.1 (sheaf S) (I j), lenMod_sheaf t.2 n.1, mul_le_mul_of_nonneg_right r (integral_nonneg_of_ae t.2)]
  have := defect_inf_le iB (iV.smul h) t.1 (smul_nonneg o.le p) (fun v => by
    by_cases a : v ∈ Ω
    · simp [V, a]
    · exact le_sup_of_le_left (by simpa [a] using l v)) n (I j) x
  rw [lenMod_sheaf (.of_forall (smul_nonneg o.le (pos Ω))) n.1] at this
  simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul] at this ⊢
  linarith

theorem Cuts.exists_regular (h : Cuts c X s ε J B) (x : Bdl X) {π τ r ρ b : ℝ} (hb : ∫ v, J v = b) (pos : 0 < b) (bad : ∫ v, B v ≤ (1 - π) * b)
    (t : 0 < τ) (t' : τ < π) (hr : s < τ * r) (hρ : ε * b + ht X < (π - τ) * b * ρ) : ∃ U, c.Reg U ∧ rk U ≤ r ∧ exc X U ≤ ρ := by
  obtain ⟨η, p, hr, hρ⟩ : ∃ η > 0, s * b + η < τ * b * r ∧ ε * b + ht X + η < (π - τ) * b * (ρ - η) :=
    ((ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by nlinarith)).and
      (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa))).exists_gt
  obtain ⟨G, m, k, l, e⟩ := h.out p
  have auxiliaryTransform : c.CurveSheaves (Step ⊥ G ((τ - 1) * b)) := images_Step (fun s y y' => Constants.regular_step s y y' _) bot_le (by simp) m
  have le := Step_le (bot_le (a := G)) ((τ - 1) * b)
  have above := above_Step (bot_le (a := G)) ((τ - 1) * b) ⊥ le_rfl bot_le
  have below := below_Step (bot_le (a := G)) ((τ - 1) * b) (sheaf X ⊓ G ⊔ _) le_sup_right (sup_le inf_le_right le)
  generalize Step ⊥ G ((τ - 1) * b) = U at *
  refine ⟨sat U, Constants.regular_sat auxiliaryTransform, le_of_mul_le_mul_left ?_ (mul_pos t pos), ?_⟩
  · have := defect_nonneg h.1 U
    simp only [defect, hb, Lax.map_bot, rk_bot, height_bot] at this above l
    linarith [lenMod_mono h.1 le]
  have near : exc X (sat (sheaf X ⊓ G)) ≤ η := by
    rw [Hom.map_inf, sat_sheaf x, excess_of_ge₂ inf_le_left]
    linarith [sheafCorank_unit G, rk_sup_add_inf X (sat G), rk_le_one (X ⊔ sat G)]
  replace e := e B le_rfl h.bad _ le_rfl
  rw [defect_sheaf h.nonneg x, hb] at e
  generalize sheaf X ⊓ G = H at *
  suffices exc (sat H) (sat U) ≤ ρ - η by linarith [excess_triangle₄ X (sat H) (sat U)]
  refine le_of_mul_le_mul_left ?_ (mul_pos (sub_pos.2 t') pos)
  have zeros := defect_nonneg h.bad (H ⊓ U)
  rw [Hom.map_sup, ← exc] at below
  rw [defect, Hom.map_inf, show rk (sat H ⊓ sat U) = rk (sat H) - exc (sat H) (sat U) by simp [excess_eq_rank_sub_rank_inf₂]] at zeros
  rw [defect] at e
  linarith [height_sup_add_inf H U, lenMod_mono h.bad (inf_le_left : H ⊓ U ≤ _), mul_le_mul_of_nonneg_right bad (exc_nonneg (sat H) (sat U))]

end GaussianFoundations.Integers.Interpolation
