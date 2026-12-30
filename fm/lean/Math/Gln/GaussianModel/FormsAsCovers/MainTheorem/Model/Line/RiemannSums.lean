import Gln.GaussianModel.FormsAsCovers.NearClass.ProductWithLine.Tower

noncomputable section
namespace FormsAsCovers.Summit.Line
open GaussianFoundations.Laurent Grand Grand.Variety Set Filter Topology
open Near.Line (pairVal Level up)
open Toric (lin)

variable {K E : Type} [OpField K] [AddCommGroup E] {d m : ℕ} {Q U V : Val (E × ℚ) → ℝ} {G : Val E} {t : ℚ} {c : ℝ}

theorem pairVal_add (G G' : Val E) (a b) : pairVal (G + G') (a + b) = pairVal G a + pairVal G' b := AddMonoidHom.ext fun _ => by simp; ring

theorem convexOn (q : IsPolytope Q) (G) : ConvexOn ℝ univ fun υ => Q (pairVal G υ) := ⟨convex_univ, fun x _ y _ a b p z e => by
  obtain ⟨φ, k, l⟩ := q.exists_vertex (pairVal G (a • x + b • y))
  dsimp only; grw [← k, ← l, ← l]; simp [eq_sub_of_add_eq e]; linarith⟩

theorem le_or_le (u : IsPolytope U) (v : IsPolytope V) (w : IsPolytope (U ⊓ V)) :
    (∀ υ, c + t * υ ≤ (U ⊔ V) (pairVal G υ)) ↔ (∀ υ, c + t * υ ≤ U (pairVal G υ)) ∨ ∀ υ, c + t * υ ≤ V (pairVal G υ) := by
  simp only [Pi.sup_apply, le_sup_iff]
  refine ⟨fun h => ?_, fun h υ => h.imp (· υ) (· υ)⟩
  by_contra! ⟨⟨a, x⟩, b, y⟩
  obtain ⟨z, m, e⟩ := (convex_segment (𝕜 := ℝ) a b).isPreconnected.intermediate_value₂ (left_mem_segment ..) (right_mem_segment ..)
    (convexOn u G).locallyLipschitz.continuous.continuousOn (convexOn v G).locallyLipschitz.continuous.continuousOn
    (x.le.trans ((h a).resolve_left x.not_ge)) (y.le.trans ((h b).resolve_right y.not_ge))
  have := ((convexOn w G).sub ((LinearMap.mul ℝ ℝ t).concaveOn convex_univ)).le_on_segment trivial trivial m
  have k := h z
  simp only [Pi.sub_apply, Pi.inf_apply, LinearMap.mul_apply', e, min_self, or_self] at this k
  exact this.not_gt (max_lt (by grw [min_le_left]; linarith) (by grw [min_le_right]; linarith))

theorem level_iff (q : IsPolytope Q) : Level Q t ↔ ∃ c, ∀ υ, c + t * υ ≤ Q (pairVal G υ) := by
  refine ⟨fun h => ⟨-Q (pairVal (-G) 0), fun υ => ?_⟩, fun ⟨c, h⟩ => ?_⟩
  · have := q.add_le (pairVal G υ) (pairVal (-G) 0)
    rw [← pairVal_add, add_neg_cancel, add_zero] at this; linarith [h υ]
  · simpa [Level] using Near.Line.le_of_bounded (t := t) (δ := 0) (c := Q (pairVal G 0) - c) q fun υ => by
      have := q.add_le (pairVal 0 υ) (pairVal G 0)
      rw [← pairVal_add, zero_add, add_zero] at this; linarith [h υ]

theorem mem_of_level (h : Level Q t) : (t : ℝ) ∈ Icc (-Q (pairVal 0 (-1))) (Q (pairVal 0 1)) := ⟨by linarith [h (-1)], by simpa using h 1⟩

def window (Q : Val (E × ℚ) → ℝ) (m : ℕ) : Finset ℤ := .Icc ⌈-Q (pairVal 0 (-1)) * m⌉ ⌊Q (pairVal 0 1) * m⌋

theorem mem_window {j : ℤ} (p : 0 < m) (h : Level Q (j / m)) : j ∈ window Q m := by
  simpa [window, Int.ceil_le, Int.le_floor, le_div_iff₀, div_le_iff₀, p] using mem_of_level h

variable [Module ℚ E] (X : Variety K E d)

def box (D : Val E → ℝ) (c : ℝ) (G : Val (E × ℚ)) : ℝ := up D G + c * |G (0, 1)|

theorem isPolytope_box {D : Val E → ℝ} (q : IsPolytope D) (p : 0 ≤ t) : IsPolytope (box D t) := (q.comp _).fun_add ((isPolytope_abs _).ratCast_mul p)

omit [Module ℚ E] in
theorem smul_box (D : Val E → ℝ) : c • box D 1 = box (c • D) c := funext fun _ => by simp [box, up, mul_add]

open scoped Classical

def area (Q : Val (E × ℚ) → ℝ) (t : ℚ) : ℝ := if Level Q t then X.vol (Near.Line.slice Q t) else 0

theorem area_nonneg : 0 ≤ area X Q t := ite_nonneg ENNReal.toReal_nonneg le_rfl

theorem area_mono (u : IsPolytope U) (v : IsPolytope V) (l : U ≤ V) : area X U t ≤ area X V t := by
  by_cases h : Level U t
  · have k : Level V t := fun υ => (h υ).trans (l _)
    simpa [area, h, k] using Near.Line.vol_mono X fun G => ((k.slice v).2 G _).2 fun υ => (h.le u G υ).trans (l _)
  · exact (ite_eq_right h).trans_le (area_nonneg X)

theorem area_move (q : IsPolytope Q) (φ : E × ℚ) : area X (Q + lin φ) (t + φ.2) = area X Q t := by
  have e : Level (Q + lin φ) (t + φ.2) ↔ Level Q t := by simp [Level, add_mul]
  refine ite_congr (propext e) (fun h => ?_) fun _ => rfl
  obtain ⟨⟨p, a⟩, r, b⟩ := And.intro (h.slice q) ((e.2 h).slice (by fun_prop))
  rw [X.vol_eq p, X.vol_eq r, ← Chow.of_add_unit p.toric φ.1]
  congr! 4 with G
  exact funext fun G => eq_of_forall_le_iff fun c => (b ..).trans <| .trans (forall_congr' fun υ => by simp; constructor <;> intro <;> linarith) ((a ..).symm.trans sub_le_iff_le_add)

theorem vol_cut {A B} (a : IsPolytope A) (b : IsPolytope B) (c : IsPolytope (A ⊓ B)) : X.vol (A ⊔ B) + X.vol (A ⊓ B) = X.vol A + X.vol B := by
  have := Grand.Variety.add_pow_add (d := d) (x := Chow.of (A ⊓ B)) <| Chow.of_mul_of_eq_zero (D := A - A ⊓ B) (D' := B - A ⊓ B) fun G => by simp [sub_eq_zero, le_total]
  have e := congrArg Chow.of (inf_add_sup A B)
  rw [Chow.of_add a.toric b.toric, Chow.of_add c.toric (a.sup b).toric] at e
  simp only [Chow.of_sub a.toric c.toric, Chow.of_sub b.toric c.toric, add_sub_cancel] at this
  simp only [X.vol_eq, a, b, c, a.sup b, ← add_div, ← map_add, this]
  congr 4; linear_combination e

theorem area_cut (u : IsPolytope U) (v : IsPolytope V) (w : IsPolytope (U ⊓ V)) : area X (U ⊔ V) t + area X (U ⊓ V) t = area X U t + area X V t := by
  have a : Level (U ⊔ V) t ↔ Level U t ∨ Level V t := by simpa only [Level, zero_add] using le_or_le (c := 0) (G := 0) u v w
  have b : Level (U ⊓ V) t ↔ Level U t ∧ Level V t := by simp [Level, forall_and]
  have key {Q} (q : IsPolytope Q) (G : Val E) c : (∀ υ, c + t * υ ≤ Q (pairVal G υ)) ↔ Level Q t ∧ c ≤ Near.Line.slice Q t G :=
    ⟨fun h => have l := (level_iff q).2 ⟨c, h⟩; ⟨l, ((l.slice q).2 ..).2 h⟩, fun h => ((h.1.slice q).2 ..).1 h.2⟩
  have sup G c := (key (u.sup v) G c).symm.trans ((le_or_le u v w).trans ((key u G c).or (key v G c)))
  by_cases x : Level U t <;> by_cases y : Level V t <;> simp only [area, a, b, x, y, or_true, true_or, or_false, false_or, and_false, false_and, true_and,
    ite_true, ite_false, add_zero, zero_add] at sup ⊢
  · obtain ⟨p, k⟩ := (b.2 ⟨x, y⟩).slice w
    have e : Near.Line.slice (U ⊓ V) t = Near.Line.slice U t ⊓ Near.Line.slice V t := funext fun G => eq_of_forall_le_iff fun c => by
      simp [k, forall_and, key u, key v, x, y]
    rw [← vol_cut X (x.slice u).1 (y.slice v).1 (e ▸ p), e]
    exact congrArg (X.vol · + _) (funext fun G => eq_of_forall_le_iff fun c => by simp [sup])
  all_goals exact congrArg _ (funext fun G => eq_of_forall_le_iff (sup G))

def riemann (Q : Val (E × ℚ) → ℝ) (m : ℕ) : ℝ := (∑' j : ℤ, area X Q (j / m)) / m

theorem hasSum_area (Q) (p : 0 < m) : HasSum (fun j : ℤ => area X Q (j / m)) (∑ j ∈ window Q m, area X Q (j / m)) :=
  hasSum_sum_of_ne_finset_zero fun _ n => ite_eq_right (mt (mem_window p) n)

structure IsVolume (v : (Val (E × ℚ) → ℝ) → ℝ) : Prop where
  lim {Q : Val (E × ℚ) → ℝ} : IsPolytope Q → Tendsto (riemann X Q) atTop (𝓝 (v Q))
  box {D} {t : ℚ} : IsPolytope D → 0 ≤ t → v (box D t) = 2 * t * X.vol D

variable {X} in
theorem IsVolume.exists_numbers {v} (h : IsVolume X v) : ∃ Y : Numbers (E × ℚ) (d + 1), ∀ Q, IsPolytope Q → Y.num (.of Q ^ (d + 1)) / (d + 1).factorial = v Q := by
  have lim {Q} (q : IsPolytope Q) := ((h.lim q).comp factorial_tendsto_atTop).mono_left Nat.hyperfilter_le_atTop
  have sum Q (j : ℕ) := (hasSum_area X Q j.factorial_pos).summable
  have mono U V (u : IsPolytope U) (w : IsPolytope V) (l : U ≤ V) : v U ≤ v V := le_of_tendsto_of_tendsto' (lim u) (lim w) fun j =>
    div_le_div_of_nonneg_right ((sum U j).tsum_le_tsum (fun _ => area_mono X u w l) (sum V j)) (by simp)
  have := X.finite
  refine Toric.IsValuation.exists_numbers ⟨fun {Q} φ q => tendsto_nhds_unique_of_eventuallyEq (lim (by fun_prop)) (lim q) ?_, fun {Δ P Q} a p q => ?_⟩ mono fun Q q => ?_
  · filter_upwards [Near.Line.eventually_grid φ.2] with i ⟨j, e⟩
    exact congrArg (· / (i.factorial : ℝ)) (((Equiv.addRight j).tsum_eq _).symm.trans (tsum_congr fun k => by simpa [add_div, e] using area_move X q φ))
  · have b := a.add (p.sup q)
    have e : (Δ + P ⊔ Q + P) ⊓ (Δ + P ⊔ Q + Q) = Δ + P + Q := by rw [← add_inf]; linear_combination inf_add_sup P Q
    refine tendsto_nhds_unique ((lim (b.add (p.sup q))).add (lim ((a.add p).add q))) (((lim (b.add p)).add (lim (b.add q))).congr fun j => ?_)
    simp only [Function.comp, riemann, ← add_div, ← (sum _ j).tsum_add (sum _ j), ← area_cut X (b.add p) (b.add q) (e ▸ (a.add p).add q), e, ← add_sup]
  obtain ⟨n, l⟩ : ∃ n : ℕ, Q ≤ (n : ℝ) • Line.box X.H 1 := by
    have one (φ : E × ℚ) : ∀ᶠ n : ℕ in atTop, ∀ G : Val _, G φ ≤ n * Line.box X.H 1 G := by
      obtain ⟨c, -, l⟩ := X.absorbs φ.1
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop c, tendsto_natCast_atTop_atTop.eventually_ge_atTop |(φ.2 : ℝ)|] with n a b G
      obtain ⟨G, υ, rfl⟩ := Near.Line.exists_pairVal G
      simpa [Line.box, mul_add] using add_le_add ((l G).trans (mul_le_mul_of_nonneg_right a (X.H_nonneg G))) (show φ.2 * υ ≤ n * |υ| by grw [← b, ← abs_mul, ← le_abs_self])
    obtain ⟨s, ne, rfl⟩ := q
    exact (s.eventually_all.2 fun φ _ => one φ).exists.imp fun n l G => Finset.sup'_le _ _ fun φ m => l φ m G
  refine ⟨2 * n ^ (d + 1) * X.vol X.H, fun t p => ?_⟩
  have z : 0 ≤ t * n := by positivity
  rw [abs_of_nonneg (ge_of_tendsto' (h.lim (q.ratCast_smul p.le)) fun _ => div_nonneg (tsum_nonneg fun _ => area_nonneg X) (by simp))]
  refine (mono _ _ (q.ratCast_smul p.le) (isPolytope_box (X.polytope.ratCast_smul z) z) ?_).trans_eq ?_
  · rw [← smul_box]; push_cast; rw [mul_smul]; exact smul_le_smul_of_nonneg_left l (by positivity)
  · rw [h.box (X.polytope.ratCast_smul z) z, X.vol_smul X.polytope z]; push_cast; ring

end FormsAsCovers.Summit.Line
