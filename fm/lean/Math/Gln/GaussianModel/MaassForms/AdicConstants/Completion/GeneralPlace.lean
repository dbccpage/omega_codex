import Gln.GaussianModel.MaassForms.AdicConstants.Completion.Value
import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.Defs
import Gln.GaussianModel.MaassForms.RemoteFields.Depth.Basic
import Gln.GaussianModel.Foundations.Motives.Reductions.Order

noncomputable section
namespace Maass.Adic
open Filter Topology GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Sheaf GaussianFoundations.Motives Lin.Sub Remote MeasureTheory

variable {τ : Scale} {L k : Lin} [World L] [Tensor k] {𝒱 : Ultrafilter ℕ} (𝓦 : Wide τ ℚ L) (w : Spot ℚ) {f : L.Map Unit Unit} {C : ℝ}

def HasSize (f : L.Map Unit Unit) (C : ℝ) : Prop :=
  Bdl f.graph ∧ ∃ D : Spot ℚ →₀ ℝ, D w = C ∧ deg (Sum.elim (fun _ => 0) fun _ => Finsupp.linearCombination ℝ 𝓦.div D) f.graph = 0

structure IsDeep (hat : Point (FieldUltrapower 𝒱 L) k) : Prop where
  rk_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι) : rk (X.map f) ≤ rk ((hat (udiag 𝒱 L X)).map f)
  bounded {f : ℕ → L.Map Unit Unit} {C} : (∀ᶠ m in 𝒱, HasSize 𝓦 w (f m) C) → ∃ g, Reduces hat f g
  null {f : ℕ → L.Map Unit Unit} : (∀ C, ∀ᶠ m in 𝒱, HasSize 𝓦 w (f m) C) → Reduces hat f 0

variable [Sheaves L]

private theorem ideal_le (b : Bdl f.graph) {P Q : L.Div} (p : 0 ≤ P) (q : 0 ≤ Q) (d : deg (Sum.elim (fun _ => 0) fun _ => P - Q) f.graph = 0) :
    ideal P ≤ (sheaf f.graph).map .fst ∧ ideal P • (sheaf f.graph).map .snd ≤ ideal Q := by
  have i : sheaf f.graph ⊓ .ker .fst ≤ ⊥ := le_bot_iff.2 <| sat_eq_bot.1 <| by
    simpa [sat_sheaf b] using rk_exact .fst f.graph
  have e : (sheaf f.graph ⊓ ideals (Sum.elim (fun _ => P) fun _ => Q)).map .fst = ideal P := by
    refine Sheaf.eq_of_le (by rw [map_le_iff]; intro x h; simpa using mem_ideals.1 h.2 (.inl ())) (by simp [sat_sheaf b]) ?_
    rw [height_map_eq (F := sheaf f.graph ⊓ _) fun x h z => i ⟨h.1, z⟩, height_inf_ideals (by simp [p, q]) b, height_ideal p]
    have := Degrees.vol_add (Sum.elim (fun _ => 0) fun _ => P - Q) (-P) f.graph
    rw [show (fun i : Unit ⊕ Unit => Sum.elim (fun _ => 0) (fun _ => P - Q) i + -P) = fun i => -Sum.elim (fun _ => P) (fun _ => Q) i by
      funext i; cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> abel] at this
    simp [deg, ddeg, this] at d ⊢; linarith
  refine ⟨e.ge.trans (map_mono _ inf_le_left), ?_⟩
  rw [smul_map _ (by simp), map_le_iff]
  intro x h
  obtain ⟨y, m, s⟩ := mem_map.1 (e.ge (mem_pow.1 (smul_le_pow _ _ h) (.inl ())))
  obtain rfl : y = x := sub_eq_zero.1 (i (mem_inf.2 ⟨sub_mem m.1 (smul_le_self _ _ h), by rw [Lin.Sub.mem_comap, _root_.map_sub, s]; simp⟩))
  simpa using mem_ideals.1 m.2 (.inr ())

variable [Places L] {v : L.Place} {t : ℝ}

variable {𝓦 w} in
private theorem hasOrder_sum (o : HasOrder v (𝓦.div w) t) (p : 0 < t) {D : Spot ℚ →₀ ℝ} (h : 0 ≤ D) :
    HasOrder v (Finsupp.linearCombination ℝ 𝓦.div D) (D w * t) := by
  classical
  refine (HasOrder.sum (t := fun u => D u * if u = w then t else 0) fun u _ => .smul ?_ (h u)).congr (by simp +contextual)
  split_ifs with n
  · exact n ▸ o
  have := ordAt_inf (𝓦.div_nonneg u) (𝓦.div_nonneg w) v
  rw [𝓦.div_inf n, (HasOrder.zero v).ordAt, o.ordAt, eq_comm] at this
  exact hasOrder_iff.2 ⟨𝓦.div_nonneg u, le_rfl, by simpa [p.not_ge] using this⟩

variable {𝓦 w} in
theorem HasSize.rkAt (s : HasSize 𝓦 w f C) (o : HasOrder v (𝓦.div w) t) (p : 0 < t) {h : ℝ} (z : 0 ≤ h) :
    (C ≤ h → 1 ≤ rkAt v (h * t) .fst f.graph) ∧ (h < -C → rkAt v (h * t) .snd f.graph ≤ 0) := by
  obtain ⟨b, D, rfl, d⟩ := s
  have P := hasOrder_sum o p (posPart_nonneg D)
  have Q := hasOrder_sum o p (negPart_nonneg D)
  obtain ⟨x, y⟩ := ideal_le b P.effective Q.effective (by rwa [← _root_.map_sub, posPart_sub_negPart])
  rw [rkAt_eq _ _ _ b, rkAt_eq _ _ _ b]
  refine ⟨fun l => ?_, fun l => ?_⟩
  · grw [tail_anti x, P.tail_ideal (by positivity)]
    simp [posPart_def, p, l.not_gt, z.not_gt]
  · have := tail_anti y v (h * t)
    rw [Q.tail_ideal (by positivity), P.tail_smul _ (by positivity)] at this
    simpa [posPart_def, negPart_def, p, show h * t < -(D w * t) by nlinarith, show D w ≤ 0 by linarith, (mul_nonneg z p.le).not_gt] using this

variable (𝒱) in
theorem exists_isDeep [Remote.Reductions] (s : (Neutral : Class L).HasSwaps) :
    ∃ (k : Lin) (_ : Tensor k) (_ : Complete k) (_ : IsRich k) (hat : Point (FieldUltrapower 𝒱 L) k), IsDeep 𝓦 w hat := by
  let I := {v : L.Place // 0 < order (𝓦.div w) v ∧ HasOrder v (𝓦.div w) (order (𝓦.div w) v)}
  have : ((ae volume).comap (Subtype.val : I → _)).NeBot := comap_neBot_iff_frequently.2 fun h => 𝓦.unit_pos.ne' <| by
    rw [← 𝓦.divisorDegree_div w, ← integral_order (𝓦.div_nonneg w)]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h, ae_hasOrder (𝓦.div_nonneg w)] with v h o
    exact le_antisymm (not_lt.1 fun p => h ⟨⟨v, p, o⟩, rfl⟩) (order_nonneg ..)
  obtain ⟨𝒰, u⟩ := Ultrafilter.exists_le ((ae volume).comap (Subtype.val : I → _))
  choose Ω _ _ red r rich _ using fun v : I => Remote.Reductions.out 𝒱 (fun _ => v.1) (a := fun _ => order (𝓦.div w) v.1)
    (.of_forall fun _ => ⟨v.2.2.regular v.2.1, v.2.1⟩) (.inr rfl)
  have (v : I) := rich v s
  obtain ⟨hat, q⟩ : ∃ hat : Point (FieldUltrapower 𝒱 L) (FieldUltraproduct 𝒰 Ω), ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) X,
    (hat X).map f = ulim 𝒰 fun v => (red v X).map f := ⟨.ulim 𝒰 red, by simp⟩
  refine ⟨_, inferInstance, inferInstance, inferInstance, hat, fun {_ κ} _ _ f X => ?_, fun {f C} h => ?_, fun {f} h => ?_⟩
  · refine Degrees.dense.induction (P := fun X : L.Sub _ => rk (X.map f) ≤ rk ((hat (udiag 𝒱 L X)).map f))
      (fun X (b : Bdl X) => ?_) (isClosed_le (by fun_prop) (continuous_rk.comp ((continuous_map f).comp (hat.continuous.comp (udiag 𝒱 L).continuous)))) X
    rw [q, ← ulim_const_eq_ultrapowerDiagonal]
    refine le_rk_ultralimit ((((ae_tendsto_tail ((sheaf X).map f)).comap _).filter_mono u).mono fun v t => ?_)
    refine (tendsto_nhds_unique ?_ (r v f fun _ => X)).le
    have := (t.comp (tendsto_id.atTop_mul_const v.2.1)).const_sub (Nat.card κ : ℝ)
    rw [sheafCorank, Hom.map_map, sat_sheaf b, sub_sub_cancel] at this
    exact this.congr fun _ => (tendsto_const_nhds.limUnder_eq.trans (rkAt_eq _ _ _ b)).symm
  · have : 1 ≤ rk ((hat (ultralimitMap 𝒱 f).graph).map .fst) := by
      rw [q, ← ultralimit_graph]
      refine le_rk_ultralimit (.of_forall fun v => (r v).le_rk_map (Eventually.frequently ?_))
      filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop C] with a z l using h.mono fun m s => (s.rkAt v.2.2 v.2.1 z).1 l
    have e := rk_exact .fst (hat (ultralimitMap 𝒱 f).graph)
    rw [Spec.rk_eq, Lin.Map.rk_graph, Nat.card_unique, Nat.cast_one] at e
    have z : hat (ultralimitMap 𝒱 f).graph ⊓ .ker .fst = ⊥ := rk_eq_zero.1 (le_antisymm (by linarith) (rk_nonneg _))
    exact hat.exists_map (le_bot_iff.1 fun x m => by simpa [funext_iff] using z.le (mem_inf.2 ⟨mem_comap.1 m, by simp [funext_iff]⟩))
  · have : rk ((hat (ultralimitMap 𝒱 f).graph).map .snd) ≤ 0 := by
      rw [q, ← ultralimit_graph]
      refine rk_ultralimit_le (.of_forall fun v => (r v).rk_map_le (Eventually.frequently ?_))
      filter_upwards [eventually_ge_atTop 0] with a z using (h (-(a + 1))).mono fun m s => (s.rkAt v.2.2 v.2.1 z).2 (by simp)
    have z := map_le_iff.1 (rk_eq_zero.1 (this.antisymm (rk_nonneg _))).le
    exact hat.eq_of_le (fun x m => Lin.Map.mem_graph.2 (.symm (by simpa using z m))) (by simp)

end Maass.Adic
