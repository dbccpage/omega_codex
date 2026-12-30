import Gln.GaussianModel.RankTwo.Descent.Modules.ThinLayers
import Gln.GaussianModel.RankTwo.Descent.Modules.ValuedFields
import Gln.GaussianModel.RankTwo.Points.Values.LangtonTheorem
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Extension

noncomputable section
namespace RankTwoForms.Descent.Valued
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology ValuedField Equiv Points
variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [ValuedField k] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin k} {I : Type} {𝒰 : Ultrafilter I}
  [Unbounded (𝒰 : Filter I)] {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {P : I → Type} {w : ∀ i, Weight (P i)} (𝒱 : Valued S f 𝒰 K w)
  {α ι : Type} [Finite α] [Finite ι] {θ s t δ ε : ℝ} {T R : Set Site} {k₀ : Lin} [Tensor k₀] [ValuedField k₀] {f₀ : SitedFieldEmbedding S.const.lin k₀} (σ : SitedFieldEmbedding k₀ k)
set_option linter.unusedSectionVars false

structure IsDeep : Prop where
  le : atTop.curry 𝒰 ≤ 𝒱.l
  test {ι κ : Type} [Finite ι] [Finite κ] (m : Mat ι κ) (X : ∀ i, (K i).Sub ι) [HasLim X] {θ} :
    0 < θ → Tendsto (fun i => ValuedField.test θ m (X i)) 𝒰 (𝓝 (ValuedField.test θ m (𝒱.lim X)))

theorem isDeep (V : ValuedProd 𝒰 K fun _ => 1) {f} (𝒱 : Valued (k := V.K) S f 𝒰 K w) (l : 𝒱.l = depths 𝒰 atTop fun _ => 1) (p : 𝒱.point = V.point) : 𝒱.IsDeep :=
  ⟨by simp [l, depths], fun m X _ _ h => by simpa [lim, p] using ValuedLimit.tendsto_test V m X h⟩

def HasLaw (u : ∀ i, Weight (P i)) (Q : Sample S f₀) (v : Weight Q.P) : Prop :=
  ∀ ⦃α ι κ : Type⦄ [Finite α] [Finite ι] [Finite κ] (p : α → Perm Site) (g) (m : Mat _ κ) (c : ∀ i, (K i).Sub ι) [HasLim c] (C), 𝒱.lim c = σ C → ∀ ⦃θ⦄, 0 < θ →
    Tendsto (fun i => u i fun z => ValuedField.test θ m ((blockOf (𝒱.value i z) p g).prod (c i))) 𝒰
      (𝓝 (v fun z => ValuedField.test θ m ((blockOf (Q.value z) p g).prod C)))

variable {𝒱 σ} {u : ∀ i, Weight (P i)} {Q : Sample S f₀} {v q : Weight Q.P}

theorem HasLaw.mass (h : 𝒱.HasLaw σ u Q v) : Tendsto (fun i => (u i).mass) 𝒰 (𝓝 v.mass) := by
  have e {L : Lin} (X : L.Sub (Σ _ : Empty, Unit)) : (X.prod (⊤ : L.Sub Unit)).map .snd = ⊤ := by ext; simpa [Sum.exists_sum] using ⟨0, zero_mem X⟩
  simpa [test_eq_rk _ _ one_pos, e] using h (α := Empty) (ι := Unit) 1 Empty.elim .snd (fun _ => ⊤) ⊤ (by simp [lim]) one_pos

theorem HasLaw.layer (h : 𝒱.HasLaw σ u Q v) (deep : 𝒱.IsDeep) (sc : IsScalingEmbedding σ 1) (p : α → Perm Site) (g) (R : ∀ i, (K i).Sub _) (D : ∀ i, (K i).Sub Unit)
    [HasLim R] [HasLim D] {R₀ D₀} (hR : 𝒱.lim R = σ R₀) (hD : 𝒱.lim D = σ D₀) (s0 : 0 < s) (t0 : 0 < t) (l : t + s ≤ θ) :
    Tendsto (fun i => u i fun z => exc (redMod s (D i)) (layerAt ((redMod θ (R i)).relImage (redMod θ (blockOf (𝒱.value i z) p g))) s t)) 𝒰
      (𝓝 (v fun z => exc (redMod s D₀) (layerAt ((redMod θ R₀).relImage (redMod θ (blockOf (Q.value z) p g))) s t))) := by
  have θ0 : 0 < θ := by linarith
  have e {K : Lin} [Tensor K] [ValuedField K] (D) (Y : (K.Red θ).Sub Unit) :
      letI r (D : K.Sub Unit) := rk (redMod θ D ⊓ fibMod θ (ball t) ⊔ (Y ⊔ fibMod θ (ball (t + s))))
      exc (redMod s D) (layerAt Y s t) = θ * (r D - r ⊥) / s := by
    rw [eq_div_iff s0.ne', mul_comm, ← layerAt_redMod s0 t0.le l, excess_layerAt _ _ s0 t0.le l]
    simp [exc]
  have scalar {t} (p : 0 < t) (l : t ≤ θ) : ∃ G, HasLim G ∧ 𝒱.lim G = σ (scalarRel t) ∧ (redMod θ (scalarRel t : k₀.Sub (Unit ⊕ Unit))).map .snd = fibMod θ (ball t) ∧
      Tendsto (fun i => dist ((redMod θ (G i)).map .snd) (fibMod θ (ball t : (K i).Mod Unit))) 𝒰 (𝓝 0) := by
    obtain ⟨G, i, e, -⟩ := 𝒱.exists_lim (X := σ (scalarRel t : k₀.Sub (Unit ⊕ Unit))) Set.countable_empty (by simp)
    refine ⟨G, i, e, dist_eq_zero.1 (by simp [dist_map_ball _ p l, test_scalar p, l, p.ne']), ?_⟩
    simpa [dist_map_ball _ p l, e, sc.2 _ _ p, sc.2 _ _ θ0, test_scalar p, l, p.ne'] using
      (((((deep.test .snd G p).const_mul t).div_const θ).const_mul 2).add_const (1 - t / θ)).sub (deep.test .snd G θ0)
  obtain ⟨⟨G, _, hG, eG, tG⟩, H, _, hH, eH, tH⟩ := And.intro (scalar t0 (by linarith)) (scalar (add_pos t0 s0) l)
  obtain ⟨m, n, r⟩ := exists_rank_eq_sub_tests (Σ _ : α, Unit)
  have main (D : ∀ i, (K i).Sub Unit) [HasLim D] (D₀) (hD : 𝒱.lim D = σ D₀) : Tendsto (fun i => u i fun z => rk (redMod θ (D i) ⊓ fibMod θ (ball t) ⊔
      ((redMod θ (R i)).relImage (redMod θ (blockOf (𝒱.value i z) p g)) ⊔ fibMod θ (ball (t + s))))) 𝒰 (𝓝 (v fun z => rk (redMod θ D₀ ⊓ fibMod θ (ball t) ⊔
      ((redMod θ R₀).relImage (redMod θ (blockOf (Q.value z) p g)) ⊔ fibMod θ (ball (t + s)))))) := by
    have e : (𝒱.lim fun i => ((R i).prod (D i)).prod ((G i).prod (H i))) = σ ((R₀.prod D₀).prod (.prod (scalarRel t) (scalarRel (t + s)))) := by
      simp only [lim, ultralimit_prod₂, Lax.map_prod, ← hR, ← hD, ← hG, ← hH]
    have all := (h p g (m.pair n) _ _ e θ0).sub (h p g n _ _ e θ0)
    simp only [test_eq_rk _ _ θ0, Lax.map_prod, ← Weight.map_sub, ← r, eG, eH] at all
    refine all.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) (by simpa using h.mass.mul (tG.add tH)))
    rw [Real.dist_eq, ← Weight.map_sub]
    exact (u i).abs_le_mass_mul fun z => by grw [abs_rk_sub_le, dist_sup_sup, dist_inf_inf, dist_sup_sup]; simp
  simpa only [e, Weight.div_const, Weight.const_mul, Weight.map_sub] using (((main D _ hD).sub (main (fun _ => ⊥) ⊥ (by simp [lim]))).const_mul θ).div_const s

theorem _root_.RankTwoForms.Points.Sample.IsGeneric.tendsto_relImage (gen : Q.IsGeneric q) (p : α → Perm Site) (g) (R : k₀.Sub (_ ⊕ Unit)) :
    Tendsto (fun θ => q fun z => dist (redMod θ (R.relImage (blockOf (Q.value z) p g))) ((redMod θ R).relImage (redMod θ (blockOf (Q.value z) p g)))) atTop (𝓝 0) := by
  have b := (Tracks.sigma fun a => (Q.values_member q (g a)).copy (p a)).comap (.fst : Mat (_ ⊕ Unit) _)
  have r := Q.values_const q R
  refine squeeze_zero' (.of_forall fun _ => q.nonneg fun _ => dist_nonneg) ((eventually_gt_atTop 0).mono fun θ θ0 => ?_)
    (add_zero (0 : ℝ) ▸ (gen.tendsto_loss_test (b.inf r) .snd).add (gen.tendsto_loss b r))
  simp only [test_eq_rk _ _ θ0, excMod_eq_excess _ _ θ0, ← Weight.map_add]
  refine q.mono fun z => ?_
  have e : (redMod θ (blockOf (Q.value z) p g)).comap (.fst : Mat (_ ⊕ Unit) _) = redMod θ ((blockOf (Q.value z) p g).comap .fst) := by
    simpa [Lin.Sub.prod, -Lax.map_sigma] using ((redMod θ).map_prod (blockOf (Q.value z) p g) (⊤ : k₀.Sub Unit)).symm
  simp only [relImage, e]
  generalize comap (.fst : Mat (_ ⊕ Unit) _) (blockOf (Q.value z) p g) = B
  grw [dist_triangle _ ((redMod θ (B ⊓ R)).map .snd), Spec.dist_map_eq_testLoss, dist_map_le, dist_of_le (Lax.inf_le ..)]
  simp [Spec.testLoss, excess_eq_rank_sub_rank_inf₂]

variable [∀ i, (w i).IsMean] {τ : Target K P T}

set_option maxHeartbeats 600000 in
theorem HasLaw.exists_layers (h : 𝒱.HasLaw σ u Q v) (deep : 𝒱.IsDeep) (sc : IsScalingEmbedding σ 1) (comm : σ.comp f₀ = f) (gen : Q.IsGeneric q) (le : v ≤ q) {J F A a b} {ms}
    (t : 𝒱.stages.Takes τ.reduce J F δ) (c : IsCopy S 𝒱.value ms R A a) (sub : A ≤ F) (val : Q.Values q (fnOver S f₀ F) b) (ρ : ∀ i, (K i).Sub (Unit ⊕ Unit))
    (x g : ∀ i, (K i).Sub Unit) (d : α → ∀ i, (K i).Sub Unit) [HasLim ρ] [HasLim x] [HasLim g] [∀ a, HasLim (d a)] (o : ∀ i, On (T ∪ R)ᶜ (ρ i))
    {ρ₀} {D : α → _} (hρ : 𝒱.lim ρ = σ ρ₀) (hd : ∀ n, 𝒱.lim (d n) = σ (D n))
    (hx : 𝒱.lim x ≤ 𝒱.lim τ.N ⊓ (𝒱.lim ρ).relImage J) (hg : 𝒱.lim g ≤ (𝒱.lim ρ).map .snd) (ε0 : 0 < ε) (ε1 : ε < 1 / 6) :
    ∀ᶠ s in 𝓝[>] 0, ∀ᶠ i in 𝒰, ∃ Z ≤ redMod s (τ.N i), ∃ Y : P i → _, (∀ z, On Tᶜ (Y z)) ∧ exc (redMod s (x i)) Z ≤ ε ∧
      (w i fun z => exc Z (redMod s (τ.ker i z) ⊔ Y z)) ≤ (δ + 2 * ε ^ 2) * τ.r i / (1 - 6 * ε) ∧
      (w i fun z => exc (redMod s (a i z ⊓ g i)) (Y z)) ≤ 2 * ε ∧
      ∀ n, |(u i fun z => exc (redMod s (d n i)) (Y z)) - v fun z => excMod s (D n) (ρ₀.relImage (b z))| ≤ 3 * ε := by
  have sq := pow_pos ε0 2
  obtain ⟨β, _, p, m, E, op, oE, near⟩ := exists_normal S τ.countable t.off sq
  obtain ⟨e, _, he, oe⟩ := 𝒱.exists_lim τ.countable (f.on oE)
  obtain ⟨r, _, hr, or⟩ := 𝒱.exists_lim τ.countable
    (Class.relComp _ (On.mono (𝒱.point.on (on_ultralimit (.of_forall o))) (by simp)) (f.on oE))
  let Y (θ i z) := (redMod θ (r i)).relImage (redMod θ (blockOf (𝒱.value i z) p m))
  let B (y : Σ j : ℝ × I, P j.2) := (redMod y.1.1 (e y.1.2)).relImage (redMod y.1.1 (blockOf (𝒱.value y.1.2 y.2) p m))
  have ob i z : On Tᶜ (blockOf (𝒱.value i z) p m) := Class.sigma _ fun a => On.compl (On.image (𝒱.on_value ..) _) (op a)
  have oY θ i z : On Tᶜ (Y θ i z) := Class.relImage _ (Galois.Point.on _ (or i)) (Galois.Point.on _ (ob i z))
  have oB y : On Tᶜ (B y) := Class.relImage _ (Galois.Point.on _ (oe _)) (Galois.Point.on _ (ob ..))
  have rB : 𝒱.stages.value.Rep _ B := Prelimit.relImage _ (𝒱.stages.value_const (he ▸ 𝒱.rep e)) (𝒱.values_block p m)
  have err := 𝒱.stages.const.exc (Prelimit.relComp _ (𝒱.rep ρ) (𝒱.rep e)) (𝒱.rep r)
  rw [he, hr, excess_self₃] at err
  have hY θ i z : exc ((redMod θ (ρ i)).relImage (B ⟨(θ, i), z⟩)) (Y θ i z) ≤ exc ((redMod θ (ρ i)).relComp (redMod θ (e i))) (redMod θ (r i)) := by
    rw [← relImage_relComp]; exact (exc_relImage_le₂ ..).trans (by simp)
  obtain ⟨Z, rZ, nZ, sZ⟩ := (t.mono le_rfl (Class.relImage _ (S.const.incl.on oE) (Class.sigma _ fun a => On.compl (On.image (S.on_member (m a)) _) (op a)))
    (add_le_add_right ((excess_le_dist₂ ..).trans near) δ)).out
  have h₁ := (𝒱.stages.const.exc (𝒱.rep x) (Prelimit.inf _ (𝒱.rep τ.N) (Prelimit.relImage _ (𝒱.rep ρ) rZ))).eventually_le_const ((excess_eq_zero₂.2 hx).trans_lt sq)
  have h₂ := (sZ B rB oB).add err.atMost _ sq
  have ra : 𝒱.stages.value.Rep A _ := c.values
  have h₃ := ((𝒱.stages.const.exc (𝒱.rep g) (Prelimit.map _ .snd (𝒱.rep ρ))).add (𝒱.stages.value.tendsto_mean_excess (L := fun j : ℝ × I => (K j.2).Red j.1) ra rB)).add err
  replace h₃ := h₃.eventually_le_const (u := 2 * ε ^ 2) (by grw [excess_eq_zero₂.2 hg, sub, excess_le_dist₂, near]; linarith)
  obtain ⟨θ, θ0, loss, all⟩ := ((eventually_gt_atTop 0).and (((gen.tendsto_relImage p m (ρ₀.relComp (f₀ E))).eventually_le_const sq).and
    (eventually_curry_iff.1 (deep.le (h₁.and (h₂.and h₃)))))).exists
  have εθ := mul_pos ε0 θ0
  have εθ' := mul_lt_mul_of_pos_right ε1 θ0
  filter_upwards [Ioo_mem_nhdsGT εθ] with s ⟨s0, small⟩
  filter_upwards [all, eventually_all.2 fun n => Metric.tendsto_nhds.1 (h.layer (θ := θ) (t := θ - 3 * (ε * θ)) deep sc p m r (d n)
    (R₀ := ρ₀.relComp (f₀ E)) (by simp [hr, ← hρ, ← comm]) (hd n) s0 (by linarith) (by linarith)) ε ε0]
    with i ⟨h₁, h₂, h₃⟩ law
  have low {K : Lin} [Tensor K] [ValuedField K] {t} (X : K.Sub Unit) (Y : (K.Red θ).Sub Unit) (a : 2 * (ε * θ) ≤ t) (b : t + s ≤ θ) :
      exc (redMod s X) (layerAt Y s t) ≤ exc (redMod θ X) Y / ε :=
    layerAt_redMod (θ := θ) s0 le_rfl (by linarith) X ▸ rankModulo_layerAt_le_div _ _ s0 le_rfl b ε0 θ0 (by linarith)
  refine ⟨layerAt (redMod θ (τ.N i) ⊓ (redMod θ (ρ i)).relImage (Z (θ, i))) s (2 * (ε * θ)),
    (layerAt_mono inf_le_left le_rfl).trans_eq (layerAt_redMod s0 (by linarith) (by linarith) _), fun z => layerAt (Y θ i z) s (θ - 3 * (ε * θ)),
    fun z => on_layerAt (oY ..), (low _ _ le_rfl (by linarith)).trans ((div_le_iff₀ ε0).2 (h₁.trans (by linarith))), ?_, ?_, fun n => ?_⟩
  · have pos : 0 < 1 - 6 * ε := by linarith
    have r0 := τ.pos i
    grw [(w i).mono fun z => show exc _ _ ≤ (exc (Z (θ, i)) (redMod θ (τ.ker i z) ⊔ B ⟨(θ, i), z⟩) +
      τ.r i * exc ((redMod θ (ρ i)).relComp (redMod θ (e i))) (redMod θ (r i))) / (1 - 6 * ε) from ?_]
    · simp only [Target.share, pow_unit, Target.reduce_ker, Target.reduce_r, Weight.div_const, Weight.map_add, Weight.const, Weight.IsMean.mass_eq] at h₂ ⊢
      gcongr ?_ / _; field_simp at h₂; linarith
    grw [← layerAt_sup s0 (by linarith) (by linarith) _ (τ.on_ker i z) (oY θ i z), rankModulo_layerAt_le_div _ _ s0 (by linarith) (by linarith) pos θ0 (by linarith), ← hY θ i z]
    gcongr ?_ / _
    have oρ : On Tᶜ (redMod θ (ρ i)) := Galois.Point.on _ (On.mono (o i) (by simp))
    have := τ.reduce.excess_inf_relImage_le (i := (θ, i)) oρ (oB ⟨(θ, i), z⟩) (oY θ i z) (Z _) z
    simpa using this
  · grw [(w i).mono fun z => show exc _ _ ≤ (exc (redMod θ (g i)) ((redMod θ (ρ i)).map .snd) + exc (redMod θ (a i z)) (B ⟨(θ, i), z⟩) +
      exc ((redMod θ (ρ i)).relComp (redMod θ (e i))) (redMod θ (r i))) / ε from ?_]
    · simp only [Weight.div_const, Weight.map_add, Weight.const, Weight.IsMean.mass_eq, div_le_iff₀ ε0]; linarith
    grw [low _ _ (by linarith) (by linarith), ← hY θ i z, Lax.inf_le, excess_triangle₄ _ ((redMod θ (ρ i)).relImage (B ⟨(θ, i), z⟩)) (Y θ i z),
      excess_triangle₄ (_ ⊓ _) (redMod θ (a i z) ⊓ (redMod θ (ρ i)).map .snd), excess_inf_inf, (flat_redMod θ _).inf_le_relImage
        (On.indep ((redMod θ).on (o i)) ((redMod θ).on (c.on_value 𝒱.on_value i z)) (by sites)), exc_relImage_le₂ (redMod θ (ρ i)) (redMod θ (ρ i))]
    simp
  · have far := gen.mean_dist val (((Tracks.sigma fun a => (Q.values_member q (m a)).copy (p a)).comap .fst).inf (Q.values_const q (f₀ E)) |>.map .snd)
    replace near : (q fun z => dist (b z) ((f₀ E).relImage (blockOf (Q.value z) p m))) ≤ ε ^ 2 := by
      rw [← (fnEmb S f₀).dist_eq] at near
      exact far.trans_le (by simpa [relImage, fnEmb, fnOver] using near)
    grw [← Real.dist_eq, dist_triangle, law n, Real.dist_eq]
    simp only [excMod_eq_excess _ _ s0]
    grw [v.abs_sub_le, le _ (by fun_prop) fun _ => abs_nonneg _, q.mono fun z => show |_| ≤ (dist (b z) ((f₀ E).relImage (blockOf (Q.value z) p m)) +
      dist (redMod θ ((ρ₀.relComp (f₀ E)).relImage (blockOf (Q.value z) p m))) ((redMod θ (ρ₀.relComp (f₀ E))).relImage (redMod θ (blockOf (Q.value z) p m)))) / ε from ?_]
    · grw [Weight.div_const, Weight.map_add, near, loss]; apply le_of_eq; field
    generalize (redMod θ (ρ₀.relComp (f₀ E))).relImage _ = V
    have up := rankModulo_layerAt_le_div (t := θ - 3 * (ε * θ)) (t' := θ - s) (redMod θ (ρ₀.relImage (b z))) V s0 (by linarith) (by simp) ε0 θ0 (by linarith)
    rw [layerAt_redMod s0 (by linarith) (by simp)] at up
    have lip (D X Y : (k₀.Red s).Sub Unit) : |exc D X - exc D Y| ≤ exc Y X + exc X Y := by
      have := excess_triangle₄ D X Y; have := excess_triangle₄ D Y X; have := exc_nonneg X Y; have := exc_nonneg Y X; grind
    grw [lip, up, low _ _ (by linarith) (by linarith), ← add_div, ← dist_eq_excess_add_excess, dist_triangle _ (redMod θ ((ρ₀.relComp (f₀ E)).relImage (blockOf (Q.value z) p m))),
      Spec.dist_le]
    gcongr (?_ + _) / _
    grw [relImage_relComp, dist_relImage]; simp

end RankTwoForms.Descent.Valued
