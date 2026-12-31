import Gln.GaussianModel.Foundations.Moduli.Subcurve.Curve
import Gln.GaussianModel.Foundations.Zeros.Square
import Gln.GaussianModel.Foundations.Zeros.TameProfiles

noncomputable section
namespace GaussianFoundations.Moduli.Subcurve
open Lin.Sub Filter Topology Set Sheaf Places Graphs MeasureTheory Rules
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} {ψ α₁ α₂ : Z → ℝ}

theorem box_eq_zero (c : Curve L Z) {m x y : ℝ} (hm : 0 ≤ m) (hx : 0 ≤ x) (hy : 0 ≤ y) (z : x * y = 0) : GraphBoxes.ℓ c m x y = 0 :=
  le_antisymm ((GraphBoxes.mono hm le_rfl le_rfl).trans ((GraphBoxes.zero hx hy).trans z).le) (GraphBoxes.nonneg ..)

theorem box_of_integral (p : IsProfile ψ) (p₁ : IsProfile α₁) (p₂ : IsProfile α₂) (k : Continuous ψ) (k₁ : Continuous α₁) (k₂ : Continuous α₂)
    (z : boxIntegral (GraphBoxes.ℓ c) ψ α₁ α₂ ≤ 0) : GraphBoxes.ℓ c (ψ 1) (α₁ 1) (α₂ 1) = 0 := by
  by_contra n
  refine z.not_gt (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (1, 1)) ?_ ?_
    (fun _ => mul_nonneg (Z.exp_pos _).le (GraphBoxes.nonneg ..)) (by simpa using n))
  · exact .mul (by fun_prop) ((GraphBoxes.continuous (c := c)).comp₃ k.fst'
      (.mul (.inv₀ (by fun_prop) fun _ => (Z.exp_pos _).ne') k₁.snd') (by fun_prop))
  · refine .intro ((p₂.compact.isCompact.mul p₁.compact.isCompact.inv).prod p₁.compact) fun x m => ?_
    have := Z.exp_pos x.1
    rw [box_eq_zero c (p.1 _) (mul_nonneg (by positivity) (p₁.1 _)) (p₂.1 _), mul_zero]
    contrapose! m
    have m₁ := subset_tsupport α₁ (right_ne_zero_of_mul (left_ne_zero_of_mul m))
    exact ⟨⟨_, subset_tsupport α₂ (right_ne_zero_of_mul m), x.2⁻¹, by simpa, by simp⟩, m₁⟩

namespace Seed
variable (b : Seed c)

theorem boxIntegral_le (fin : b.curve.square.Fin ψ) (p₁ : IsProfile α₁) (p₂ : IsProfile α₂)
    (z : ∀ σ θ, GraphBoxes.ℓ c (ψ σ) ((Z.exp σ)⁻¹ * α₂ θ) (α₁ (σ * θ)) = 0) : boxIntegral (GraphBoxes.ℓ b.curve) (Z.adj ψ) α₁ α₂ ≤ 0 := by
  have p := fin.1.profile
  have s {φ : Z → ℝ} (p : IsProfile φ) := p.smul b.ratio_pos.le
  obtain ⟨y, y', o, e, e'⟩ := b.exists_pair (GraphBoxes.Λ_eq (s p) (s p₂) (s p₁)) (GraphBoxes.Λ_eq fin.adj.1.profile p₁ p₂)
  have r₁ := o.fine.regular (s p₁)
  have r₂ := o.fine.regular (s p₂)
  have r₂' := o.fine'.regular p₂
  have const k J := c.σ.vanLaws.const k J
  have off (f : Frame b.curve) J : On f.Sᶜ (c.σ.van f.k J) := f.off (c.σ.vanLaws.on ..)
  have packed (f : Frame b.curve) {J} (r : c.Regular J) φ J' g :
      excMod J (perm g (f.K φ)) (perm g (pack f.Φ (c.σ.van f.k J'))) = excMod J (b.curve.K f.k φ) (c.σ.van f.k J') / f.k := by
    rw [excMod_perm r.integrable r.nonneg, Frame.K, excMod_pack r.integrable r.nonneg f.packing (c.C.neutral f.const) f.countable f.on
      (f.off (b.curve.on_K ..)) (off f _) (c.C.bundle_of_constant (const ..)), Nat.card_fin]
  have sections (f f' : Frame b.curve) {J} (r : c.Regular J) {φ} (fin : b.curve.square.Fin φ) J' {g : Equiv.Perm Site}
      (d : Disjoint f'.sites (g '' f.sites)) :
      f'.k * exc (f'.Γ (perm g (f.K φ))) (perm g (pack f.Φ (c.σ.van f.k J')) ⊔ pack f'.Φ (c.σ.van f'.k J)) ∈
        Icc (excMod J (b.curve.K f.k φ) (c.σ.van f.k J') / f.k - h1 ⊥ (f.K φ) (f'.k - ∫ v, J v))
          (excMod J (b.curve.K f.k φ) (c.σ.van f.k J') / f.k) := by
    have bdl : Bdl (f.K φ) := f.factor.bundle_kernel_of_finite fin
    have a := (b.curve.alg_perm (g := g)).2 (f.alg_K φ)
    have good : f'.Good (perm g (f.K φ)) :=
      ⟨⟨b.curve.reg_of_alg a, On.compl (On.image (f.on_pack (b.curve.on_K ..)) g) d⟩, Invariant.bdl_perm g bdl⟩
    have oX := On.compl (On.image (f.on_pack (c.σ.vanLaws.on _ J')) g) d
    have x := c.C.perm g (c.C.pack f.const (const _ J'))
    have e := f'.mul_exc_sections_inf_pack good oX (Class.top _) (off f' J)
    have t : (⊤ : L.Sub (Fin f'.k)).left Unit = ⊤ := by simp
    have one w : h1 ⊥ (perm g (f.K φ)) w = h1 ⊥ (f.K φ) w := by simpa using h1_perm g (isSubbundlePair_bot bdl) w
    have reg := c.reg_of_alg (b.alg_le a)
    rw [f'.packing.packs.pack_top, t, inf_top_eq, inf_top_eq] at e
    rw [e, ← packed f r φ J' g, ← one]
    exact ⟨sub_le_iff_le_add.2 (excMod_le_exc_sections_add_h1 c.σ (c.σ.dom_sheaf reg (On.mono good.1.2 f'.sub_σ)) good.2 x (On.mono oX f'.sub_σ) r _),
      Boxes.exc_sections_le_excMod r reg good.2 (On.mono good.1.2 f'.sub_σ) x (On.mono oX f'.sub_σ) _⟩
  have second k : excMod (y'.graph α₂) (b.curve.K k ψ) (c.σ.van k (y.graph (b.ratio • α₁))) ≤ 0 := by
    refine o.vanishes p₂ (b.curve.alg_K _ _) (b.curve.alg_of_const (const ..)) ((excMod_mono r₂.integrable r₂.nonneg (b.K_le p k) le_rfl).trans ?_)
    rw [← o.fine.apply_K (s p₁)]
    refine (Boxes.le_Λ o.fine (s p₂) (s p₁) _ k).trans ?_
    simp [e, boxIntegral, mul_left_comm _ b.ratio, GraphBoxes.smul _ _ _ b.ratio_pos, z]
  rw [← e']
  refine le_of_tendsto (Boxes.tendsto_Λ o.fine' p₁ p₂ _) ((eventually_gt_atTop 0).mono fun k pos => ?_)
  obtain ⟨f₂, rfl, -⟩ := exists_frame b.curve pos countable_empty
  rw [o.apply, o.apply_K p₂]
  refine o.vanishes p₁ (b.curve.alg_K _ _) (b.curve.alg_of_const (const ..)) ?_
  rw [← zero_mul (f₂.k : ℝ), ← div_le_iff₀ f₂.pos]
  refine ge_of_tendsto ((tendsto_h1 (isSubbundlePair_bot (f₂.factor.bundle_kernel_of_finite fin.adj))).comp
    (tendsto_atTop_add_const_right _ (-∫ v, y.graph (b.ratio • α₁) v) tendsto_natCast_atTop_atTop)) ((eventually_gt_atTop 0).mono fun k pos => ?_)
  obtain ⟨f₁, rfl, -⟩ := exists_frame b.curve pos countable_empty
  obtain ⟨g, d⟩ : ∃ g : Equiv.Perm Site, Disjoint f₂.sites (g '' f₁.sites) := Site.exists_disjoint f₁.factor.countable f₂.factor.countable
  have symm : f₂.Γ (perm g (f₁.K ψ)) = perm g (f₁.Γ (perm g⁻¹ (f₂.K (Z.adj ψ)))) := Factor.symm (F := f₁.factor.copy g) (G := f₂.factor) d.symm fin.1
  have up := nonpos_of_mul_nonpos_right ((sections f₁ f₂ (b.regular r₂') fin _ d).2.trans (div_nonpos_of_nonpos_of_nonneg (second _) f₁.pos.le)) f₂.pos
  rw [symm, ← (perm g⁻¹).excess_hom_eq, Hom.map_sup, perm_inv_perm, perm_inv_perm, sup_comm] at up
  exact sub_nonpos.1 ((sections f₂ f₁ r₁ fin.adj _ (g := g⁻¹) (by simpa [image_image] using (disjoint_image_iff g⁻¹.injective).2 d.symm)).1.trans
    (mul_nonpos_of_nonneg_of_nonpos f₁.pos.le up))

theorem smooth (h : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → GraphBoxes.ℓ c (x + y) x y = 0) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    GraphBoxes.ℓ b.curve (x + y) x y = 0 := by
  refine closure_minimal (s := Ioi (x + y)) (t := {m | GraphBoxes.ℓ b.curve m x y = 0}) (fun m (l : _ < m) => ?_)
    (isClosed_eq (GraphBoxes.continuous.comp (f := fun m => (m, x, y)) (by fun_prop)) continuous_const) (by simp)
  obtain ⟨A, t, one, -⟩ := b.curve.square.energy.exists_peak 1 one_pos
  replace t := t.smul (t := m) (by linarith)
  have k : Continuous fun σ => (Z.exp σ)⁻¹ := .inv₀ (by fun_prop) fun _ => (Z.exp_pos _).ne'
  obtain ⟨δ, pos, near⟩ := Metric.eventually_nhds_iff.1
    (ContinuousAt.eventually_lt (x₀ := 1) (f := fun σ => (Z.exp σ)⁻¹ * y + x) ((k.mul_const y).add_const x).continuousAt
      t.continuous.continuousAt (by simp [one]; linarith))
  obtain ⟨α, u, one', le, small⟩ := b.curve.square.energy.exists_peak 1 (half_pos pos)
  have fin : b.curve.square.Fin (m • A) := t.fin
  have p : IsProfile α := (Square.Fin.isOpen u.fin).profile
  simpa [Flow.adj, one, one'] using box_of_integral fin.adj.1.profile (p.smul hx) (p.smul hy) (k.mul (t.continuous.comp continuous_inv))
    (u.continuous.const_smul x) (u.continuous.const_smul y) <| b.boxIntegral_le fin (p.smul hx) (p.smul hy) fun σ θ => by
    have e := Z.exp_pos σ
    have n₁ := (p.smul hx).1 (σ * θ)
    have n₂ := mul_nonneg (inv_pos.2 e).le ((p.smul hy).1 θ)
    by_cases z : α θ = 0 ∨ α (σ * θ) = 0
    · exact box_eq_zero c (fin.1.1 σ) n₂ n₁ (by rcases z with z | z <;> simp [z])
    refine le_antisymm ((GraphBoxes.mono (le_trans ?_ (near (y := σ) ?_).le) le_rfl le_rfl).trans (h n₂ n₁).le) (GraphBoxes.nonneg ..)
    · gcongr; exacts [mul_le_of_le_one_right hy (le θ), mul_le_of_le_one_right hx (le _)]
    · rw [← dist_mul_right σ 1 θ, one_mul]
      linarith [dist_triangle_right (σ * θ) θ 1, small _ (not_or.1 z).1, small _ (not_or.1 z).2]

end Seed
end GaussianFoundations.Moduli.Subcurve
