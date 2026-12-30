import Gln.GaussianModel.RankTwo.MainComponent.ConservationLaw.Main
import Gln.GaussianModel.RankTwo.Points.Rows.Algebraic

noncomputable section
namespace RankTwoForms.Component.JetRanks
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Points Points.Grid

section
variable {K : Lin} [Tensor K] [ValuedField K] {φ : K.Map Unit Unit} {S : Set Site} {C : K.Sub Unit} {I Y : K.Mod Unit}

theorem act_mul_eq (o : On Sᶜ φ.graph) (s : Lies S I) (y : Lies Sᶜ Y) : φ.act (I * Y) = I * φ.act Y := by
  have k := smul_relImage (I := I) (Y := Y) (R := φ.graph)
  simp only [← act_eq_relImage, ← mul_eq_smul, pow_unit] at k
  refine (k.trans (inf_of_le_left (span_le_iff.1 ?_))).symm
  rw [span_act, span_mul, Lin.Map.image_le_iff]; exact fun _ m => Lin.Map.mem_preimage.2 (mem_of_rk_tens (Tensor.rk_tens o (by simpa using Lies.span s)) m.1)

theorem exists_plain (c : S.Countable) (o : On Sᶜ φ.graph) (h : φ.act (ball 0) ≋ lat C) : ∃ e ψ : K.Map Unit Unit, On Sᶜ e.graph ∧ On Sᶜ ψ.graph ∧
    e.act (ball 0) = lat C ∧ Function.Bijective ψ ∧ ψ.act (ball 0) ≤ ball 0 ∧ ball 0 ≲ ψ.act (ball 0) ∧ ∀ A, ψ.preimage (e.preimage A) = φ.preimage A := by
  obtain ⟨k, l⟩ := h.2; rw [twist_le_iff, ← act_ball] at l
  have w := (h.1.submodulePreimage_mono φ).mono (act_le_iff.1 le_rfl) le_rfl
  obtain ⟨t, u⟩ : ball 0 ≲ ball (-k) ⊓ φ.submodulePreimage (lat C) := .inf (by within) w
  obtain ⟨χ, b, e, p⟩ := exists_act_lat_off (M := ball (-k) ⊓ φ.submodulePreimage (lat C)) c (Class.inf _ (by sites) (Lies.lies_submodulePreimage (by
    rw [← span_lat C, ← h.span_eq, span_act]; have := Class.HasMap.image o (Lies.span (lies_ball Sᶜ 0)); sites) o))
  rw [show span (ball (-k) ⊓ φ.submodulePreimage (lat C)) = ⊤ from top_unique (le_trans (by simp) (span.toLax.mono u)), lat_top] at e
  have i : (χ.inv b).act (ball (-k) ⊓ φ.submodulePreimage (lat C)) = ball 0 := by rw [← e, ← act_comp, χ.inv_comp, act_one]
  refine ⟨φ * χ, χ.inv b * scalarMap t, Class.HasMap.comp o p, ((On Sᶜ).subring Unit).mul_mem (Class.HasMap.inv p b) (by simp [Class.HasMap]), ?_,
    (Equiv.ofBijective χ b).symm.bijective.comp (scalarMap_bijective t), ?_, ?_, fun A => ?_⟩
  · rw [ValuedField.act_mul, e, act_inf_preact, inf_of_le_right l]
  · rw [ValuedField.act_mul, act_scalarMap]; exact (act_mono _ u).trans i.le
  · rw [ValuedField.act_mul, act_scalarMap]; exact (Within.act within_of_full _).mono i.ge le_rfl
  rw [Lin.Map.mul_eq_comp, Lin.Map.preimage_comp, ← Lin.Map.preimage_comp (χ.inv b), Lin.Map.mul_eq_comp, Lin.Map.comp_assoc, χ.comp_inv, φ.comp_one]
  nth_rw 1 [← image_scalarMap t (φ.preimage A)]; rw [Lin.Map.preimage_image, (Lin.Map.injective_iff _).1 (scalarMap_bijective t).1, sup_bot_eq]

end

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} {Λ : Levels W} {A : F.Pt → F.K.Sub Unit} {C : F.K.Sub Unit}
  {φ : F.K.Map Unit Unit} {σ a b : ℝ}

theorem ColumnBound.preimage (h : ColumnBound Λ A C σ a) (off : ∀ z, On Λ.sitesᶜ (A z)) (le : ∀ z, A z ≤ C) (o : On Λ.sitesᶜ φ.graph) (e : φ.act (ball 0) = lat C) :
    ColumnBound Λ (φ.preimage <| A ·) ⊤ σ a := by
  have r : φ.range = C := by simpa using congrArg (span ·) e
  have c : On Λ.sitesᶜ C := r ▸ Class.HasMap.image o (Class.top _)
  have key (Θ z) {Z} (s : On Λ.sites Z) : φ.submodulePreimage (ball Θ ⊔ sub (Z ⊔ A z)) = ball Θ ⊔ sub (Z ⊔ φ.preimage (A z)) := by
    have mul {B} (o : On Λ.sitesᶜ B) : ball Θ ⊔ sub (Z ⊔ B) = (ball 0 ⊔ sub Z) * (ball Θ ⊔ sub B) := by rw [sup_mul_eq]; simp [sup_assoc, sup_comm (sub B)]
    have p : On _ _ := Class.HasMap.preimage o (off z); have q := off z
    have : (ball Θ ⊔ sub (Z ⊔ A z)) ⊓ sub C = φ.act (ball Θ ⊔ sub (Z ⊔ φ.preimage (A z))) := by
      rw [mul q, mul p, ← mul_inf_sub, act_mul_eq o (by sites) (by sites), act_sup, act_ball, e, act_sub, φ.image_preimage, r, inf_of_le_right (le z), twist_lat,
        sup_comm (ball Θ), sup_inf_assoc_of_le _ (sub_le_sub_iff_le.2 (le z)), inf_comm (ball Θ), sup_comm (sub (A z))]
    have := congrArg φ.submodulePreimage this
    rwa [preact_inf, preact_sub, top_unique (Lin.Map.image_le_iff.1 r.le), Lax.map_top, inf_top_eq, preact_act,
      sup_of_le_left (b := sub φ.ker) (le_sup_of_le_right (sub_le_sub_iff_le.2 (le_sup_of_le_right (φ.preimage_mono bot_le))))] at this
  have (M n : ℕ) (Θ l y) : columnLen F Λ M (n := n) (φ.preimage <| A ·) ⊤ Θ 1 (steps Θ 1) l y = columnLen F Λ M A C Θ 1 (steps Θ 1) l y := funext fun x => by
    simp only [columnLen, ← key _ _ (on_zeros ..), ← preact_finsetInf]
    have p := on_polys F Λ fun i => F.p i * M
    generalize q : (steps Θ 1).sup (α := F.K.Mod Unit) _ = I
    have s : Lies Λ.sites I := by rw [← q]; sites
    have i : I ≤ ball 0 := q ▸ Finset.sup_le fun t m => (twist_le _ (nonneg_of_mem_steps one_pos t m)).trans (lat_le_ball _)
    have k := act_mul_eq o s (lies_ball _ 0); rw [e, mul_lat, mul_ball_eq, twist_zero] at k
    rw [len_preact (by simp only [preact_finsetInf, key _ _ (on_zeros ..), inf_comm I]; exact within_of_full), lat_top, inf_of_le_left i, k, lat, inf_comm _ (ball 0),
      ← inf_assoc, inf_of_le_left i]
  simpa only [ColumnBound, this] using h

theorem algebraic_preimage [IsRich L] {l} (h : F.Algebraic l A b) (le : ∀ z, A z ≤ φ.range) : F.Algebraic l (φ.preimage <| A ·) b := fun Λ p δ o => by
  obtain ⟨B, a, t, n⟩ := h Λ p (δ / 4) (by positivity)
  obtain ⟨s, inv⟩ : ∃ s : F.K.Map Unit Unit, ∀ x, φ (s (φ x)) = φ x := by
    obtain ⟨C, -, c⟩ := rich_top.exists_isCompl (le_baseConstantPart (X := φ.range) trivial)
    obtain ⟨D, -, d⟩ := rich_top.exists_isCompl (le_baseConstantPart (X := φ.ker) trivial)
    have (y : _) : ∃ x ∈ D, φ x = projAlong c y := Lin.Map.mem_image.1 <| by
      have := congrArg φ.image d.sup_eq_top; rw [φ.image_sup, φ.image_preimage, inf_bot_eq, bot_sup_eq] at this; exact this ▸ projAlong_mem c y
    choose s m e using this
    refine ⟨⟨s, φ.graph.relSymm.relComp (projAlong c).graph ⊓ D.comap .snd, fun x y => ?_⟩, fun x => (e _).trans (by simp)⟩
    suffices φ y = projAlong c x ∧ y ∈ D ↔ s x = y by simpa [eq_comm (a := φ y)]
    exact ⟨fun h => sub_eq_zero.1 (Lin.Sub.mem_bot.1 (d.inf_eq_bot.le (Lin.Sub.mem_inf.2 ⟨by simp [e, h.1], sub_mem (m x) h.2⟩))), fun h => h ▸ ⟨e x, m x⟩⟩
  obtain ⟨ψ, _, e⟩ := F.limit.exists_lim_map s; obtain ⟨Z, _, k⟩ := F.limit.exists_lim φ.ker
  let R (i) := ((Z i).comap (.snd - .fst)).relComp (ψ i).graph
  have image (i X) : (R i).relImage X = (ψ i).image X ⊔ Z i := by
    ext y; simp [R, Lin.Sub.mem_sup, Lin.Sub.Rel.eq_1 (.comap ..), ← eq_sub_iff_add_eq']
  have := a.hasLim; have : HasLim R := by unfold R Lin.Sub.relComp; infer_instance
  refine ⟨_, a.relImage R, t.relImage (fun i => (F.p i).2.pos) p.le (by linarith) _, n.mono fun z n => ?_⟩
  simp only [Far.valueOf, image] at n ⊢
  have := a.hasLim (fun i => (z i).1 * farMat (F.p i) (z i).2) fun i => farDir (F.p i) (z i).2
  set X := fun i => onFar (F.p i) (B i) (z i).1 (z i).2
  have : HasLim fun i => (ψ i).image (X i) := by unfold Lin.Map.image Lin.Sub.relImage; infer_instance
  change dist _ (F.limit.lim fun i => (ψ i).image (X i) ⊔ Z i) ≤ δ
  have up : rk (F.limit.lim fun i => (ψ i).image (X i) ⊔ Z i) ≤ rk (F.limit.lim X) + rk (F.limit.lim Z) :=
    le_of_tendsto_of_tendsto' (F.limit.tendsto_rk _) ((F.limit.tendsto_rk X).add (F.limit.tendsto_rk Z)) fun i => (rk_sup_le ..).trans (by grw [Lin.Map.rk_image_le])
  have low : s.image (F.limit.lim X) ⊔ φ.ker ≤ F.limit.lim fun i => (ψ i).image (X i) ⊔ Z i := le_trans (sup_le_sup (by
    simpa [ValuedLimit.lim, Lin.Map.image] using F.limit.point.image_le (f := ultralimitMap F.𝒰 ψ) (f' := s) (by simpa [ValuedLimit.lim] using e) (ulim F.𝒰 X)) k.ge) (F.limit.sup_lim_le ..)
  have : φ.preimage (A z) ≤ s.image (A z) ⊔ φ.ker := fun x m =>
    Lin.Sub.mem_sup.2 ⟨_, Lin.Map.mem_image.2 ⟨_, Lin.Map.mem_preimage.1 m, rfl⟩, _, by simp [inv], add_sub_cancel ..⟩
  have a := (excess_mono₃ this low).trans ((excess_sup_sup ..).trans (add_le_add (s.excess_image_le₄ ..) (excess_self₃ _).le))
  rw [k] at up; have b := φ.rk_exact (φ.preimage (A z))
  rw [φ.image_preimage, inf_of_le_right (le z), inf_of_le_right (φ.preimage_mono bot_le)] at b
  have d (X Y : F.K.Sub Unit) : dist X Y = 2 * exc X Y + rk Y - rk X := by simp only [dist_eq_excess_add_excess, exc, sup_comm]; ring
  rw [d] at n ⊢; linarith

end RankTwoForms.Component.JetRanks
