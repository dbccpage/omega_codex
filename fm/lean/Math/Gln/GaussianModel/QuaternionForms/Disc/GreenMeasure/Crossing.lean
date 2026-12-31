import Gln.GaussianModel.QuaternionForms.Disc.GreenMeasure.Origin

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Green
open scoped ENNReal PowerSeries

variable {F E E' D R R' κ : Type} [VField F] [VComplete F] [VField E] [VField E'] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D]
  [NRing R] [NRing R'] {c : Const F →ᵣ R} {e : Const F →ᵣ 𝒪 E} {S : Scaling F D} (Δ : Disc S) {B C P Q : Profile D} {σ : D} {s r : ℝ} {a : Pair F}
  {x y : Point e} [VComplete E]

namespace Green

theorem cofinite_ker (d : x.depth ≠ 0) (d' : y.depth ≠ 0) (B P) : Cofinite (Δ.ker B x ⊔ Δ.ker P y) := by
  obtain ⟨A, l⟩ := B.exists_inside
  obtain ⟨z, h⟩ := (far_apart Δ.frames).and (far_pair ((RIdeal.stab (Δ.ker P y)).comap (x.hom.series.toRingHom.comp Δ.pair.toRingHom))
    ((far_apart Δ.frames).mono fun a p => by simpa [Δ.pair_fst (p.symm.apply 0).symm, Δ.actOver_apply] using Δ.actOver_mem_stab y (Δ.apart_frame p))
    ((far_apart Δ.frames).mono fun a p => by simpa [Δ.pair_snd (p.symm.apply 0).symm] using C_mem_stab Δ.toPreDisc y (x.hom.apart (Δ.apart_frame p))))
  obtain ⟨f, p, k⟩ := Δ.exists_eqn l z
  choose m q b _ H using exists_basis Δ.toPreDisc
  have := isLat (H B E e x d)
  exact cofinite_sup (H P E e y d') (H A E e x d) (k.spans.ker_le (h f p).1 x) (k.vanishes.mem_ker (h f p).1 x) (h f p).2

theorem len_le_of_inside (d : x.depth ≠ 0) (d' : y.depth ≠ 0) {J t} (h : ∀ Q, Q ⋐ P → SLen J (Δ.ker B x ⊔ Δ.ker Q y) ≤ t) :
    SLen J (Δ.ker B x ⊔ Δ.ker P y) ≤ t := by
  have := cofinite_ker Δ d d' B P
  refine len_le_of_levels fun s => ?_
  have c : Continuous fun Q : Profile D => t + .ofReal s * .ofReal (P.mass - Q.mass) :=
    continuous_const.add ((ENNReal.continuous_const_mul (by simp)).comp (ENNReal.continuous_ofReal.comp (by fun_prop)))
  refine isClosed_Ici.mem_of_frequently_of_tendsto (P.frequently_inside.mono fun Q l => ?_) (c.tendsto' P t (by simp))
  rw [← Δ.len_ker d' l.le, sup_assoc]
  exact (SLen.triangle ..).trans (add_le_add (h Q l) ((SLen.sup_sup ..).trans (by simp)))

theorem len_crossing_finite (d : x.depth ≠ 0) (d' : y.depth ≠ 0) (t : x.depth ≠ ∞) : SLen ⊤ (Δ.ker B x ⊔ Δ.ker P y) = Δ.G (B.adj.conv P) x y := by
  have g P : Δ.G (B.adj.conv P) x y = ∫⁻ σ, Δ.G P (S.move σ x) y ∂B.measure := by simp only [Δ.G_move_left]; exact B.lintegral_adj_conv ..
  obtain ⟨z, h⟩ := (len_jets Δ B d t y).and (far_apart Δ.frames)
  refine le_antisymm (len_le_of_inside Δ d d' fun Q l => ?_) (le_of_inside (f := (B.adj.conv ·)) (by fun_prop) fun Q l => (g Q).trans_le ?_)
  · obtain ⟨A, l, m⟩ := l.exists_between
    obtain ⟨f, p, k⟩ := Δ.exists_eqn l z
    refine (SLen.anti_right (sup_le_sup_left (img_le.2 (k.vanishes.mem_ker (h f p).2 y)) _)).trans ?_
    rw [(h f p).1, g]; exact lintegral_mono fun σ => Δ.len_le_G k.spans m (by simp [d]) d'
  · obtain ⟨f, p, k⟩ := Δ.exists_eqn l z
    exact ((lintegral_mono fun σ => Δ.G_le_len k.vanishes).trans (h f p).1.ge).trans (SLen.anti_right (sup_le_sup_left (k.spans.ker_le (h f p).2 y) _))

end Green

theorem Disc.len_crossing (d : x.depth ≠ 0) (d' : y.depth ≠ 0) : SLen ⊤ (Δ.ker B x ⊔ Δ.ker P y) = Δ.G (B.adj.conv P) x y := by
  wlog l : y.depth ≠ ∞ ∨ x.depth = ∞ ∧ y.depth = ∞ ∧ B.mass ≤ P.mass generalizing B P x y
  · rw [sup_comm, this d' d (by grind), ← Δ.G_adj]; simp
  obtain t | ⟨t, t', l⟩ := l
  · rw [sup_comm, len_crossing_finite Δ d' d t, ← Δ.G_adj]; simp
  obtain rfl | n := eq_or_ne B 0
  · simp
  have p := Profile.mass_pos.2 n
  rw [Δ.G_origin_right t', t, ENNReal.mul_top (by simp [p.trans_le l, n]), sup_eq_left.2]
  · refine ENNReal.eq_top_of_forall_nnreal_le fun r => le_trans ?_ (SLen.anti_right (le_sup_left (b := deep (r / B.mass))))
    rw [← Δ.ker_zero x, Δ.len_ker d B.zero_le, ← ENNReal.ofReal_mul (by positivity)]; simp [n]
  rw [Δ.residue.depth_eq_top_iff.1 t, Δ.residue.depth_eq_top_iff.1 t', ker_origin, ker_origin]
  exact RIdeal.push_mono _ (Δ.order_anti l)

namespace Green
open Series (inVar C_apart₁ coeff_apart₁)

theorem rem_mem [Fintype κ] {p : κ → R} {b} {f g g₁ g₂ : R⟦X⟧} {I} (h : IsBasisMod PowerSeries.C I p b) (e : I = img g) (a : (g₁, g₂) ⫫ (g, p, b))
    (m : inVar (0 : Fin 2) f ∈ img (inVar 0 g) ⊔ (img (inVar 1 g₁) ⊔ img (inVar 1 g₂))) (i) : .C (h.rem f i) ∈ img g₁ ⊔ img g₂ := by
  let Φ : MvPowerSeries (Fin 2) R →+* R⟦X⟧⟦X⟧ := Series.curry.toRingHom.comp (Series.rename ⟨![.inr (), .inl ()], by decide⟩)
  have fst f : Φ (inVar 0 f) = .C f := (congrArg Series.curry (Series.rename_inVar ..)).trans (Series.curry_rename_inr f)
  have snd f : Φ (inVar 1 f) = .map PowerSeries.C f := (congrArg Series.curry (Series.rename_inVar ..)).trans (Series.curry_rename_inl f)
  let Λ : MvPowerSeries (Fin 2) R →+ R⟦X⟧ := .mk' (fun q => .mk fun n => h.rem ((Φ q).coeff n) i) fun _ _ => by ext; simp
  have lin {k : R⟦X⟧} (a : k ⫫ (g, p, b)) q : Λ (inVar 1 k * q) = k * Λ q := by
    have c {x : R} (a : x ⫫ (g, p, b)) f : h.rem (.C x * f) i = x * h.rem f i := by
      simp only [apart_prod] at a
      rw [h.rem_eq (r := fun j => x * h.rem f j), (a.2.1.symm.apply i).comm.left_comm, h.idem_rem]
      simpa [mul_sub, Finset.mul_sum, fun j => ((C_apart₁ a.2.2).symm.apply j).comm.left_comm, e] using (C_apart₁ a.1).comm.mem_stab _ (e.le (h.sub_rem f))
    ext n; simp [Λ, snd, PowerSeries.coeff_mul, c (coeff_apart₁ a)]
  obtain ⟨q, m⟩ := mem_img_sup.1 m
  obtain ⟨q₁, q₂, m⟩ := mem_img_sup_img.1 m
  refine mem_img_sup_img.2 ⟨Λ q₁, Λ q₂, ?_⟩
  rw [← lin (prod_apart.1 a).1, ← lin (prod_apart.1 a).2, ← map_add, ← m]
  have z f : h.rem (g * f) = 0 := h.rem_eq_zero.2 (by simp [e])
  ext (_ | n) <;> simp [Λ, fst, z]

theorem deep_le_inside (f : B.FitsInside C P) (d : x.depth ≠ 0) (d' : y.depth ≠ 0) (o : 0 ≤ s) (h : Δ.G P x y ≤ .ofReal s) :
    deep s ≤ Δ.ker B.adj x ⊔ Δ.ker C y := by
  obtain ⟨B', C', P', lb, lc, lp, f⟩ := f.exists_room
  obtain ⟨β, n, fit, l⟩ := ((Profile.thin_ne_zero 1).and (lb.thin_left.and (P'.tendsto_thin_adj_conv.eventually lp.eventually_left))).exists
  obtain ⟨m, p, b, lies, H⟩ := exists_basis Δ.toPreDisc β
  specialize H E e x d
  choose k lk ek using fun P (x : Point e) => exists_generator Δ.toPreDisc P x
  have lK P (x : Point e) : Lies (range (Δ.frames 0)) (Δ.ker P x) := (lk P x).of (by simp +contextual [ek])
  have away {α : Type} [MulAction 𝔖 α] {a : α} (l : Lies (range (Δ.frames 0)) a) : Δ.perm 1 • a ⫫ Δ.frames 0 := by
    exact Δ.perm_apart (Δ.apart_others_of_lies l) one_ne_zero
  have := cofinite_ker Δ d d' B.adj C
  obtain ⟨u, eu⟩ := exists_pull_eq (Δ.ker B.adj x ⊔ Δ.ker C y)
  have dvd (g : 𝔖) w : .C w ∈ g • (Δ.ker B.adj x ⊔ Δ.ker C y) ↔ w ∈ g • img u := by rw [RIdeal.mem_copy, RIdeal.mem_copy, ← eu]; simp
  obtain ⟨g, eg, ag⟩ := exists_img_apart (a := Δ.perm 1 • u) (RIdeal.copy_img (a := u) ▸ away (a := img u) ((lies_pair (lK B.adj x) (lK C y)).of fun g e => by
    simp only [Prod.smul_mk, Prod.mk.injEq] at e
    ext w; rw [← dvd, ← eu]; simp [e]))
  refine (deep_le_img (w := u) (s' := 0) (within_iff_rks.2 ⟨by simp, (rks_le_one ..).antisymm (Valued.LengthLaw.le_rks_of_lt fun r t => ?_)⟩)).trans
    (img_le.2 (eu.ge (self_mem_img u)))
  by_contra! small
  have mul φ (m : φ ∈ Δ.ker P' y) i : g • Δ.perm 1 • u ∣ H.rem φ i := by
    have := (Δ.binomial (i := (0 : Fin 2)) (y := .pt y) (f.fits.mono le_rfl lc.le le_rfl) zero_ne_one (by simp) (by simp)).trans
      (sup_le_sup_right (Δ.binomial_mid (y := .pt x) fit.fits zero_ne_one (by simp) (by simp)) _)
    simp only [Δ.𝒦_pt] at this
    rw [← mem_img, eg, ← RIdeal.copy_img, ← dvd, RIdeal.copy_sup, ek B.adj, ek C, RIdeal.copy_img, RIdeal.copy_img]
    exact rem_mem H (ek β x) ((lies_pair (lk β x) (lies.of (by simp +contextual [funext_iff, ← map_smul]))).of_frame ((away (lk _ _)).prod (away (lk _ _))))
      (by simpa [ek, sup_assoc] using this (RIdeal.mem_push _ (a := φ) (by simpa using m))) i
  have le : Δ.ker P' y ≤ Δ.ker β x ⊔ deep r := fun φ m => by
    refine sub_add_cancel φ _ ▸ Submodule.add_mem_sup (H.sub_rem φ) (sum_mem fun i _ => mem_deep.2 fun n => ?_)
    obtain ⟨g', e, a⟩ := ag.symm.exists_copy (H.rem φ i)
    have e := forall_mem_range (p := fun s => g' s = s).2 (Frame.smul_eq_iff.1 e)
    have j := mul (g' • φ) ((lK P' y).fixed e ▸ RIdeal.smul_mem_copy.2 m) i
    rw [← H.smul_rem (by simp) ((lies_pair (lK β x) (lies.of (by simp +contextual [funext_iff, ← map_smul]))).fixed e)] at j
    erw [MvPowerSeries.coeff_mul_C]
    exact (le_v_of_rks ((rks_smul g').symm.trans ((separated j a.symm r).resolve_left (by simp [small.ne])))).trans (v_le_mul_left (𝒪.v_nonneg _) _)
  have := SLen.anti_right (X := ⊤) (sup_le le_sup_left le)
  rw [Δ.len_crossing d d', ← Δ.ker_zero x, Δ.len_ker d β.zero_le] at this
  grw [← Δ.G_mono l.le, Δ.G_smul, ← this, mul_left_comm, ← ENNReal.ofReal_mul (by simp)] at h
  simp [n, o, t.not_ge] at h

end Green

theorem Disc.deep_le (f : B.Fits C P) (d : x.depth ≠ 0) (d' : y.depth ≠ 0) (h : Δ.G P x y ≤ .ofReal s) : deep s ≤ Δ.ker B.adj x ⊔ Δ.ker C y := by
  wlog o : 0 ≤ s generalizing s
  · exact le_top.trans (deep_of_nonpos (E := E) (ι := Unit) le_rfl ▸ this (h.trans (by gcongr; linarith)) le_rfl)
  have := cofinite_ker Δ d d' B.adj C
  exact le_of_levels fun r => bot_unique <| (SLen.anti_right le_sup_left).trans <|
    len_le_of_inside Δ d d' fun Q l => (SLen.eq_zero (deep_le_inside Δ (f.inside_right l) d d' o h)).le

end QuaternionForms
