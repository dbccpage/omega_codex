import Gln.GaussianModel.QuaternionForms.Zeros.Lattice.CommonZeros

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory MvPowerSeries Resultant Variety
open scoped ENNReal NNReal

variable {A E B B' R R' ι ι' κ : Type} [Ring A] [VField E] [NRing B] [NRing B'] [NRing R] [NRing R'] [Fintype ι] [Fintype ι'] [Fintype κ]
  {Z : Variety B R ι} {y : Pt B} {n : ι → ℝ≥0}

namespace Resultant
variable (e : κ ⊕ ι ≃ ι')

def merge : MvPowerSeries κ (MvPowerSeries ι A) →+* MvPowerSeries ι' A := (Series.rename e.toEmbedding).comp Series.uncurry

theorem bijective_merge : Bijective (merge (A := A) e) :=
  Bijective.comp (g := Series.rename e.toEmbedding) ⟨Series.rename_injective _, fun f => ⟨Series.rename e.symm.toEmbedding f, by simp⟩⟩ Series.curry.symm.bijective

theorem seriesQuotientLength_merge (s : Set (MvPowerSeries κ (MvPowerSeries ι (𝒪 E)))) : seriesQuotientLength (merge e '' s) = colen ((Len.along C).along C) s := by
  rw [← colen_image _ (bijective_merge e), seriesQuotientLength, along_along, along_along]; congr 2; ext1; simp [merge]

theorem anchored_of_comap {φ : B →ᵣ B'} {x : Pt B'} (e : x.comap φ = y) [h : y.IsAnchored] : x.IsAnchored := ⟨(h.out.preimage φ).mono (by simpa)⟩

section
variable [VComplete E] {f : ι → PowerSeries (𝒪 E)} {ϖ : ι → 𝒪 E} {a : ι → MvPowerSeries ι (𝒪 E)} {b : MvPowerSeries ι (𝒪 E)}

theorem Eqns.seriesQuotientLength_idem (h : Eqns n f ϖ a) (o : ∀ i, 0 < v (ϖ i : E)) (c : ∀ i, Commute b (a i)) {q : 𝒪 E} (i : q * q = q) (p : q ⫫ (ϖ, a, b)) :
    seriesQuotientLength (insert (1 - C q) (insert b (range a))) = .ofReal ‖(q : E)‖ * seriesQuotientLength (insert b (range a)) := by
  have : HasConst (𝒪 E) := ⟨_, _, _, VField.serves (E := E)⟩
  obtain ⟨N, u, z, r, s, t⟩ := h.exists_res_apart c p.symm
  obtain ⟨M, m⟩ := exists_level o
  obtain ⟨w, l, e⟩ := r (complete_levels M) (.id _) m
  have d : (w : E) ⫫ q := TendstoM.apart (l := atTop) (f := fun n => (u (n * (M + 1)) : E))
    (tendstoM_of_v fun s => (eventually_ge_atTop ⌈s⌉₊).mono fun n k => by simpa [v_sub_comm] using le_v_of_le (mem_levels_mul.1 (l _)) (Nat.ceil_le.1 k))
    (s.of fun g e => funext fun n => congrArg 𝒪.val (congrFun e _))
  have e₀ := e Len ∅ (by simp)
  have e₁ := e Len {1 - q} (by rintro _ rfl; apart)
  simp only [MvPowerSeries.map_id, RingHom.id_apply, image_id', image_empty, union_empty, image_singleton, union_singleton, map_sub, map_one] at e₀ e₁
  have k := (𝒪.coe_apart_iff.1 d).comm.eq
  have : sumOfImages₄ {w, 1 - q} = img (q * w + (1 - q)) := by
    refine (imgs_insert_eq_img_sup ..).trans (le_antisymm (sup_le (img_le_img.2 ⟨q + (1 - q) * w, ?_⟩) (img_le_img.2 ⟨1 - q, ?_⟩))
      (img_le.2 (mem_img_sup_img.2 ⟨q, 1, by simp [k]⟩))) <;> simp [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, i, Commute.right_comm k]
  rw [seriesQuotientLength, seriesQuotientLength, e₀, e₁, colen, colen, this, imgs_insert_eq_img_sup, mul_left_comm]
  simpa using congrArg ((N : ℝ≥0∞) * ·) (len_mix (e := (q : E)) (a := (w : E)) (b := 1) (congrArg 𝒪.val i) q.v_nonneg (𝒪.coe_apart d.symm) (by apart))

theorem Eqns.seriesQuotientLength_further (h : Eqns n f ϖ a) (o : ∀ i, 0 < v (ϖ i : E)) (c : ∀ i, Commute b (a i)) {m : κ → ℝ≥0} {f' : κ → PowerSeries (𝒪 E)}
    {ϖ' : κ → 𝒪 E} {a' : κ → MvPowerSeries ι' (𝒪 E)} (var : ∀ j, IsVar (m j) (f' j)) (p : Pairwise fun i j => f' i ⫫ f' j) (q : ∀ j, f' j ⫫ (ϖ, a, b))
    (o' : ∀ j, 0 < v (ϖ' j : E)) (d : ∀ j, C (ϖ' j) ∣ a' j - Series.inVar (e (.inl j)) (f' j)) (c' : ∀ i j, Commute (a' i) (a' j))
    (k : ∀ x ∈ insert b (range a), ∀ j, Commute (merge e (C x)) (a' j)) :
    seriesQuotientLength (range a' ∪ (merge e <| C ·) '' insert b (range a)) = (∏ j, m j : ℝ≥0) * seriesQuotientLength (insert b (range a)) := by
  obtain ⟨a', rfl⟩ := (bijective_merge e).2.comp_left a'
  have inj := (bijective_merge (A := 𝒪 E) e).1
  have H : Eqns m (fun j => (Series.constHom ι _).series (f' j)) (fun j => C (ϖ' j)) a' :=
    ⟨fun j => (var j).map _, p.mono fun _ _ _ => by apart, fun i j => (c' i j).of_map inj, fun j => by
      obtain ⟨x, d⟩ := d j
      obtain ⟨x, rfl⟩ := (bijective_merge e).2 x
      refine ⟨x, inj ?_⟩
      rw [← NHom.series_inVar, show (Series.constHom ι _).series (Series.inVar j (f' j)) = MvPowerSeries.map C (Series.inVar j (f' j)) from rfl]
      simpa [merge, -Series.map_inVar] using d⟩
  obtain ⟨J, _, -, u, β, W, s, r⟩ := exists_basis var p q
  obtain ⟨M, l⟩ := exists_level o'
  have D : IsBasisMod C (⨆ j, img (a' j)) (fun j => C (u j)) fun j => (β j).map C := H.isBasisMod (by simpa only [Series.map_inVar] using! W.map (C (σ := ι)))
    ((complete_levels M).series ι) (.id _) fun j => mem_series_of_dvd dvd_rfl (l j)
  rw [range_comp, ← image_image (merge e) C, ← image_union, seriesQuotientLength_merge, colen_eq_sum _ D, ← ENNReal.ofReal_coe_nnreal, ← r E (.id _),
    ENNReal.ofReal_sum_of_nonneg (by simp), Finset.sum_mul]
  · exact Finset.sum_congr rfl fun j _ => h.seriesQuotientLength_idem o c ((W _ (.id _)).idem j) (s j).1
  · refine fun x m => ⟨fun j => (k x m j).of_map inj, fun j => (Series.C_apart ((Series.constHom ι _).series.apart (?_ : β j ⫫ x)).symm).comm⟩
    have := apart_prod.1 (apart_prod.1 (s j).2).2
    obtain rfl | ⟨i, rfl⟩ := m
    exacts [this.2, (this.1.symm.apply i).symm]

end

variable [y.IsAnchored] {a : ι → R} {e}

theorem tower {W : Variety R R' κ} {P : Variety B R' ι'} {z : Frame} (ap : Z.act ⫫ W.act) (act : ∀ a, a ⫫ z → P.act a = merge e (Z.act.series (W.act a)))
    {a' : κ → R'} {m : κ → ℝ≥0} {n' : ι' → ℝ≥0} (h : ∀ i, Z.Monic {y} i (n i) (a i))
    (k : ∀ j, ∃ ξ ϖ c, W.Param j (m j) ξ ∧ (∃ o, 0 < v (y o) ∧ Z.alg o = ϖ) ∧ a' j = ξ + W.alg ϖ * c)
    (hP : ∀ l, P.Monic {y} l (n' l) ((e.symm l).elim a' fun i => W.alg (a i))) (b : R') :
    ∫⁻ x, x.len b ∂P.common y (fun l => (e.symm l).elim a' fun i => W.alg (a i)) = ∫⁻ z, ∫⁻ x, x.len b ∂W.common z a' ∂Z.common y a := by
  have := W.hasConst_base
  obtain ⟨g', j, p', q', r, s⟩ := exists_fresh a' b (W.act, Z.act, P.act, z)
  simp only [apart_prod] at q' s
  have inv (g : 𝔖) (ϖ) : (∃ o, 0 < v (y o) ∧ Z.alg o = ϖ) → ∃ o, 0 < v (y o) ∧ Z.alg o = g • ϖ := fun ⟨o, l, e⟩ => ⟨g • o, by simpa, by simp [e]⟩
  obtain ⟨f, ϖ, sep, k'⟩ := exists_vars (Z := W) (n := m) (.refl κ) inv
    (fun i => let ⟨ξ, ϖ, c, p, s, e⟩ := k i; ⟨_, _, g' i • c, p.smul (g' i), inv (g' i) ϖ s, by simp [e]⟩) p' fun i => apart_prod.2 ⟨(q' i).1, (q' i).2.1⟩
  choose var S t d _ using k'
  choose o l t' using fun i => (t i).exists_fresh (S i) fun g e o h => ⟨by simpa using h.1, by simp [h.2, e]⟩
  obtain ⟨N, u, w, res, uZ, -⟩ := Eqns.exists_res_apart (a := fun i => W.act (g' i • a' i)) ⟨var, sep, fun i j => (commute_of_pairwise p' i j).map _, d⟩
    (fun i => (r i).comm.map W.act) ((pi_apart.2 t).prod ((pi_apart.2 fun i => Act.apply_apart ap.symm (q' i).2.1).prod (Act.apply_apart ap.symm s.2.1)))
  obtain ⟨M, lev⟩ := exists_level fun i => (l i).1
  obtain ⟨g, p, q⟩ := exists_copies a (Z.act, W.act, P.act, z, u, w, j • b, fun i => g' i • a' i)
  simp only [apart_prod] at q; choose qZ qW qP qz qu qw qb qa using q
  replace qa (i l) := (qa i).symm.apply l
  obtain ⟨N', θ, σ, z', rep, eσ, c⟩ := exists_lattice (fun i => monic_smul (h i) (g i)) p qZ
  obtain ⟨x, lim, E⟩ := res ((complete_levels M).series ι) (actAt Z y.hom).toRingHom fun i =>
    mem_series_of_dvd (by simp [← (l i).2, Z.act_alg (t' i)]) (lev i)
  specialize E (Len.along C) (range fun i => g i • a i) (forall_mem_range.2 qw)
  have F := rep.seriesQuotientLength_eq (b := x) (u := fun n => u (n * (M + 1))) eσ (by refine Apart.of (x := u) (by apart) fun g e => funext fun _ => congrFun e _)
    ((pi_apart.2 qu).symm.of fun g e => funext fun _ => congrFun e _) fun n => RingFiltration.mem_series.2 fun d => by
      simpa [mem_levels] using mem_levels_mul.1 (RingFiltration.mem_series.1 (lim (n * (M + 1))) d)
  have L := (isCommon_common hP).len (fun l => (e.symm l).elim g' g) (b := j • b)
    (e.surjective.forall₂.2 <| by
      rintro (i | i) (l | l) o <;> simp only [e.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, ← map_smul]
      exacts [p' (by simpa using o), (W.alg.apart (qa l i).symm).symm, W.alg.apart (qa i l).symm, W.alg.apart (W.alg.apart (p (by simpa using o)).symm).symm])
    (fun l => by rcases e.symm l with i | i; exacts [(q' i).2.2.1, by simpa using W.alg.apart (qP i)])
    (fun l => by rcases e.symm l with i | i; exacts [r i, by simpa using (W.alg.apart (qb i)).symm]) s.2.2.1
  simp only [Pt.len_smul] at L
  trans N * ∫⁻ x, lenLim x fun n => u (n * (M + 1)) ∂Z.common y a
  · rw [L, ← common_copies (Z := Z) g, common_eq c, lintegral_smul_measure, smul_eq_mul, ← F, length_eq]
    rw [← seriesQuotientLength_merge e, ← range_comp'] at E
    refine Eq.trans (congrArg seriesQuotientLength ?_) E
    have T (b) (p : b ⫫ z) : actAt P y.hom b = merge e ((W.act b).map (actAt Z y.hom).toRingHom) := by
      simp only [Act.comp_apply, NHom.coe_toAct, act b p, merge, RingHom.comp_apply, NHom.series_rename]
      congr 1; apply Series.curry.injective; ext : 2; simp
    rw [← e.surjective.range_comp, Sum.range_eq]
    simp only [image_insert_eq, image_union, insert_union, ← range_comp', comp_def, e.symm_apply_apply, Sum.elim_inl, Sum.elim_inr, ← map_smul,
      T _ s.2.2.2, T _ (q' _).2.2.2, T _ (W.alg.apart (qz _)), W.act_alg (qW _), map_C]
  · rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr_ae ((isCommon_common h).comap.mono fun x e => ?_)
    have := anchored_of_comap e
    have ev (o) : v (y o) = v (x (Z.alg o)) := e ▸ Pt.v_comap ..
    beta_reduce at ev
    have := (isCommon_common (Z := W) (y := x) (a := a') (n := m) fun j =>
      let ⟨ξ, ϖ, c, p, ⟨o, l, f⟩, e⟩ := k j; monic_iff.2 ⟨ξ, ϖ, c, p, by simpa [ev, f] using l, e⟩).len g' p' (fun i => (q' i).1) r s.1
    rw [(res.length (M := M) x.hom fun i => by simpa [mem_levels, ev, (l i).2] using lev i).1] at this
    simpa using this.symm

end Resultant

namespace Variety
variable [y.IsAnchored] {a : ι → R}

theorem Hom.map_common [DecidableEq ι'] {P : Variety B' R' ι'} (π : Z.Hom P) {y' : Pt B'} (e : y'.comap π.base = y) {a' : ι' → R'} {m : ι' → ℝ≥0}
    (h : ∀ i, Z.Monic {y} i (n i) (a i)) (k : ∀ l, P.Monic {y'} l (m l) (a' l)) (r : ∀ i, a' (π.line i) = π.ring (a i)) :
    (P.common y' a').map (Pt.comap π.ring) = (∏ l ∈ (Finset.univ.map π.line)ᶜ, m l) • Z.common y a := by
  have := anchored_of_comap e
  have := regular_map (μ := P.common y' a') (Pt.continuous_comap π.ring)
  refine measure_ext Z ((ae_map_iff (by fun_prop) (Pt.measurable_comap _ (.singleton _))).2 <| (isCommon_common k).comap.mono fun x f => by
    ext; simp [← e, ← f, π.ring_alg]) (Measure.ae_smul_measure (isCommon_common h).comap _) fun b => ?_
  set Y := (Finset.univ.map π.line)ᶜ
  have out (l : Y) : l.1 ∉ range π.line := by simpa [Y, -SetLike.coe_mem] using l.2
  obtain ⟨ε, e₁, e₂⟩ : ∃ ε : Y ⊕ ι ≃ ι', (∀ l, ε (.inl l) = l) ∧ ∀ i, ε (.inr i) = π.line i := ⟨.ofBijective (Sum.elim (↑) π.line)
    ⟨Subtype.val_injective.sumElim π.line.injective fun l i e => out l ⟨i, e.symm⟩, fun l => by simp [Y]; grind⟩, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨g₀, z, act⟩ := π.act_ring
  rw [lintegral_map (by fun_prop) (by fun_prop), lintegral_smul_measure, ← common_copy (Z := Z) g₀, ← Finset.prod_coe_sort]
  obtain ⟨g, j, p, q, ba, s⟩ := Resultant.exists_fresh a b (g₀ • Z.act, P.act, z)
  simp only [apart_prod] at q s
  have h' (i) : (copy g₀ Z).Monic {y} i (n i) (g i • a i) := monic_smul (Z := Z) (h i) (g i)
  obtain ⟨f, ϖ, M, H, t, l⟩ := exists_eqns (z := (g₀ • Z.act, P.act, z)) h' p (fun i => (q i).1) (by simpa only [apart_prod])
  obtain ⟨g', p', q'⟩ := exists_copies (fun l : Y => a' l) (P.act, ϖ, (fun i => g i • a i), j • b)
  obtain ⟨f', ϖ', sep, K⟩ := exists_vars (.subtype _) (S := fun ϖ => 0 < v (y' ϖ)) (by simp) (fun l : Y => monic_iff.1 (monic_smul (k l) (g' l))) p' q'
  choose var o _ d ξ par ap eξ using K
  simp only [apart_prod] at q' t ap
  have aa (l i) := (q' l).2.2.1.symm.apply i
  have L := (isCommon_common k).len (fun l => (ε.symm l).elim g' g) (b := π.ring (j • b))
    (ε.surjective.forall₂.2 <| by
      rintro (i | i) (l | l) o <;> simp only [ε.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] <;> simp only [e₁, e₂, r, ← map_smul]
      exacts [p' (by simpa using o), (π.ring.apart (aa i l)).symm, π.ring.apart (aa l i), π.ring.apart (π.ring.apart (p (by simpa using o)).symm).symm])
    (ε.surjective.forall.2 <| by
      rintro (i | i) <;> rw [ε.symm_apply_apply]; exacts [e₁ i ▸ (q' i).1, by simpa [e₂, r] using π.ring.apart (q i).2.1])
    (ε.surjective.forall.2 <| by
      rintro (i | i) <;> rw [ε.symm_apply_apply] <;> refine π.ring.apart (.symm ?_)
      exacts [e₁ i ▸ (q' i).2.2.2, by simpa [e₂, r] using π.ring.apart (ba i).symm]) (π.ring.apart s.2.1)
  set φ := y'.hom.comp π.base
  have eφ : φ.pt = y := (Pt.comap_eq ..).symm.trans e
  have R := lintegral_len_common h' p (fun i => (q i).1) ba s.1 eφ
  have T (b) (p : b ⫫ z) : merge ε (C (φ.series ((copy g₀ Z).act b))) = actAt P y'.hom (π.ring b) := by
    simp [merge, act b p, show Embedding.inr.trans ε.toEmbedding = π.line from DFunLike.ext _ _ e₂]; rfl
  have A (l b) (p : b ⫫ z) (q : b ⫫ P.act) (r : b ⫫ ξ l) : φ.series ((copy g₀ Z).act b) ⫫ y'.hom.series (f' l) := by
    have := π.apart (out l) (par l) r q (ap l).1
    rw [act b p, eξ] at this
    exact y'.hom.series.apart ((NHom.apart_iff (φ := Series.renameHom π.line) (Series.rename_injective _)).1
      (y'.hom.series.apart ((NHom.apart_iff (φ := Series.inVarHom l.1) (Series.rename_injective _)).1 this.symm)).symm)
  have F := (H.map φ).seriesQuotientLength_further ε (b := φ.series ((copy g₀ Z).act (j • b))) (ϖ' := fun l => y'.hom (ϖ' l)) (a' := fun l => actAt P y'.hom (g' l • a' l))
    (fun i => by simpa using pos_of_level (l i _ eφ)) (fun i => ((ba i).comm.map _).map _) (fun l => (var l).map y'.hom) (sep.mono fun _ _ _ => by apart)
    (fun l => .symm <| .prod (pi_apart.2 fun i => by
        have := A l _ (Z.alg.apart (t i).2.2) (Z.alg.apart (t i).2.1) (Z.alg.apart ((ap l).2.1.symm.apply i))
        rw [show (copy g₀ Z).act (Z.alg (ϖ i)) = _ from (copy g₀ Z).act_alg (t i).1] at this
        simpa using Series.constantCoeff_apart this) <|
      (pi_apart.2 fun i => A l _ (q i).2.2 (q i).2.1 ((ap l).2.2.1.symm.apply i)).prod (A l _ s.2.2 s.2.1 (ap l).2.2.2.symm))
    o (fun l => by simpa [e₁] using map_dvd y'.hom.series (d l)) (fun i l => (commute_of_pairwise p' i l).map _) (by
      rintro _ (rfl | ⟨i, rfl⟩) l
      exacts [T _ s.2.2 ▸ (π.ring.apart (q' l).2.2.2.symm).comm.map _, T _ (q i).2.2 ▸ (π.ring.apart (aa l i)).comm.map _])
  rw [length_eq, image_insert_eq, ← range_comp'] at L R
  conv_lhs at L => simp only [map_smul, Pt.len_smul]
  simp only [Pt.len_smul, common_copies] at R
  rw [R]
  refine L.trans (Eq.trans (congrArg seriesQuotientLength ?_) F)
  rw [← ε.surjective.range_comp, Sum.range_eq, image_insert_eq, ← range_comp', union_insert]
  simp only [comp_def, ε.symm_apply_apply, T _ s.2.2, T _ (q _).2.2]; simp [e₁, e₂, r]

theorem IsTower.lintegral_len_common {W : Variety R R' κ} {P : Variety B R' ι'} {e : κ ⊕ ι ≃ ι'} (t : Z.IsTower W P e) {a' : κ → R'} {m : κ → ℝ≥0}
    (h : ∀ i, Z.Monic {y} i (n i) (a i))
    (k : ∀ j, ∃ ξ ϖ c, W.Param j (m j) ξ ∧ 0 < v (y ϖ) ∧ a' j = ξ + P.alg ϖ * c) (b : R') :
    ∫⁻ x, x.len b ∂P.common y (fun l => (e.symm l).elim a' fun i => W.alg (a i)) = ∫⁻ z, ∫⁻ x, x.len b ∂W.common z a' ∂Z.common y a := by
  obtain ⟨g, j, z, ap, act⟩ := t.act
  choose ξ ϖ c p o k using k
  simpa only [common_copy] using! tower (Z := copy g Z) (W := copy j W) (e := e) (n' := fun l => (e.symm l).elim m n) ap act h
    (fun i => ⟨_, _, c i, p i, ⟨_, o i, rfl⟩, (k i).trans (by rw [t.alg]; rfl)⟩) (e.surjective.forall.2 <| by
      rintro (i | i) <;> rw [e.symm_apply_apply, monic_iff]
      · exact ⟨_, _, _, t.param_inl (p i), o i, k i⟩
      · obtain ⟨ξ, ϖ, c, p, o, k⟩ := monic_iff.1 (h i)
        exact ⟨_, _, W.alg c, t.param_inr p, o, by simp [k, t.alg, copy]⟩) b

end Variety
end QuaternionForms
