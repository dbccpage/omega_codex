import Gln.GaussianModel.SteinbergForms.Legs.FarPoints.TestsAtCMPoints
import Gln.GaussianModel.SteinbergForms.Legs.Values.CodeLimit

noncomputable section
namespace SteinbergForms.Legs
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Motives Maass Filter Topology CM Lin.Sub MeasureTheory
open GaussianFoundations.Ideles (Idele pnorm primeClass primeIdele inorm)
open Maass.Legs (Cl fine)
open SteinbergForms.Theta (Config Family)
open SteinbergRankThree (Origin)

variable {O : Origin} {K : Type} [Field K] [NumberField K] {ε : ℝ}

theorem tendsto_of_ends {Z : Flow} {A : SteinbergRankThree.Artin Z K} {X : Type*} {f : Cl K → X} {l} (h : Tendsto (f ·.2) (ends A) l) : Tendsto f (fine K) l := by
  choose z r using A.surjective
  exact h.comp (f := fun c => (z c, c)) (tendsto_inf.2 ⟨tendsto_comap_iff.2 (tendsto_comap_iff.2 (tendsto_comap.congr fun c => (A.pos_eq (r c)).symm)),
    tendsto_principal.2 (.of_forall r)⟩)

theorem val_near [Datum] (p : NeutralPattern O) (e : 0 < ε) : ∀ᶠ l : CM.Label in 𝓝 (1, 0), ∀ g B t, 1 ≤ modulus g → 1 ≤ modulus (g * l.1) →
    dist (p.val (family O.W ∅ (g * l.1) B 1 (t + l.2))) (p.val (family O.W ∅ g B 1 t)) ≤ ε := by
  obtain ⟨d, c, pos, reg⟩ := CM.exists_regular O.W
  obtain ⟨n, _, ν, -, δ, q, k⟩ := p.exists_near d pos e
  have one := eventually_all.2 fun k : Fin n =>
    family_near O.W (add_pos p.degree_pos (p.param_pos k)) (fun a : Option _ => a.elim (p.probe, ν) fun a => (p.site a, p.order a - p.param k)) ∅ q
  filter_upwards [one, ((by fun_prop : Continuous fun u : CM.Label => (u.1⁻¹, -u.2)).tendsto' (1, 0) (1, 0) (by simp)).eventually one] with u a b g B t x y
  exact (k _ (reg (.inl rfl) (by simp) y ..) (reg (.inl rfl) (by simp) x ..) fun k =>
    ⟨a k (by simp) g (by simp) B 1 t, by simpa using! b k (by simp) (g * u.1) (by simp) B 1 (t + u.2)⟩).le

variable [Sheaves O.L] [Places O.L]

theorem eventually_distAt_le (i : K →+* Qbar) : ∀ᶠ 𝔭 in cofinite, (pnorm 𝔭).Prime → ∀ {X Y : O.L.Sub Unit} {Δ ε H f}, 0 < Δ → HasTotalLengthLeCost H f →
    (∀ (P : Prime) v, P.Selects O.codes v → P.under i = 𝔭 → pnorm 𝔭 = P.p →
      locDist v.2 (Δ * order (O.codes.Θ.primes.div v.1) v.2) X Y ≤ ε + f v.2 (Δ * order (O.codes.Θ.primes.div v.1) v.2)) →
    distAt (Δ • RayClassTheory.primeDiv O.W i 𝔭) X Y ≤ ε + Module.finrank ℚ K * (H / Δ) := by
  have F := O.codes.factors i
  refine Maass.Legs.eventually_primesAbove.1 (F.ae_selects_iff.mono fun p sel 𝔭 above prime X Y Δ ε H f pos ⟨δ, int, nn, total, cost⟩ h => ?_)
  have deg : pnorm 𝔭 = p := by
    obtain ⟨f, -, -, e⟩ := Maass.Legs.exists_pnorm_eq_pow (Maass.Legs.mem_primesAbove.1 above)
    exact (prime.pow_eq_iff.1 e.symm).1.symm
  have n : (0 : ℝ) < Module.finrank ℚ K := mod_cast Module.finrank_pos
  refine le_of_mul_le_mul_left ?_ (inv_pos.2 n)
  rw [mul_add, inv_mul_cancel_left₀ n.ne', ← F.divisorDegree_div 𝔭, ← integral_locDist_mul _ _ (F.nonneg 𝔭) pos, ← integral_order (F.nonneg 𝔭)]
  grw [← total, ← integral_mul_const, ← integral_div, ← integral_add ((integrable_order _).mul_const _) (int.div_const _)]
  refine integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (order_nonneg ..) (locDist_nonneg ..)) (((integrable_order _).mul_const _).add (int.div_const _)) ?_
  filter_upwards [sel, nn, cost, ae_under_eq O.codes i, (ae_withDensity_iff (measurable_order _).ennreal_ofReal).1 (ae_selects O.codes p)] with v sel nn cost under ex
  obtain z | q := (order_nonneg (RayClassTheory.primeDiv O.W i 𝔭) v).eq_or_lt
  · simpa [← z] using div_nonneg nn pos.le
  have o := (sel.1 𝔭 above q).order_eq
  rw [deg, Real.logb_self_eq_one (mod_cast p.2.one_lt), one_mul] at o
  obtain ⟨P, s⟩ := ex (by simpa [o] using q)
  have := h P _ s (under 𝔭 q P p s) (s.p_eq ▸ deg)
  rw [o] at this
  grw [this, ← cost s.regular _ (mul_pos pos q)]; exact le_of_eq (by field_simp)

variable [Datum] [Claims O.W] (x : CM.Special) (p : NeutralPattern O) (l : CM.Label)

def box (c : Cl x.K) (t : ℝ) : O.L.Sub Unit := p.val (family O.W ∅ ((x.idele c.out)⁻¹ * l.1) x.frame 1 (l.2 + t))

omit [Sheaves O.L] [Places O.L] in
theorem box_eq {c} (u : Idele x.K) (e : (u : Cl x.K) = c) (t) : box x p l c t = p.val (family O.W ∅ ((x.idele u)⁻¹ * l.1) x.frame 1 (l.2 + t)) :=
  e ▸ Theta.Pattern.value_congr _ fun _ w => (isCM_special_emb x).equiv w (by simp) _ _ _

theorem eventually_ratio_idele (g) : ∀ᶠ c in fine x.K, ∀ u : Idele x.K, Ideles.pos c ≤ Ideles.pos (u : Cl x.K) + 1 → 1 ≤ modulus ((x.idele u)⁻¹ * g) := by
  filter_upwards [tendsto_comap.eventually_ge_atTop (1 - Real.log (modulus g))] with c a u b
  rw [map_mul, map_inv, x.modulus_idele, inorm_eq_exp, ← Real.exp_neg, ← Real.exp_log (modulus_pos g), ← Real.exp_add]
  exact Real.one_le_exp (by linarith)

variable (C : TrueCover O) [C.Usual]

theorem tendsto_cmFun (T : C.Test) : Tendsto (fun y => T.countAt (far O.W (x.idele y.2.out)⁻¹ x.frame) y.1) (ends (C.W.artin x.emb)) (𝓝 (C.cmCount x 1 T)) := by
  simpa [Function.comp_def] using (C.tendsto_cmCount x 1 T).comp (tendsto_out _)

theorem exists_tendsto_list {α : Type} (T : Finset α) (c : α → Cl x.K) {Y : α → O.L.Sub Unit} (y : ∀ a, C.N.field (Y a)) :
    ∃ r, Tendsto (fun y => rk (T.inf fun a => box x p l (c a * y.2) 0 ⊔ C.N.act y.1 (Y a))) (ends (C.W.artin x.emb)) (𝓝 r) := by
  have e := (tendsto_ends (C.W.artin x.emb) 1).congr one_mul
  obtain ⟨d, _, -, reg⟩ := CM.exists_regular O.W
  let k a : CM.Label := ((x.idele (c a).out)⁻¹ * l.1, l.2)
  let X (y : C.Z × Cl x.K) a := far O.W (x.idele y.2.out)⁻¹ x.frame (k a)
  replace reg a := (e.snd.eventually (eventually_ratio x (k a).1)).mono fun y h => reg (B := x.frame) (.inl rfl) (by simp) h (p.map (constants O.L).incl) 1 l.2
  have lim (𝒰 : Ultrafilter (C.Z × Cl x.K)) (h : ↑𝒰 ≤ ends (C.W.artin x.emb)) :
      Tendsto (fun y : C.Z × Cl x.K => rk (T.inf fun a => box x p l (c a * y.2) 0 ⊔ C.N.act y.1 (Y a))) 𝒰
      (𝓝 (rk (T.inf fun a => (ulim 𝒰 fun y => p.val (X y a)) ⊔ (ultra C.N 𝒰 _ (e.fst.mono_left h)).emb ((legs C.N).snd (Y a))))) := by
    have _ a := PartialFieldEmb.hasLim (fun y : C.Z × Cl x.K => C.N.act y.1) (y a)
    convert tendsto_rk_ultralimit 𝒰 fun y => T.inf fun a => p.val (X y a) ⊔ C.N.act y.1 (Y a) using 3 with y
    · exact Finset.inf_congr rfl fun a _ => by rw [box_eq x p l ((c a).out * y.2.out) (by simp)]; simp [X, k, CM.far, mul_assoc]
    · simp [y]
  refine ⟨_, (tendsto_iff_ultrafilter ..).2 fun 𝒰 h => (lim 𝒰 h).trans_eq (congrArg 𝓝 (?_ : _ = rk (T.inf fun a =>
    (ulim (.of (ends (C.W.artin x.emb))) fun y => p.val (X y a)) ⊔ (ultra C.N _ _ (e.fst.mono_left (Ultrafilter.of_le _))).emb ((legs C.N).snd (Y a)))))⟩
  have s := sameType_ultralimit₂ (N := C.N) (e.fst.mono_left h) (e.fst.mono_left (Ultrafilter.of_le _)) (x := X) (y := X) (fun T =>
    ⟨_, (tendsto_cmFun x C (T.relabel k)).mono_left h, (tendsto_cmFun x C (T.relabel k)).mono_left (Ultrafilter.of_le _)⟩) (fun _ => p)
    (fun a => h (reg a)) fun a => Ultrafilter.of_le _ (reg a)
  have m a := SubField.adjoin_self (ultra C.N 𝒰 _ (e.fst.mono_left h)).emb.range (fun a => ulim 𝒰 fun y => p.val (X y a)) a
  have n a := (ultra C.N 𝒰 _ (e.fst.mono_left h)).emb.range_self ((legs C.N).snd (Y a))
  have both a (_ : a ∈ T) := Class.sup _ (m a) (SubField.adjoin_const (n a))
  rw [← s.extend.rk_eq (Class.finsetInf _ both), s.extend.map_finsetInf both]
  congr! 3 with a
  rw [s.extend.map_sup (m a) (SubField.adjoin_const (n a)), s.extend_const (n a), SitedFieldEmbedding.transfer_apply, s.extend_gen a]

include C

theorem exists_tendsto_rk : ∃ r, Tendsto (fun c => rk (box x p l c 0)) (fine x.K) (𝓝 r) :=
  (exists_tendsto_list x p l C {()} 1 (Y := ⊥) fun _ => Class.bot _).imp fun _ h => tendsto_of_ends (by simpa using h)

theorem rk_box (c t) : rk (box x p l c t) = rk (box x p l c 0) := by
  obtain ⟨d, _, reg⟩ := exists_regular_point O.W (g := (x.idele c.out)⁻¹ * l.1) (B := x.frame) (.inl rfl) (by simp)
  simpa [box] using (AllPoints.sameType (allPoints (.inl rfl) (by simp) l.2) (p := p) (fun _ _ => reg ..) C 1 0 (C.Z.real t)).rk_eq ()

theorem exists_tendsto_count {α : Type} [Fintype α] {w} (q : 0 < w) (a : α → D × ℝ) {Y : α → O.L.Sub Unit} (y : ∀ j, Neutral (Y j)) (g) (e : 0 < ε) :
    ∃ r, ∀ᶠ c in fine x.K, ∀ u : Idele x.K, (u : Cl x.K) = c → ∀ t, dist ((conf O.W w a ∅ ((x.idele u)⁻¹ * g) x.frame 1 t).count Y) r < ε := by
  let k := (Fintype.equivFin α).symm
  let T : C.Test := ⟨1, fun _ => (g, 0), fun _ => w, fun _ => q, _, 0, fun j => (a (k j)).1, fun j => (a (k j)).2, fun j => (legs C.N).fst (Y (k j))⟩
  have far := ((tendsto_ends (C.W.artin x.emb) 1).congr one_mul).fst
  have := tendsto_of_ends (f := fun c => (T.config (CM.far O.W (x.idele c.out)⁻¹ x.frame)).count fun j => Y (k j)) <|
    (tendsto_countAt_iff T far (Y := fun _ j => Y (k j)) fun j => .fst far (C.N.act.constants_le (y _))).1 (tendsto_cmFun x C T)
  refine ⟨C.cmCount x 1 T, (Metric.tendsto_nhds.1 this ε e).mono fun c h u eq t => ?_⟩
  have scale := (Claims.isPoint (W := O.W) a (g := (x.idele u)⁻¹ * g) (B := x.frame) q (.inl rfl) (by simp)).count_act (fun j => C.N.act.constants_le (y j)) 1 0 (C.Z.real t)
  simp only [C.N.act.const _ (y _), C.gal_real, inv_one, mul_one, zero_add, Flow.pos_real] at scale
  rw [scale, conf, ← (isCM_special_emb x).equiv q (by simp) u 1 0, eq, ← Config.count_comap _ k fun _ => .inr (k.surjective _)]
  convert h using 2
  let X := CM.far O.W (x.idele c.out)⁻¹ x.frame (g, 0) w
  exact (Config.equiv_of_ker (c := X.comap Prod.snd) (c' := .join fun _ : Fin 1 => X) rfl).trans (Config.Apart.join_equiv Subsingleton.pairwise) (fun j => (0, a (k j))) _

theorem isBox : IsBox (RayClassTheory.primeDiv O.W x.emb) (box x p l) := by
  obtain ⟨d, c₀, pos, reg⟩ := CM.exists_regular O.W
  have r : AllReduce O.W (fun b : {u // 1 ≤ modulus (x.idele u * l.1)} × GalQ × ℝ => family O.W ∅ (x.idele b.1 * l.1) x.frame b.2.1 b.2.2)
    (fun b : Idele x.K × GalQ × ℝ => family O.W ∅ (x.idele b.1 * l.1) x.frame b.2.1 b.2.2) _ _ := fun a w => Claims.sharp a x l.1 w
  have N : (p.map (constants O.L).incl).In Neutral := ⟨fun _ => (constants O.L).incl_mem _, fun _ => (constants O.L).incl_mem _⟩
  have size (c : Cl x.K) t : Real.exp (l.2 + t) * inorm c.out⁻¹ = Real.exp l.2 * Real.exp (t + Ideles.pos c) := by simp [inorm_eq_exp, Real.exp_add, Real.exp_neg, mul_assoc]
  refine ⟨fun ε e => ?_, fun ε e => ?_, fun ε e => ?_⟩
  · refine ⟨_, inter_mem ((Ideles.continuous_pos.tendsto' 1 0 (by simp)).eventually_const_le neg_one_lt_zero) (QuotientGroup.isOpenMap_coe.image_mem_nhds
      (((by fun_prop : Continuous fun u => (l.1⁻¹ * (x.idele u)⁻¹ * l.1, (0 : ℝ))).tendsto' 1 (1, 0) (by simp)).eventually (val_near p e))), ?_⟩
    filter_upwards [eventually_ratio_idele x l.1] with c ratio
    rintro _ ⟨le, u, near, rfl⟩ t
    have eq : (x.idele c.out)⁻¹ * l.1 * (l.1⁻¹ * (x.idele u)⁻¹ * l.1) = (x.idele (u * c.out))⁻¹ * l.1 := by rw [map_mul]; group
    have := near _ x.frame (l.2 + t) (ratio c.out (by simp))
    rw [eq, add_zero, ← box_eq x p l (c := c * u) _ (by simp [mul_comm])] at this
    exact this (ratio _ (by simp; linarith [le.out]))
  · obtain ⟨H, k⟩ := r.exists_dist_le_and_height_le (fun _ => (mul_pos (Real.exp_pos _) (Ideles.inorm_pos _)).le) (fun _ _ _ _ r => r.2.1 ▸ mul_pos (Real.exp_pos _) (Ideles.inorm_pos _)) N pos
      (fun b => reg (.inl rfl) (by simp) b.1.2 ..) e
    exact ⟨H * Real.exp l.2, (eventually_ratio x l.1).mono fun c h t => by
      simpa only [size, mul_assoc, box, map_inv x.idele] using k (⟨c.out⁻¹, by rwa [map_inv]⟩, 1, l.2 + t)⟩
  replace e : 0 < ε / 5 := by positivity
  obtain ⟨n, δ, q, H, h, h0, k⟩ := r.congruent (fun _ => (mul_pos (Real.exp_pos _) (Ideles.inorm_pos _)).le)
    (fun _ _ _ _ r => r.2.1 ▸ mul_pos (Real.exp_pos _) (Ideles.inorm_pos _)) N pos (fun b => reg (.inl rfl) (by simp) b.1.2 ..) O.codes e
  obtain ⟨ρ, rank⟩ := exists_tendsto_rk x p l C
  choose σ count using fun k : Fin n => have := k.neZero
    exists_tendsto_count x C (add_pos p.degree_pos (p.param_pos k)) (fun a => (p.site a, p.order a - p.param k)) N.mark l.1 (half_pos q)
  obtain ⟨R, -, near⟩ := (atTop_basis.comap _).eventually_iff.1 ((Metric.tendsto_nhds.1 rank _ e).and (eventually_all.2 count))
  have large : Tendsto (fun 𝔭 : Ideles.Place x.K => (pnorm 𝔭 : ℝ)) cofinite atTop :=
    tendsto_atTop.2 fun b => (Ideles.finite_pnorm_le x.K b).subset fun 𝔭 (h : ¬b ≤ pnorm 𝔭) => le_of_not_ge h
  refine ⟨h * Real.exp l.2, by positivity, _, (eventually_distAt_le (O := O) x.emb).and ((large.eventually_ge_atTop H).and
    (((Real.tendsto_log_atTop.comp large).const_div_atTop (Module.finrank ℚ x.K * 2 * H / h)).eventually_le_const e)), ?_⟩
  filter_upwards [eventually_ratio_idele x l.1, tendsto_comap.eventually_ge_atTop R] with c ratio le t 𝔭 ⟨mean, big, small⟩ prime
  have log : 0 < Real.log (pnorm 𝔭) := Real.log_pos (mod_cast prime.one_lt)
  have cls : ((primeIdele 𝔭 * c.out : Idele x.K) : Cl x.K) = c * primeClass 𝔭 := by simp [primeClass, mul_comm]
  have eq : x.idele (c.out⁻¹ / primeIdele 𝔭) = (x.idele (primeIdele 𝔭 * c.out))⁻¹ := by rw [← map_inv, mul_inv_rev, div_eq_mul_inv]
  have a := @near c le
  have b := @near (c * primeClass 𝔭) (by simp; linarith)
  obtain ⟨f, cost, k⟩ := k (⟨c.out⁻¹, by rw [map_inv]; exact ratio _ (by simp)⟩, 1, l.2 + t)
  refine (mean prime (ε := 4 * (ε / 5)) (by positivity) (cost.const_mul zero_le_two) fun P v s under deg => ?_).trans ?_
  swap
  · rw [size, show _ * (2 * _ / _) = Module.finrank ℚ x.K * 2 * H / h / Real.log (pnorm 𝔭) by field_simp]; simp only [Function.comp] at small; linarith
  have := k (c.out⁻¹ / primeIdele 𝔭, 1, l.2 + t) P _ ⟨by simp [under], rfl, by simpa [under]⟩ (deg ▸ big)
    (reg (.inl rfl) (by simp) (by rw [eq]; exact ratio _ (by rw [cls]; simp; linarith)) ..) (fun j => by
      have a := abs_lt.1 (a.2 j c.out (by simp) (l.2 + t)); have b := abs_lt.1 (b.2 j _ cls (l.2 + t))
      simp only [Config.countIn_top, eq, map_inv x.idele]
      exact sub_le_iff_le_add'.1 ((sub_sub_sub_cancel_right ..).symm.trans_le ((sub_le_sub a.2.le b.1.le).trans (by simp)))) v s
  dsimp only at this
  rw [size, eq, map_inv x.idele, ← deg, ← mul_assoc h] at this
  have a := abs_lt.1 a.1; have b := abs_lt.1 b.1
  rw [s.regular.locDist_eq (by have := s.pos; positivity), dist_comm, dist_eq_two_mul_excess, Spec.rk_eq, Spec.rk_eq, rk_box x p l C, rk_box x p l C c, box_eq x p l _ cls t, box]
  linarith

end SteinbergForms.Legs
