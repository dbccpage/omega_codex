import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.Jets.Action

noncomputable section
namespace QuaternionForms.Global.Charts.Jets
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory MulOpposite Polys
open GaussianFoundations (Flow)
variable {L E B B' : Type} [CField L] [OpField E] [NRing B] [NRing B'] {Z : Flow} {α : Translations L Z} {κ : Measure Z} {P Q : Profile Z}
  {j : ℕ → Entire L} {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] {q : Const L} {m a : Entire L} {R : Rules α κ}
  {ρ : Act (Entire L) (Entire L)} {F : Frame} {χ : Act (Two L) (Entire L)} {ε : ℝ}

theorem small_act {c : Const L →ᵣ B} {c' : Const L →ᵣ B'} (ρ : Act B B') (z : γ) (e : ∀ q, q ⫫ z → ρ (c q) = c' q) {b} (h : Small c ε b) :
    Small c' ε (ρ b) := by
  obtain ⟨q, u, w, r, x⟩ := h
  obtain ⟨g, p⟩ := exists_apart_copy q z
  obtain ⟨u, w, x⟩ := Small.through (p := g • q) ⟨q, u, w, le_rfl, x⟩ (by simp)
  exact ⟨g • q, ρ u, ρ w, by simpa, by rw [x, map_mul, map_mul, e _ p]⟩

theorem rank_act_le {c : Const L →ₒ E} {y : Act (Entire L) E} (o : Over c y) (a : Entire L) : ‖y a‖ ≤ ‖(a : L)‖ := by
  obtain ⟨q, u, w, l, e⟩ := small_act (c' := c.toNHom) y y o (small_entire a)
  grw [e, rank_mul_le_mid]; simpa

theorem eq_zero_of_small (h : ∀ ε > 0, Small (entire L).ofConst ε a) : a = 0 :=
  CSubring.Ty.ext (norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε p => small_iff.1 (h ε p)))

def Both (ρ : Act (Entire L) (Entire L)) (χ : Act (Two L) (Entire L)) : Prop := ∀ a, a ⫫ (ρ, χ) → χ (Two.x L a) = ρ a ∧ χ (Two.y L a) = a

theorem exists_both (o : Over (entire L).ofConst ρ) {z : γ} (p : ρ ⫫ z) : ∃ χ, χ ⫫ z ∧ Both ρ χ := by
  obtain ⟨χ, a, -, x, y⟩ := RTensor₂.exists_act (entire L).ofConst (entire L).ofConst ρ (NHom.id _).toAct (Act.agrees_of_apart ρ o)
    NHom.toAct_apart.symm.commutes p NHom.toAct_apart
  exact ⟨χ, a, fun a p => ⟨x.apply_hom (apart_prod.1 p).2 (apart_prod.1 p).1, y.apply_hom (apart_prod.1 p).2 NHom.toAct_apart.symm⟩⟩

namespace Presents
variable (h : Presents R.T P Q q j m)
include h

theorem toJets_scale (v) : toJets j ((q : L) • v) = toJets j v := by
  rw [← sub_eq_zero, ← map_sub, h.ker, smul_sub, smul_smul, ← Const.coe_mul, h.scale]; simp

theorem whole (one : ‖q‖ * Q.mass = 1) : Presents R.T Q Q q j 1 :=
  ⟨h.apart, h.scale, le_rfl, h.ker, h.onto, mul_one _, by simp [one], fun v m => by simpa [h.ker] using R.mul_mem (by have := h.apart; apart) m⟩

variable (o : Over (entire L).ofConst ρ) (l : Linear R.T (entire L).ofConst F j ρ)
include o l

theorem stable (p : a ⫫ (F, R.frame, j, q)) {t} (k : t ∈ R.K P) : (m * ρ a * toJets j t : L) = 0 := by
  refine norm_le_zero_iff.1 (le_of_forall_gt_imp_ge_of_dense fun ε z => ?_)
  obtain ⟨b, tame, near, p⟩ := R.T.exists_tame (half_pos z) p
  obtain ⟨φ, ψ, v, big⟩ := h.exists_dom tame (apart_prod.1 p).2 (entire L).incl (sub_lt_self 1 (half_pos z))
  obtain ⟨s, r⟩ := OpField.regular (jet j φ : L)
  generalize hd : (1 - jet j φ * s) * toJets j t = d
  obtain ⟨d', r'⟩ := OpField.regular d
  have e : jet j φ * (s * (toJets j t * (1 - d' * d))) = toJets j t * (1 - d' * d) := by
    rw [eq_comm, ← sub_eq_zero, ← mul_assoc _ s, ← one_sub_mul, ← mul_assoc, hd, mul_one_sub, ← mul_assoc, r', sub_self]
  generalize s * (toJets j t * (1 - d' * d)) = x at e
  have mem := add_mem (R.T.anti h.le ((h.ker (op x • toField φ - op (1 - d' * d) • t)).1 (by simp [← coe_jet, e, -op_sub])))
    (Submodule.smul_mem _ (op (1 - d' * d)) (R.mul_mem (a := q) (by have := h.apart; apart) k))
  replace mem := h.kills _ (R.linear (m := 1) (x := fun _ => x) tame (by apart!) (fun _ => takes_left v h.apart (Apart.comm (by apart!)))
    ((congrArg (· ∈ R.K P) (by ext; simp [mul_sub, mul_assoc])).mp mem))
  have lin := l (m := 1) (a := fun _ => b) (φ := fun _ => φ) (ψ := ψ) (fun _ => ⟨tame, by apart!⟩) (by simpa [Kernels.Takes] using v)
  simp only [Fin.sum_univ_one, ← jet_eq] at lin mem
  rw [map_smul, show toField (q • ψ) = (q : L) • toField ψ by ext; simp, h.toJets_scale, ← coe_jet, lin, op_smul_eq_mul, CSubring.Ty.coe_mul,
    mul_assoc, e] at mem
  have one := small_iff.1 (small_act ρ ρ o (small_entire (a - b)))
  have two := hd ▸ rank_mul_le_left (1 - jet j φ * s) (toJets j t)
  rw [rank_one_sub (by rw [← mul_assoc, r]), rank_mul_quasi r] at two
  have : (m * ρ a * toJets j t : L) = m * ρ (a - b) * toJets j t + m * ρ b * toJets j t * d' * d := by
    rw [map_sub, CSubring.Ty.coe_sub, ← sub_eq_zero, ← mem]; noncomm_ring
  grw [this, norm_add_le, rank_mul_le_mid, rank_mul_le_right _ d, one]
  simp at big ⊢; linarith

variable (fF : R.frame ⫫ F) (both : Both ρ χ) (far : (F, j, q, m, ρ, χ) ⫫ R.swap • R.frame)
include fF both far

theorem kills_entry {β P' f} (fit : Profile.FitsInside β P P') (mem : f ∈ R.T.entries β P') {g : 𝔖} (p : g • f ⫫ (m, χ)) : m * χ (g • f) = 0 := by
  obtain ⟨g', w, i, v, k, lat, pi, pv, e⟩ := exists_outer mem (R.apart.prod far)
  suffices m * χ (entry i v) = 0 by
    obtain ⟨t, a, b⟩ := (pairing_apart (Two.x L) (Two.y L) (j := i) (v := v) (z := (m, χ)) (by apart!) (by apart!)).exists_glue (g := g * g'⁻¹) (h := 1)
      (by rwa [← entry, ← e, mul_smul, inv_smul_smul, one_smul])
    simp only [one_smul, Prod.smul_mk, Prod.mk.injEq] at b
    replace := congrArg (t • ·) this
    rwa [smul_mul', b.1, ← Act.smul_eq_iff.1 b.2, a, ← entry, ← e, mul_smul, inv_smul_smul, smul_zero] at this
  let J := pairing (.id L) (.id L) j
  let Φ : Poly₂ (Entire L) →ₗ[(Entire L)ᵐᵒᵖ] Entire L := ⟨⟨fun V => m * ∑ n ∈ .range w, ρ (i n) * J (V n), by simp [mul_add, Finset.sum_add_distrib]⟩,
    MulOpposite.forall.2 (by simp [J, pairing_mul, Finset.sum_mul, mul_assoc])⟩
  have le : entSpan (R.T.D β w) ⊔ box ⊤ (entPart (R.K (0 + P))) ≤ Φ.ker := by
    refine sup_le (Submodule.span_le.2 fun V ⟨d, s, e⟩ => mul_eq_zero_of_right m (eq_zero_of_small fun ε z => ?_)) fun V s => ?_
    · obtain ⟨_, rfl, s⟩ := l.sections_mem (w := R.swap • R.frame) (Y := ⊥) (fun _ m => (mem_lat.1 m).2) fF (by apart!)
        (fun g _ e v m => mem_lat.2 ⟨by
          simpa [Kernels.mem_K', mul_smul, ofEnt_copy] using R.smul_mem (g := R.swap * g * R.swap) (by simp [mul_smul, e]) (mem_lat.1 m).1,
          copy_mem_width.2 (mem_lat.1 m).2⟩) (fun n => ρ (i n)) (fun v m _ _ => by
          simp only [← map_mul, ← map_sum]
          exact (congrArg ρ (CSubring.Ty.ext (d := 0) ((map_sum (entire L).incl ..).trans (k _ m.1 m.2)))).trans (map_zero ρ)) s ε z
      simpa only [sub_zero, ← jet_eq, e] using! s
    · refine (Finset.mul_sum ..).trans (Finset.sum_eq_zero fun n _ => CSubring.Ty.ext ?_)
      simpa [J, coe_pairing, mul_assoc] using h.stable o l (a := i n) (by have := pi.apply n; apart!) (t := ofEnt (V n)) (by simpa using (mem_box.1 s).2 n)
  have eq u : Φ (v · • u) = m * χ (entry i v) * J u := by
    rw [entry, pairing_eq _ _ (mem_lat.1 lat).2, map_sum, mul_assoc, Finset.sum_mul]
    refine congrArg (m * ·) (Finset.sum_congr rfl fun n _ => ?_)
    have a := pi.apply n; have b := pv.apply n
    rw [map_mul, (both _ (by apart!)).1, (both _ (by apart!)).2, mul_assoc]; congr 1; ext
    simp only [J, CSubring.Ty.coe_mul, coe_pairing]
    rw [← toJets_left (by apart!)]; congr 1; ext; simp
  refine eq_zero_of_small fun ε z => ?_
  obtain ⟨u, near⟩ := h.onto _ (half_pos z)
  obtain ⟨t, r, s, sub⟩ := R.binomial (A := 0) (v := (v · • u)) fit
    (mem_box.2 ⟨fun i => ⟨_, Submodule.smul_mem _ (op (u i)) lat, by simp⟩, by simp⟩) (half_pos z)
  obtain ⟨V, n, _, n', e⟩ := Submodule.mem_sup.1 (sub (Submodule.mem_span_singleton_self _))
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 n'
  have one : Small (entire L).ofConst (ε / 2) (Φ (v · • u)) := ⟨r, Φ t, a.unop, s, by rw [← e, map_add, le n, map_smul, map_smul, zero_add]; rfl⟩
  have two : Small (entire L).ofConst (ε / 2) (1 - J u) := small_iff.2 (by simpa [J, coe_pairing] using near.le)
  simpa [eq, mul_sub] using one.add (two.mul_left (m * χ (entry i v)))

theorem kills_ideal {f} (mem : f ∈ R.T.ideal P) : m * χ f = 0 := eq_zero_of_small fun ε z => by
  obtain ⟨ι, _, s, gen, sub⟩ := exists_gens R (P := P) (p := fun _ _ => True) (by simp)
  obtain ⟨g, p⟩ := exists_apart_copy s (m, χ)
  obtain ⟨a, k, n⟩ := copy_mem_hull (sub (copy_mem_ideal g⁻¹ mem)) g ε z
  have : m * χ a = 0 := (show _ ≤ RIdeal.pull χ (.colon ⊥ m) from iSup_le fun i => img_le.2 <| by
    obtain ⟨_, _, _, _, f, -, x, m, e⟩ := gen i
    exact h.kills_entry o l fF both far f (f := s i) (e ▸ x.entry_mem m) (p.apply i)) k
  simpa [mul_sub, this] using (small_act (c' := (entire L).ofConst) χ (ρ, χ)
    (fun q p => (Two.y L).const q ▸ (both _ (NHom.apart _ p)).2) n).mul_left m

end Presents

theorem nilpotent {y : Act (Entire L) E} {b : Entire L} (both : Both ρ χ) (k : ∀ f ∈ R.T.ideal Q, χ f = 0)
    (s : ∀ z ∈ y.spectrum.support, ∀ σ, (α.tp σ z).rank b < 1) (p : 0 < ε) : ∀ᶠ n in atTop, ∀ a, IsPow b n a → ‖y (ρ a)‖ < ε := by
  have ae : ∀ᵐ z ∂y.spectrum, z ∈ y.spectrum.support := Measure.support_mem_ae_of_regular
  nth_rw 2 [Act.spectrum_eq_map (ρ := y.comp χ) (φ := (Two.y L).hom) (z := (ρ, χ)) fun a p => by simp [both a p]] at ae
  have null : ∀ᵐ z ∂(y.comp χ).spectrum, z.rank (Two.x L b) ≠ 1 := by
    filter_upwards [ae_of_ae_map (RankType.continuous_comap _).aemeasurable ae, Measure.support_mem_ae_of_regular] with z m n one
    obtain ⟨K, _, z, rfl⟩ := z.exists_eq_type
    obtain ⟨f, i, ne⟩ := R.ideals.exists_ne_zero (x := (Two.x L).map z (z.comp (Two.base L))) (y := (Two.y L).map z (z.comp (Two.base L))) (P := Q)
      fun σ _ e => (s _ m σ).ne ((congrArg (‖·.hom b‖) e.symm).trans one)
    obtain ⟨g, p⟩ := exists_apart_copy f (y.comp χ)
    have := Act.rank_eq_zero_of_spectrum n p (by simp [k _ (copy_mem_ideal g i)])
    exact ne ((Var.map_pair (x := Two.x L) (y := Two.y L) z _ _ f (fun _ => rfl) fun _ => rfl).symm.trans (by simpa using this))
  choose t pow far using fun n => exists_isPow b n (y, ρ, χ)
  have lim := Act.tendsto_rank_pow (ρ := y.comp χ) (fun n => (pow n).map (Two.x L).hom) fun n => by have := far n; apart!
  rw [measureReal_def, show (y.comp χ).spectrum {z | z.rank (Two.x L b) = 1} = 0 from measure_eq_zero_iff_ae_notMem.2 null] at lim
  filter_upwards [lim.eventually_lt_const p] with n l a h
  obtain ⟨g, rfl⟩ := (pow n).exists_smul h
  obtain ⟨_, ⟨θ, rfl⟩, -, e⟩ := HasConst.serves (Entire L) g ∅ (fun _ => t n) countable_empty (by simp)
  rw [Act.comp_apply, (both _ (apart_prod.1 (far n)).2).1] at l
  grw [show g • t n = θ * t n * ↑θ⁻¹ from (Units.eq_mul_inv_iff_mul_eq θ).2 (e 0).symm]
  simp only [map_mul]; exact (rank_mul_le_mid ..).trans_lt l

end QuaternionForms.Global.Charts.Jets
