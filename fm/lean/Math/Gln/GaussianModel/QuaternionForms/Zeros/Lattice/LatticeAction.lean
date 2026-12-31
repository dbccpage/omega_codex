import Gln.GaussianModel.QuaternionForms.Zeros.Lattice.Resultant

noncomputable section
namespace QuaternionForms.Resultant
open GaussianFoundations.Laurent Set Function Filter Topology MvPowerSeries MeasureTheory
open scoped ENNReal NNReal

variable {E R ι : Type} [VField E] [NRing R] [Fintype ι] {n : ι → ℝ≥0} {f : ι → PowerSeries (𝒪 E)} {ϖ : ι → 𝒪 E}

structure IsRep (a : ι → MvPowerSeries ι (𝒪 E)) (r : ℝ≥0) (N : ℕ) (θ : MvPowerSeries ι (𝒪 E) →+ 𝒪 E) : Prop where
  mul {b} : (∀ i, Commute b (a i)) → ∀ f, θ (b * f) = θ b * θ f
  zero (i f) : θ (a i * f) = 0
  le_v {s : ℝ} {f} : (∀ d, s ≤ v (coeff d f : 𝒪 E).val) → s ≤ v (θ f : E)
  small (s : ℝ) : ∃ n, ∀ f, Small n f → s ≤ v (θ f : E)
  len {b} : (∀ i, Commute b (a i)) → seriesQuotientLength (insert b (range a)) = N * len (θ b + (1 - θ 1)).val
  rank : N * ‖(θ 1 : E)‖ = r
  const : ∃ z : Frame, ∀ c, c ⫫ z → θ (C c) = c * θ 1

variable (E) in
theorem exists_pack (κ : Type) [Fintype κ] [DecidableEq κ] [Nonempty κ] : ∃ π : Act (Matrix κ κ (𝒪 E)) (𝒪 E), π.Unital ∧
    (∃ z : Frame, ∀ c, c ⫫ z → π (.diagonal fun _ => c) = c) ∧ ∀ M,
    Len ⊤ (Mx.img M) = Fintype.card κ * len (π M : E) ∧ Fintype.card κ * ‖(π M : E)‖ = Mx.rk (Mx.val M) ∧ Mx.v (Mx.val M) ≤ v (π M : E) := by
  obtain ⟨e, P, f⟩ : ∃ (e : 𝒪 E) (P : Mx.Packing e κ), P.Full := let ⟨_, _, _, _, f, _⟩ := Mx.exists_full (Const E) κ (); ⟨_, _, f.map (𝒪.ofConst E)⟩
  obtain ⟨π, -, o, k, h⟩ := Act.exists_of_partial (Mx.pack P P) (apart_unit (z := (e, P.inj, P.proj)))
    (fun g e M _ => by
      simp only [Prod.smul_mk, Prod.mk.injEq, funext_iff, Pi.smul_apply] at e
      simp [Mx.pack, Finset.smul_sum, e]) (by simp)
    fun a b _ p => Mx.pack_mul P P P a fun i j => ((apart_prod.1 p).1.entry i j).symm.comm
  obtain ⟨z, l⟩ := exists_frame ((e, P.inj, P.proj), π)
  refine ⟨π, ⟨o.trans ((Mx.pack_one P).trans f)⟩, ⟨z, fun c p => ?_⟩, fun M => ?_⟩
  · have q := apart_prod.1 ((l.of_frame p).of (y := Matrix.diagonal fun _ : κ => c) fun g e => by ext1; simp [Matrix.diagonal_apply, e])
    have r (i) := ((apart_prod.1 (apart_prod.1 (apart_prod.1 (l.of_frame p)).1).2).1.symm.apply i).comm.eq
    simp [k _ q.1 q.2, Mx.pack, Matrix.diagonal_apply, r, mul_assoc, ← Finset.mul_sum, show _ = _ from f]
  obtain ⟨g, p, h⟩ := h M
  have l : Mx.Like (Mx.val (g • M)) (π M : E) := by
    rw [h, ← 𝒪.incl_apply, Mx.map_pack]
    exact Mx.like_pack f _ ((apart_prod.1 p).1.of fun k e => (Mx.val_copy _ k).symm.trans (congrArg Mx.val e)).symm
  refine ⟨by simpa [Mx.Len_top_img] using l.len, by simpa using l.rk.symm, h ▸ le_v_coe_sum fun i _ => le_v_coe_sum fun j _ => ?_⟩
  exact le_trans ((Mx.le_v.1 (le_refl (Mx.v (Mx.val M))) i j).trans (v_smul g _).ge) 
    ((v_le_mul_left (P.inj i).v_nonneg _).trans (v_le_mul_right (P.proj j).v_nonneg _))

theorem Eqns.small {a} (h : Eqns n f ϖ a) {M} (m : ∀ i, ϖ i ∈ levels E M 1) {θ : MvPowerSeries ι (𝒪 E) →+ 𝒪 E} (z : ∀ i f, θ (a i * f) = 0) {s : ℝ}
    (l : ∀ f, (∀ d, s ≤ v (coeff d f : 𝒪 E).val) → s ≤ v (θ f : E)) : ∃ n, ∀ f, Small n f → s ≤ v (θ f : E) := by
  classical
  have (i : ι) : ∃ k, ∀ q, s ≤ v (θ (X i ^ k * q) : E) := by
    obtain ⟨k, u, e⟩ := (h.var i).dvd
    replace e := congrArg (Series.inVar i) e; simp only [map_pow, map_mul, Series.inVar_X] at e
    set d := X i ^ k - a i * Series.inVar i u with ed
    have one : d ∈ (levels E M).series ι 1 := mem_series_of_dvd (by rw [ed, e, ← sub_mul]; exact (dvd_sub_comm.1 (h.dvd i)).mul_right _) (m i)
    have pow (j) : d ^ j ∈ (levels E M).series ι j := by
      induction j with | zero => exact RingFiltration.zero _ _ | succ j I => exact pow_succ d j ▸ RingFiltration.mul _ I one
    refine ⟨k * (⌈s⌉₊ * (M + 1)), fun q => ?_⟩
    obtain ⟨c, e⟩ := ((commute_X d i).symm.pow_left k).sub_dvd_pow_sub_pow (⌈s⌉₊ * (M + 1))
    rw [pow_mul, eq_add_of_sub_eq e, sub_sub_cancel, add_mul, map_add]
    simp only [mul_assoc, z, zero_add]
    exact l _ fun d => le_v_of_le (mem_levels_mul.1 (RingFiltration.mem_series.1 (mul_mem_right (pow _) q) d)) (Nat.le_ceil s)
  choose k p using this
  have key (S : Finset ι) : ∀ f, (∀ d : ι →₀ ℕ, (∀ i ∈ S, d i < k i) → s ≤ v (coeff d f : 𝒪 E).val) → s ≤ v (θ f : E) := by
    induction S using Finset.induction with
    | empty => simpa using l
    | insert i S _ I =>
      intro f h
      obtain ⟨g, e⟩ : ∃ g : MvPowerSeries ι (𝒪 E), ∀ d, coeff d g = if d i < k i then coeff d f else 0 := ⟨fun d => _, fun _ => rfl⟩
      obtain ⟨q, d⟩ : X i ^ k i ∣ f - g := X_pow_dvd_iff.2 (by simp +contextual [e])
      rw [eq_add_of_sub_eq d, map_add]
      exact le_v_add (p i q) (I g fun d l => by rw [e]; split_ifs with c; exacts [h d (by simpa [c]), by simp])
  refine ⟨∑ i, k i + 1 + ⌈s⌉₊, fun f h => key .univ f fun d l => le_v_of_le (h d ?_) (Nat.ceil_le.1 (by omega))⟩
  have := Finset.sum_le_sum fun i m => (l i m).le
  rw [Finsupp.degree_eq_sum]; omega

theorem Eqns.exists_rep [VComplete E] {ρ : Act R (MvPowerSeries ι (𝒪 E))} {a : ι → R} (h : Eqns n f ϖ fun i => ρ (a i)) (p : ∀ i, 0 < v (ϖ i : E)) :
    ∃ (N θ : _) (σ : Act R (𝒪 E)) (z : Frame), IsRep (fun i => ρ (a i)) (∏ i, n i) N θ ∧ ∀ b, b ⫫ z → σ b = θ (ρ b) := by
  classical
  obtain ⟨κ, _, _, e, β, W, -, r⟩ := exists_basis h.var h.apart fun _ => apart_unit
  obtain ⟨M, m⟩ := exists_level p
  have H : IsBasisMod C (⨆ i, img (ρ (a i))) e β := h.isBasisMod W (complete_levels M) (.id _) m
  obtain ⟨π, _, ⟨w, d⟩, P⟩ := exists_pack E κ
  have ap {γ : Type} [MulAction 𝔖 γ] {z : γ} (p : (ρ, a, e, β) ⫫ z) : (ρ, ⨆ i, img (ρ (a i)), e, β) ⫫ z := p.of fun g e => by
    simp only [Prod.smul_mk, Prod.mk.injEq] at e
    simp [e, ← Act.smul_eq_iff.1 e.1, show ∀ i, g • a i = a i from congrFun e.2.1]
  obtain ⟨τ, -, -, t⟩ := H.exists_act (by simp) (ρ.preserves_iSup_img a) (ap apart_unit)
  obtain ⟨z, l⟩ := exists_frame ((ρ, a, e, β), τ)
  let θ : _ →+ 𝒪 E := .mk' (fun b => π (H.matrix b)) (by simp)
  have eθ (b) : θ b = π (H.matrix b) := rfl
  have zero (i f) : θ (ρ (a i) * f) = 0 := (congrArg π <| Matrix.ext fun j k => congrFun (H.rem_eq_zero.2
    (Submodule.mem_iSup_of_mem i (by simp [mul_assoc]))) j).trans (map_zero π)
  have le {s : ℝ} (f) (l : ∀ d, s ≤ v (coeff d f : 𝒪 E).val) : s ≤ v (θ f : E) := by
    refine le_trans (Mx.le_v.2 fun i j => le_v_of_forall_lt fun r k => ?_) (P _).2.2
    obtain o | o := le_total r 0
    · exact le_v_of_le (s := 0) (𝒪.v_nonneg _) o
    obtain ⟨c, w, p⟩ := exists_within_apart E k (β j)
    lift c to 𝒪 E using le_v_of_le w.le o
    obtain ⟨g, rfl⟩ : ∃ g : MvPowerSeries ι (𝒪 E), g * C c = f :=
      ⟨fun d => .mk _ (le_v_mul_of_le (r := 0) (l d) w.inv (by simp)), MvPowerSeries.ext fun d =>
        (coeff_mul_C ..).trans (𝒪.ext (Ring.inverse_mul_cancel_right _ _ w.unit))⟩
    rw [Mx.val_apply, H.matrix_apply, (Series.C_apart (𝒪.coe_apart_iff.1 p)).comm.right_comm, H.rem_mul]
    exact w.le.trans (v_le_mul_left (𝒪.v_nonneg _) _)
  refine ⟨Fintype.card κ, θ, π.comp τ, z, ⟨fun c f => by simp [eθ, H.matrix_mul (mem_stab c)], zero, le _, fun s => h.small m zero le, fun {b} c => ?_, ?_, ?_⟩,
    fun b p => ?_⟩
  · simpa [(P _).1, eθ] using colen_eq_matrix Len H c (t := ∅) (by simp)
  · simpa [eθ, (P _).2.1, Mx.val, Matrix.diagonal_map (map_zero (𝒪.incl E))] using r E (.id _)
  · refine (exists_frame (β, w, θ 1)).imp fun z l c p => ?_
    replace p := l.of_frame p; simp only [apart_prod] at p
    rw [p.2.2.comm]; nth_rw 2 [← d c p.2.1]; rw [eθ, eθ, ← map_mul]
    congr 1; ext1 i j; simp only [H.matrix_apply, Matrix.mul_diagonal, (Series.C_apart (p.1.symm.apply j).symm).comm.eq, H.rem_mul, one_mul]
  · exact congrArg π (t b (ap (apart_prod.1 (l.of_frame p)).1.symm).symm (apart_prod.1 (l.of_frame p)).2)

theorem lenTo_eq {a b : E} {s r : ℝ} (h : r ≤ v (a - b)) (l : s ≤ r) : lenTo s a = lenTo s b := by
  have e (t) (k : t < s) : rks t a = rks t b := by simpa using rks_add_of_rks_eq_zero (rks_eq_zero_of_le h (k.trans_le l)) b
  exact (lenTo_le_of_rks fun t _ k => (e t k).ge).antisymm (lenTo_le_of_rks fun t _ k => (e t k).le)

def lenLim (x : Pt R) (u : ℕ → R) : ℝ≥0∞ := ⨆ n : ℕ, .ofReal (x.lenTo n (u n))

namespace IsRep
variable {a : ι → MvPowerSeries ι (𝒪 E)} {b c : MvPowerSeries ι (𝒪 E)} {r : ℝ≥0} {N : ℕ} {θ : MvPowerSeries ι (𝒪 E) →+ 𝒪 E}

theorem dvd (h : IsRep a r N θ) (k : ∀ i, Commute b (a i)) (d : Nearly b c) : θ b ∣ θ c := by
  have : Module.FinitePresentation (𝒪 E)ᵐᵒᵖ (𝒪 E ⧸ img (θ b)) :=
    Module.finitePresentation_of_surjective _ (Submodule.mkQ_surjective _) (by rw [Submodule.ker_mkQ]; exact Submodule.fg_span_singleton _)
  rw [← mem_img, ← iInf_level (Y := img (θ b)), Submodule.mem_iInf]
  intro s
  obtain ⟨n, l⟩ := h.small s
  obtain ⟨q, m⟩ := d n
  rw [sup_comm, mem_img_sup]
  exact ⟨θ q, by simpa [h.mul k] using l _ m⟩

theorem seriesQuotientLength_eq_of_fresh (h : IsRep a r N θ) {ρ : Act R (MvPowerSeries ι (𝒪 E))} [ρ.Unital] {σ : Act R (𝒪 E)} {z : Frame} (e : ∀ b, b ⫫ z → σ b = θ (ρ b))
    {u : ℕ → R} (p : u ⫫ z) (q : u ⫫ σ) (k : ∀ n i, Commute (ρ (u n)) (a i)) (l : ∀ n, b - ρ (u n) ∈ (levels E 0).series ι n) [VComplete E] :
    seriesQuotientLength (insert b (range a)) = N * ∫⁻ x, lenLim x u ∂σ.measure := by
  have t (n : ℕ) : (n : ℝ) ≤ v ((θ b : E) - σ (u n)) := by
    simpa [e _ (p.apply n)] using h.le_v (RingFiltration.mem_series.1 (l n))
  rw [h.len fun i => sub_eq_zero.1 <| ((complete_levels 0).series ι).eq_zero fun n => by
    simpa [sub_mul, mul_sub, (k n i).eq] using sub_mem (mul_mem_right (l n) (a i)) (mul_mem_left (l n) (a i))]
  refine congrArg _ (Act.len_of_tendsto q (tendstoM_of_v fun s => (eventually_ge_atTop ⌈s⌉₊).mono fun n l => ?_) fun s => ?_)
  · simpa [Act.pad, e 1, v_sub_comm] using le_v_of_le (t n) (Nat.ceil_le.1 l)
  · filter_upwards [Measure.support_mem_ae_of_regular] with x m
    refine tendsto_atTop_of_eventually_const (i₀ := s) fun n l => ?_
    have := Act.v_le_of_support m (sub_apart (q.apply n) (q.apply s))
    simp only [map_sub, 𝒪.coe_sub] at this
    simpa using lenTo_eq (le_trans (by simpa using le_v_sub (t s) (le_v_of_le (t n) (Nat.cast_le.2 l))) this) (le_refl (s : ℝ))

theorem seriesQuotientLength_eq {ρ : Act R (MvPowerSeries ι (𝒪 E))} [ρ.Unital] {a : ι → R} (h : IsRep (fun i => ρ (a i)) r N θ) {σ : Act R (𝒪 E)} {z : Frame}
    (e : ∀ b, b ⫫ z → σ b = θ (ρ b)) {u : ℕ → R} (p : u ⫫ ρ) (q : u ⫫ a) (l : ∀ n, b - ρ (u n) ∈ (levels E 0).series ι n) [VComplete E] :
    seriesQuotientLength (insert b (range fun i => ρ (a i))) = N * ∫⁻ x, lenLim x u ∂σ.measure := by
  obtain ⟨g, f, s⟩ := (apart_prod.2 ⟨p, q⟩).exists_away (z, σ)
  simp only [Prod.smul_mk, Prod.mk.injEq, Act.smul_eq_iff, apart_prod] at f s
  have := h.seriesQuotientLength_eq_of_fresh (b := g • b) e s.1 s.2 (fun n i => (((f.2 ▸ q.smul g).apply n).symm.apply i).symm.comm.map ρ)
    (by simpa only [Pi.smul_apply, f.1, ← smul_sub, RingFiltration.mem_series, mem_levels, Series.coeff_copy, 𝒪.coe_smul, v_smul] using l)
  rw [← seriesQuotientLength_copy g]
  simpa [image_insert_eq, ← range_comp', ← f.1, show ∀ i, g • a i = a i from congrFun f.2, lenLim] using this

end IsRep
end QuaternionForms.Resultant
