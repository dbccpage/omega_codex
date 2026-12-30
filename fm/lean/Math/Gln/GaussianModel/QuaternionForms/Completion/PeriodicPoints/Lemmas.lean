import Gln.GaussianModel.QuaternionForms.GlobalCurve.Basic.Theorems
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Basic.Corank

noncomputable section
namespace QuaternionForms.Periods
open GaussianFoundations.Laurent Set Function MeasureTheory Filter Topology Global Pointwise
open GaussianFoundations (Flow)
open PowerSeries (X C constantCoeff)
open scoped ENNReal PowerSeries
variable {k E A A' B D : Type} [OpField k] [OpField E] [NRing A] [NRing A'] [NRing B] [NRing D] {γ : Type*} [MulAction 𝔖 γ] [Nominal γ]

variable (A) in
def far : Filter A where
  sets := {s | ∃ z : Frame, ∀ a, a ⫫ z → a ∈ s}
  univ_sets := by simp
  sets_of_superset h l := h.imp fun _ h a p => l (h a p)
  inter_sets := fun ⟨z, h⟩ ⟨w, k⟩ => (exists_frame (z, w)).imp fun _ l a p => (apart_prod.1 (l.of_frame p)).imp (h a) (k a)

theorem far_apart (z : γ) : ∀ᶠ a in far A, a ⫫ z := (exists_frame z).imp fun _ l _ => l.of_frame
theorem far_comp {p : B → Prop} (h : ∀ᶠ b in far B, p b) (φ : A →ᵣ B) : ∀ᶠ a in far A, p (φ a) := Exists.imp (fun _ h _ q => h _ (φ.apart q)) h
theorem far_copy {p : A → Prop} (h : ∀ᶠ a in far A, p a) (a : A) : ∃ g : 𝔖, p (g • a) := let ⟨z, h⟩ := h; (exists_apart_copy a z).imp fun _ => h _
theorem far_one {p : A → Prop} (h : ∀ᶠ a in far A, p a) : p 1 := by simpa using far_copy h 1

theorem agrees_iff {ρ τ : Act A B} : ρ.Agrees τ ↔ ∀ᶠ a in far A, ρ a = τ a :=
  ⟨fun h => ((far_apart ρ).and (far_apart τ)).mono fun _ p => h p.1 p.2, fun ⟨z, h⟩ => Act.agrees_of_apart z h⟩

theorem exists_pair (c : k →ᵣ A) (d : k →ᵣ A') (ρ : Act A B) (τ : Act A' B) (h : ∀ᶠ q in far k, ρ (c q) = τ (d q)) (p : ρ ⫫ τ) :
    ∃ χ : Act (RTensor₂ c d) B, (∀ᶠ a in far A, χ (RTensor₂.inl c d a) = ρ a) ∧ ∀ᶠ a in far A', χ (RTensor₂.inr c d a) = τ a :=
  (RTensor₂.exists_act c d ρ τ (agrees_iff.2 h) p.commutes apart_unit apart_unit).imp fun _ h => h.2.2.imp agrees_iff.1 agrees_iff.1

theorem agrees_pair {c : k →ᵣ A} {d : k →ᵣ A'} {ρ τ : Act (RTensor₂ c d) B} (x : ∀ᶠ a in far _, ρ (RTensor₂.inl c d a) = τ (RTensor₂.inl c d a))
    (y : ∀ᶠ a in far _, ρ (RTensor₂.inr c d a) = τ (RTensor₂.inr c d a)) : ρ.Agrees τ := by
  obtain ⟨⟨u, x⟩, w, y⟩ := And.intro x y
  obtain ⟨z, l⟩ := exists_frame ((u, w), ρ, τ)
  have one : ρ 1 = τ 1 := by simpa using x 1
  let R : Subring (RTensor₂ c d) := ⟨⟨⟨⟨{f | ρ (fresh z 0 f) = τ (fresh z 0 f)}, by simp +contextual⟩, by simpa⟩, by simp +contextual, by simp⟩, by simp⟩
  intro f p q
  have : ρ (fresh z 0 f) = τ (fresh z 0 f) := RTensor₂.mem (Q := R) (fun a => by simpa [R] using x _ (apart_prod.1 (apart_prod.1 (l.of_frame (fresh_apart z 0 a))).1).1)
    (fun a => by simpa [R] using y _ (apart_prod.1 (apart_prod.1 (l.of_frame (fresh_apart z 0 a))).1).2) f
  obtain ⟨g, e⟩ := exists_fresh_eq z 0 f
  obtain ⟨s, i, fix⟩ := (apart_prod.2 ⟨p, q⟩).exists_glue (g := g) (h := 1) (by rw [one_smul, ← e]; exact (apart_prod.1 (l.of_frame (fresh_apart z 0 f))).2)
  simp only [one_smul, Prod.smul_mk, Prod.mk.injEq, Act.smul_eq_iff] at fix
  simpa [e, ← i, fix] using this

theorem rank_copy [HasConst A] (ρ : Act A E) (g : 𝔖) (a : A) : ‖ρ (g • a)‖ = ‖ρ a‖ := by
  have h (g : 𝔖) (a : A) : ‖ρ (g • a)‖ ≤ ‖ρ a‖ := by
    obtain ⟨_, ⟨θ, rfl⟩, -, e⟩ := HasConst.serves A g ∅ (fun _ => a) countable_empty (by simp)
    rw [θ.eq_mul_inv_iff_mul_eq.2 (e 0).symm, map_mul, map_mul]; exact rank_mul_le_mid ..
  exact (h g a).antisymm (by simpa using h g⁻¹ (g • a))

theorem integral_le [HasConst A] (ρ : Act A E) (a : A) : ∫ t, t.rank a ∂ρ.spectrum ≤ ‖ρ a‖ := by
  obtain ⟨g, p⟩ := exists_apart_copy a ρ
  convert (Act.integral_spectrum_le p).trans (rank_copy ρ g a).le using 3 with t
  obtain ⟨_, _, _, rfl⟩ := t.exists_eq_type; simp

theorem exists_summand [HasConst A] (ρ : Act A E) {W} (m : MeasurableSet W) :
    ∃ τ : Act A E, (∀ a, τ a = ρ.event W * ρ a) ∧ τ.spectrum = ρ.spectrum.restrict W := by
  have c := Plain.cuts ρ m
  obtain ⟨ρ', _, -, d, one, s, -⟩ := Act.exists_event (ρ := ρ) m apart_unit
  refine ⟨.of ρ (ρ.event W * ρ ·) (by simp [mul_add]) (fun a b => ?_) fun g e a => by simp [Act.smul_event m, e, Act.smul_eq_iff.1 e], fun _ => rfl,
    (Act.spectrum_eq_of_rank (ρ := ρ') (z := (ρ, ρ')) zero_le_one fun a p => ?_).trans (by simpa)⟩
  · rw [Commute.mul_mul_mul_comm (c.comm a), c.idem, map_mul]
  · simp [d.quot_apply (apart_prod.1 p).1 (apart_prod.1 p).2, one]

theorem exists_rescaled [HasConst A] {ρ : Act A E} {j : E →ᵣ A} (h : ∀ᶠ u in far E, ρ (j u) = u * ρ 1) (n : ρ 1 ≠ 0) (z : γ) :
    ∃ τ : Act A E, τ ⫫ z ∧ (∀ᶠ u in far E, τ (j u) = u) ∧ ∀ a, ‖τ a‖ = ‖ρ 1‖⁻¹ * ‖ρ a‖ := by
  obtain ⟨τ, q, u, w, -, -, d, i, r, uw, wu, e⟩ := Act.exists_unital (.id E) ρ (e := ρ 1) (by simp) n rfl apart_unit apart_unit
  simp only [NHom.id_apply] at e
  have rank (b : E) (l : ρ 1 * b * ρ 1 = b) : ‖u * b * w‖ = ‖b‖ :=
    (rank_mul_le_mid ..).antisymm (by convert rank_mul_le_mid w (u * b * w) u using 2; nth_rw 1 [← l]; simp only [← wu, mul_assoc])
  obtain ⟨f, fix⟩ : ∀ᶠ b in far E, τ (j b) = b := by
    filter_upwards [h, far_apart (ρ, τ, q, u, w)] with b h p
    have : q * (τ (j b) - b) = 0 := by
      rw [mul_sub, e _ (j.apart p), h, ← wu, (show u ⫫ b by apart!).commute.left_comm, (show q ⫫ b by apart!).commute.eq, ← i, ← uw]
      simp [mul_assoc]
    have := (show q ⫫ τ (j b) - b from (sub_apart (Act.apply_apart d.symm (j.apart (by apart!))) (by apart!)).symm).rank_mul.symm.trans (norm_eq_zero.2 this)
    simpa [r, n, sub_eq_zero] using this
  obtain ⟨g, p⟩ := exists_apart_copy τ z
  refine ⟨g • τ, p, ⟨g • f, fun b p => ?_⟩, fun a => ?_⟩
  · have := fix (g⁻¹ • b) (by simpa using p.smul g⁻¹)
    simp only [mem_ofPred_eq, map_smul] at this; simp [Act.smul_apply, this]
  obtain ⟨s, p⟩ := exists_apart_copy a (ρ, τ, q, u, w)
  rw [Act.smul_apply, rank_smul, rank_copy, ← rank_copy τ s, ← rank_copy ρ s a, ← rank (ρ (s • a)) (by simp), ← e _ p,
    Apart.rank_mul (Act.apply_apart d.symm (by apart!)).symm, r, inv_mul_cancel_left₀ (by simpa)]

theorem exists_isSummandQuotient (χ : Act A E) (o : χ 1 = 1) [HasConst A] {N : RIdeal E} (s : Saturated N) (h : ∀ a, ∀ m ∈ N, χ a * m ∈ N) :
    ∃ χ' χ'', χ.IsSummandQuotient χ' χ'' ∧ img (χ' 1) = N := by
  obtain ⟨e, -, rfl⟩ := saturated_iff_img.1 s
  obtain ⟨χ', χ'', d, l, r, -⟩ := Act.exists_isSummandQuotient_field (ρ := χ) (f := e) (z := ()) (by simp [o]) (fun a _ => mem_img.1 (h a e (by simp)))
    apart_unit apart_unit
  exact ⟨χ', χ'', d, img_eq_img.2 ⟨r, l⟩⟩

theorem small_act {c : k →ᵣ A} {c' : k →ᵣ B} {χ : Act A B} (h : ∀ᶠ q in far k, χ (c q) = c' q) {ε a} (s : Small c ε a) : Small c' ε (χ a) := by
  obtain ⟨q, u, w, l, rfl⟩ := s
  obtain ⟨g, e⟩ := far_copy h q
  obtain ⟨x, y, f⟩ := exists_factor (rank_smul g q).ge
  refine ⟨g • q, χ (u * c x), χ (c y * w), by simpa, ?_⟩
  nth_rw 1 [← f, ← e]; simp only [map_mul, mul_assoc]

theorem rk_hull (c : k →ᵣ E) (J : RIdeal E) : Rk (hull c J) J = 0 := by
  rw [← Submodule.span_eq (hull c J), Gauge.span_eq_zero]
  refine fun b h => le_zero_iff.1 (ENNReal.le_of_forall_pos_le_add fun ε p _ => ?_)
  obtain ⟨a, m, q, u, w, l, e⟩ := h ε p
  calc Rk (img b) J ≤ Rk (img (b - a) ⊔ J) J := Rk.mono_left (img_le.2 (mem_img_sup.2 ⟨1, by simpa⟩))
    _ ≤ Rk (img (b - a)) ⊥ := by rw [Gauge.sup_self]; exact Rk.anti_right bot_le
    _ ≤ _ := by simpa [e, ← NNReal.coe_le_coe] using (rank_mul_le_mid u (c q) w).trans (by simpa)

theorem gauge_smul_le (G : Gauge Aᵐᵒᵖ) {a : A} {J : RIdeal A} (h : G (a • J) J = 0) (I : RIdeal A) : G (a • I) J ≤ G I J :=
  (G.triangle _ (a • J) _).trans (by simpa [h] using G.smul_le a I J)

theorem gauge_half (G : Gauge Bᵐᵒᵖ) {c : k →ᵣ A} {χ : Act A B} {J : RIdeal B} (h : ∀ a, G (χ a • J) J = 0) {a} (s : Small c 2⁻¹ a) :
    2 * G (img (χ a)) J ≤ G ⊤ J := by
  obtain ⟨e, i, r⟩ := exists_idempotent k (r := 2⁻¹) (by norm_num) (by norm_num)
  have le (p : k) (l : 2⁻¹ ≤ ‖p‖) : G (img (χ a)) J ≤ G (img (χ (c p))) J := by
    obtain ⟨u, w, rfl⟩ := s.through l
    exact (G.mono_left (by simp)).trans (gauge_smul_le G (h u) _)
  have mul (p q : k) : χ (c p) • img (χ (c q)) = img (χ (c (p * q))) := by simp
  have := (G.triangle _ _ J).trans (add_le_add (G.smul_le (χ (c (1 - e))) (img (χ (c (1 - e)))) (img (χ (c e)) ⊔ J)) le_rfl)
  rw [Submodule.smul_sup', mul, mul, IsIdempotentElem.one_sub i, IsIdempotentElem.one_sub_mul_self i, map_zero, map_zero, img_zero, bot_sup_eq, h, add_zero] at this
  rw [two_mul]
  exact (add_le_add (le e r.ge) ((le (1 - e) (by rw [rank_one_sub i, r]; norm_num)).trans this)).trans ((G.sup_left ..).ge.trans (G.mono_left le_top))

variable (E) in
abbrev cc : E⟦X⟧ →ᵣ E := Series.constantCoeffHom Unit E

theorem cc_apply (f : E⟦X⟧) : cc E f = constantCoeff f := rfl

theorem sub_C_mem (f : E⟦X⟧) : f - C (constantCoeff f) ∈ img (X : E⟦X⟧) := mem_img.2 (PowerSeries.X_dvd_iff.2 (by simp))

theorem pull_C (J : RIdeal E⟦X⟧) : RIdeal.pull (C (R := E)) (J ⊔ img X) = RIdeal.push (cc E) J := by
  refine le_antisymm (fun a m => ?_) ((RIdeal.push_le _).2 fun f m => ?_)
  · have := RIdeal.mem_push (cc E) (RIdeal.mem_pull _ |>.1 m)
    rwa [RIdeal.push_sup, RIdeal.push_img, cc_apply X, PowerSeries.constantCoeff_X, img_zero, sup_bot_eq] at this
  · exact (sub_sub_cancel f _ ▸ sub_mem (Submodule.mem_sup_left m) (Submodule.mem_sup_right (sub_C_mem f)) : C _ ∈ J ⊔ img X)

theorem rk_cc (I J : RIdeal E⟦X⟧) : Rk (RIdeal.push (cc E) I) (RIdeal.push (cc E) J) = SRk I (J ⊔ img X) := by
  have : SRk (I ⊔ (J ⊔ img X)) (J ⊔ img X) = _ :=
    Gauge.along_eq_pull (A := E) (B := E⟦X⟧) Rk (φ := C) le_sup_right fun f _ => ⟨constantCoeff f, Submodule.mem_sup_right (sub_C_mem f)⟩
  rw [SRk.sup_self, ← sup_assoc, pull_C, pull_C] at this
  simpa using this.symm

theorem seriesRank_sup_X_pow_le (J : RIdeal E⟦X⟧) (N : ℕ) : SRk ⊤ (J ⊔ img (X ^ N)) ≤ N * SRk ⊤ (J ⊔ img X) := by
  induction N with
  | zero => simp
  | succ N h =>
    rw [Nat.cast_succ, add_one_mul]
    refine (SRk.triangle _ _ _).trans (add_le_add h ((SRk.sup_le_add ..).trans ?_))
    rw [SRk.eq_zero le_sup_left, zero_add]
    refine (SRk.mono (img_le.2 (by simpa using RIdeal.mul_mem_smul (X ^ N : E⟦X⟧) (Submodule.mem_top (x := 1)))) ?_).trans (SRk.smul_le (X ^ N) _ _)
    rw [Submodule.smul_sup', smul_img]
    exact sup_le_sup_right (RIdeal.smul_le.2 fun f m => PowerSeries.X_pow_mul (φ := f) ▸ RIdeal.mul_mem m _) _

theorem seriesRank_le_rankGauge_add {J : RIdeal E⟦X⟧} {f} (m : f ∈ J) (N : ℕ) : SRk ⊤ J ≤ N * Rk ⊤ (RIdeal.push (cc E) J) + SRk (img (X ^ N)) (img f) := by
  have := rk_cc ⊤ J
  rw [RIdeal.push_top, map_one, img_one] at this
  exact this ▸ (SRk.triangle _ _ _).trans (add_le_add (seriesRank_sup_X_pow_le J N) ((SRk.self_sup ..).le.trans (SRk.anti_right (img_le.2 m))))

theorem seriesRank_eq_zero_of_rankGauge_eq_zero {J : RIdeal E⟦X⟧} {f} (m : f ∈ J) (fin : SRk ⊤ (img f) ≠ ∞) (h : Rk ⊤ (RIdeal.push (cc E) J) = 0) : SRk ⊤ J = 0 :=
  le_zero_iff.1 (ge_of_tendsto' (tendsto_SRk_X_pow_zero fin) fun N => by simpa [h] using seriesRank_le_rankGauge_add m N)

end QuaternionForms.Periods
