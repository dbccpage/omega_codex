import Gln.GaussianModel.QuaternionForms.Disc.Comparison.Parameter
import Gln.GaussianModel.QuaternionForms.Disc.Comparison.MapsOntoLattices

noncomputable section
namespace QuaternionForms.DiscComparison
open GaussianFoundations.Laurent Set Function Filter MulOpposite
open PowerSeries (X C coeff)
open scoped PowerSeries ENNReal Pointwise

variable {k R R' F F' : Type} [OpField k] [Ring R] [Ring R'] [VField F] [VField F'] {r : ℝ} {m : ℕ}

theorem exists_copy_on {α : Type*} [MulAction 𝔖 α] [Nominal α] (z : Frame) (x : α) : ∃ g : 𝔖, g • z.fst = z.fst ∧ Lies (range z) (g • x) := by
  obtain ⟨f, l⟩ := exists_frame x
  have p : Lies (range f \ range z.fst) (Subtype.val : ↥(range f \ range z.fst) → Site) :=
    ⟨_, le_rfl, (countable_range f).mono sdiff_subset, fun g h => funext fun s => h s s.2⟩
  obtain ⟨w, a, q⟩ := (apart_frame_iff.2 (p.mono (sdiff_subset_compl ..))).exists_frame
  obtain ⟨g, i, j⟩ := Frame.exists_perm₁ a z.snd_apart_fst
  refine ⟨g, i, z.lies.of fun h e => ?_⟩
  have u : (g⁻¹ * h * g) • z.fst = z.fst := by rw [mul_smul, mul_smul, i, Frame.smul_fst, e, inv_smul_eq_iff, i]
  have v : (g⁻¹ * h * g) • w = w := by rw [mul_smul, mul_smul, j, Frame.smul_snd, e, inv_smul_eq_iff, j]
  rw [← inv_smul_eq_iff, ← mul_smul, ← mul_smul]
  refine l.fixed fun s m => ?_
  by_cases n : s ∈ range z.fst
  · obtain ⟨n, rfl⟩ := n; exact Frame.smul_eq_iff.1 u n
  · exact congrFun (q.fixed (forall_mem_range.2 (Frame.smul_eq_iff.1 v))) ⟨s, m, n⟩

theorem exists_step {M : Type} [AddCommGroup M] [Module kᵐᵒᵖ M] {Y Z : Submodule kᵐᵒᵖ M} [IsLat k (M ⧸ Y)] [IsLat k (M ⧸ Z)] (l : Z ≤ Y) (h : Rk Y Z ≤ 1) :
    ∃ u, (kᵐᵒᵖ ∙ u) ⊔ Z = Y := by
  have f : (Y.map Z.mkQ).FG := by simpa [Submodule.ker_mapQ] using Bezout.fg_ker (Submodule.factor l)
  obtain ⟨u, e⟩ := exists_eq_span f saturated_bot (by simpa [Rk.map_bot] using h)
  obtain ⟨u, rfl⟩ := Z.mkQ_surjective u
  rw [← image_singleton, ← Submodule.map_span] at e
  exact ⟨u, by simpa [sup_comm Z, l] using congrArg (Submodule.comap Z.mkQ) e.symm⟩

theorem isLat_pi {M : Type} [AddCommGroup M] [Module Rᵐᵒᵖ M] (N : Submodule Rᵐᵒᵖ M) [IsLat R (M ⧸ N)] :
    IsLat R ((Fin m → M) ⧸ Submodule.pi univ fun _ : Fin m => N) := by
  rw [show Submodule.pi univ _ = (N.mkQ.compLeft (Fin m)).ker by ext; simp [funext_iff]]
  exact .of_equiv ((N.mkQ.compLeft (Fin m)).quotKerEquivOfSurjective N.mkQ_surjective.comp_left)

def Split.conj (S : Split R m) (f : R⟦X⟧) : Row R := ∑ i, S.α i * toeplitzHom f * S.β i

theorem Split.β_conj (S : Split R m) {f} (h : Commute (C S.e) f) (i φ) : ser (S.β i (S.conj f φ)) = f * ser (S.β i φ) := by
  simp [conj, orth_apply, h.left_comm, e_mul]

theorem Split.map_conj (S : Split R m) (c : R →+* R') (f) : Row.map c (S.conj f) = (S.map c).conj (f.map c) := by simp [conj]

variable (T : SeriesSpace F)

theorem order_stab {R : Type} [NRing R] (c : Const F →ᵣ R) (s) {b} (h : b ⫫ T.frame) : C (c b) ∈ RIdeal.stab ((T.order s).push c.series) := by
  obtain ⟨f, _, -, e, -⟩ := T.exists_order_eq s
  rw [← e, RIdeal.push_img]; exact C_mem_stab_img (e ▸ T.lies_order) c (c.apart h)

theorem exists_complements (p : 0 < r) : ∃ (m : ℕ) (S : Split (Const F) m),
    S.e ⫫ T.frame ∧ m * ‖S.e‖ = r ∧ ∀ n : ℕ, S.pull (T.order (n / r)) = tail n := by
  obtain ⟨m, l⟩ := exists_nat_gt r
  have z := p.trans l
  obtain ⟨e, ⟨i, w⟩, a⟩ := (apart_unit (z := T.frame)).symm.exists_fresh
    (exists_idempotent (R := Const F) (r := r / m) (by positivity) ((div_le_one z).2 l.le)) fun g _ e h => by simpa [← smul_mul'] using h
  replace w : m * ‖e‖ = r := by rw [w, mul_div_cancel₀ _ z.ne']
  let J (n : ℕ) : Submodule (Const F)ᵐᵒᵖ (Fin m → ℕ → Const F) := .pi univ fun _ => vecs ((T.order (n / r)).colon (C e))
  have mem {n x} : x ∈ J n ↔ ∀ i, C e * ser (x i) ∈ T.order (n / r) := by simp [J]
  have anti n : J (n + 1) ≤ J n := fun x h => mem.2 fun i => T.order_anti (by gcongr; simp) (mem.1 h i)
  have top n : Rk ⊤ (J n) = n := by
    have := gauge_img_apart (Z := (Const F)⟦X⟧) SRk (Series.constHom Unit _) (I := T.order (n / r))
      (fun b h => by have := order_stab T (.id _) (n / r) h; rwa [push_id] at this) a
    rw [← T.order_of_nonpos le_rfl, T.rk_order le_rfl, Gauge.img_left] at this
    replace : Rk ⊤ (vecs ((T.order (n / r)).colon (C e))) = _ := (along_eq Rk ⊤ _).symm.trans this
    rw [← Submodule.pi_top univ, Gauge.pi, this, ← ENNReal.ofReal_mul (by simp),
      ← ENNReal.ofReal_sum_of_nonneg fun _ _ => by rw [sub_zero]; positivity]
    simp [← mul_assoc, w, mul_div_cancel₀ _ p.ne']
  have rk n : Rk (J n) (J (n + 1)) = 1 := by simpa [top, ENNReal.add_right_inj] using Rk.add_of_le le_top (anti n)
  have large s : ∃ N, tail N ≤ vecs ((T.order s).colon (C e)) := by
    obtain ⟨f, N, -, h, d⟩ := T.exists_order_eq s
    exact ⟨N, fun φ t => h ▸ mem_img.2 (d.trans (PowerSeries.X_pow_dvd_iff.2 fun l q => by simp [serMap, mem_tail.1 t l q]))⟩
  have lat n : IsLat (Const F) (_ ⧸ J n) := by
    obtain ⟨f, N, -, h, d⟩ := T.exists_order_eq (n / r)
    obtain ⟨_, -, -, D⟩ := exists_division d apart_unit
    have : IsLat (Const F) ((ℕ → Const F) ⧸ vecs (T.order (n / r))) := by rw [← h]; exact isLat_vecs D.1
    have s : Saturated (vecs (T.order (n / r))) := saturated_of_isLat
    have := finite_of_tail (large (n / r)).choose_spec
    have := Saturated.isLat (Y := vecs ((T.order (n / r)).colon (C e)))
      (by convert s.comap (toeplitzHom (C e)).lin; ext; simp)
    exact isLat_pi (vecs ((T.order (n / r)).colon (C e)))
  choose u step using fun n => exists_step (anti n) (rk n).le
  obtain ⟨S, rfl, -, h⟩ := exists_split (J := J) (u := fun n i l => e * u n i l) (e := e) (by ext; simp [mem, T.order_of_nonpos])
    (fun n => by
      have : (J (n + 1)).mkQ (fun i l => e * u n i l) = (J (n + 1)).mkQ (u n) := (Submodule.Quotient.eq _).2 <| mem.2 fun j => by
        convert zero_mem (T.order _); ext l : 1; simp [mul_sub, ← mul_assoc, i]
      rw [← step n, sup_comm, sup_comm _ (J _), ← Submodule.comap_map_mkQ, ← Submodule.comap_map_mkQ]
      simp only [Submodule.map_span, image_singleton, this])
    rk (fun n => (large _).imp fun N l x t i _ => l (t i))
    (fun N => by
      obtain ⟨M, q, h⟩ := T.exists_cofinal
      obtain ⟨b, w, a⟩ := exists_within_apart (E := F) (lt_add_one (M * N)) T.frame
      have z := w.mono (r := 0) (by positivity) le_rfl
      lift b to 𝒪 F using z.le
      rw [𝒪.coe_apart_iff] at a
      filter_upwards [(tendsto_natCast_atTop_atTop.atTop_div_const p).eventually_ge_atTop (M * N + 1)] with n l x t i
      simpa using PowerSeries.X_pow_dvd_iff.1 (((h b N a).1 w.le).trans (mem_img.1 (T.order_le_img a (z.mono le_rfl l) (mem.1 t i)))))
    (by simp [← mul_assoc, i])
  exact ⟨m, S, a, w, fun n => by ext; simp [← h, mem, S.e_mul, S.mem_pull]⟩

theorem commute_C {R : Type} [NRing R] (c : Const F →ᵣ R) {e} {f : (Const F)⟦X⟧} (h : f ⫫ e) : Commute (C (c e)) (c.series f) :=
  (c.series.apart (Series.C_apart₁ (c.apart h.symm)).symm).symm.comm

theorem exists_space {κ : Const F →ᵣ Const F'} (o : Bijective κ) {y : Point ((𝒪.ofConst F').comp κ)} (b : Bijective y.hom) (p : 0 < r)
    (d : y.depth = .ofReal r) {S : Split (Const F) m} (a : S.e ⫫ T.frame) (w : m * ‖S.e‖ = r) (t : ∀ n : ℕ, S.pull (T.order (n / r)) = tail n)
    (L : Lies (range (T.frames 0)) S) (ea : ∀ {b}, b ⫫ T.frames 0 → T.act b ⫫ S.e) :
    ∃ U : Space F', U.sites = T.frames 0 ∧ ∀ b, b ⫫ T.frames 0 → U.row (y b) = (S.map κ.toRingHom).conj (κ.series (T.act b)) := by
  obtain ⟨x, xy, yx⟩ := bijective_iff_has_inverse.1 b
  have ap {a} : y a ⫫ T.frames 0 ↔ a ⫫ T.frames 0 := NHom.apart_iff b.1
  let S' := S.map κ.toRingHom
  let M b := S'.conj (κ.series (T.act b))
  let O s := S'.pull ((T.order (s / r)).push κ.series)
  have β {b} (h : b ⫫ T.frames 0) i φ : ser (S'.β i (M b φ)) = _ := S'.β_conj (commute_C κ (ea h)) i φ
  have nat (n : ℕ) : ∀ φ, φ ∈ O n ↔ φ ∈ tail n := o.2.comp_left.forall.2 fun φ => (S.comp_mem_pull κ.toRingHom).trans <|
    ((forall_congr' fun _ => apply_mem_push (series_bijective o)).trans S.mem_pull.symm).trans (by simp [t, mem_tail, map_eq_zero_iff κ o.1])
  have pres {b} (h : b ⫫ T.frames 0) s φ (k : φ ∈ O s) : M b φ ∈ O s := S'.mem_pull.2 fun i => by
    obtain ⟨f, m, e⟩ := (mem_push_iff (series_bijective o).2).1 (S'.mem_pull.1 k i)
    rw [β h, ← e, ← map_mul]
    exact RIdeal.mem_push _ (by simpa using T.act_mul_mem_order (s := 0) (apart_of_frames h) b.v_nonneg m)
  have tri {b} (h : b ⫫ T.frames 0) m n (l : m < n) : (M b).entry m n = 0 := mem_tail.1 ((nat ..).1 (pres h _ _ ((nat ..).2 (unit_mem le_rfl)))) m l
  have low {b} (h : b ⫫ T.frames 0) : lower (M (x (y b))).entry = M b := Row.ext fun m n => by simp +contextual [xy b, entry_lower, tri h]
  have const {b} (h : b ⫫ T.frames 0) φ : M (𝒪.ofConst F b) φ = κ b • φ := S'.eq_of fun i => by
    rw [β (NHom.apart _ h), T.const (apart_of_frames h), Row.apply_const_mul]
    · ext n : 1; simp
    · exact fun m n => by simpa [S'] using (Row.entry_apart (Split.β_apart (L.of_frame h).symm)).comm.map κ
  have fix {g : 𝔖} (e : g • T.frames 0 = T.frames 0) : g • S' = S' ∧ ∀ s ∈ range T.frame, g s = s :=
    ⟨by rw [Split.smul_map, L.fixed (forall_mem_range.2 (Frame.smul_eq_iff.1 e))],
      forall_mem_range.2 (Frame.smul_eq_iff.1 (by rw [← T.frames_zero_fst, Frame.smul_fst, e]))⟩
  refine ⟨⟨T.frames 0, fun a => (M (x a)).entry, ?_, ?_, ?_, ?_, ?_, O, fun _ _ l => S'.pull_mono (RIdeal.push_mono _ (T.order_anti (by gcongr))), nat,
    fun {s} _ => ?_, fun {g} e s φ h => ?_, ?_, ?_⟩, rfl, fun _ => low⟩
  all_goals try simp only [b.2.forall, ap, ← lower_apply]
  · exact fun b h => by rw [xy]; exact tri h
  · intro a b _ _; rw [← map_add, xy, xy, xy]; funext m n; simp [M, Split.conj, Row.entry, Finset.sum_add_distrib]
  · intro a b h k φ; rw [← map_mul, low h, low k, low (mul_apart h k)]
    exact S'.eq_of fun i => by rw [β (mul_apart h k), β h, β k, map_mul, map_mul, mul_assoc]
  · intro a h φ m
    obtain ⟨a, rfl⟩ := o.2 a
    rw [NHom.apart_iff o.1] at h
    rw [← NHom.comp_apply, ← y.const, low (NHom.apart _ h), const h]; rfl
  · intro b g _ e; funext m n
    rw [← map_smul, xy, xy, Pi.smul_apply, Pi.smul_apply, ← Row.entry_smul, show g • M b = (g • S').conj (g • κ.series (T.act b)) from S'.map_conj ..,
      (fix e).1, ← map_smul, ← Act.smul_eq_iff.1 (T.lies.fixed (fix e).2)]
  · obtain ⟨f, N, -, h, d⟩ := T.exists_order_eq (s / r)
    obtain ⟨_, -, -, D⟩ := exists_division (ξ := κ.series f) (m := N) (by simpa using map_dvd κ.series d) apart_unit
    exact S'.isLat (by rw [← h, RIdeal.push_img]; exact D.1) (order_stab T κ _ a)
  · have := (S'.smul_pull (g := g)).le (smul_mem_smul_set h)
    obtain ⟨f, N, -, k, -⟩ := T.exists_order_eq (s / r)
    rwa [(fix e).1, ← k, RIdeal.push_img, RIdeal.copy_img, ← map_smul, ← RIdeal.push_img, ← RIdeal.copy_img, k, T.lies_order.fixed (fix e).2] at this
  · exact fun b h => by rw [low h]; exact pres h
  · intro b s h q
    obtain ⟨z, f, l⟩ := (a.symm.prod (ea h)).exists_frame
    rw [low h, S'.range_eq (commute_C κ (ea h)) (β h), Submodule.span_eq, ← S'.pull_sup (order_stab T κ _ a) (commute_C κ (ea h)).mem_stab,
      S.gauge_eq κ _ f.symm fun e k => have k := apart_prod.1 (l.of_frame k); RIdeal.mem_stab_sup (order_stab T κ _ k.1) (commute_C κ k.2.symm).mem_stab,
      w, y.hom.lenTo_depth d p, ENNReal.ofReal_mul p.le, ← T.rk_order_sup (apart_of_frames h) (by positivity), SRk, ← rk_push o]
    simp

theorem exists_chart {κ : Const F →ᵣ Const F'} (o : Bijective κ) {y : Point ((𝒪.ofConst F').comp κ)} (b : Bijective y.hom) (p : 0 < r)
    (d : y.depth = .ofReal r) : ∃ (U : Space F') (Γ : Chart T U y), U.sites = T.frames 0 ∧ Γ.weight = .ofReal r := by
  obtain ⟨m, S, a, w, t, L⟩ : ∃ (m : ℕ) (S : Split (Const F) m),
      S.e ⫫ T.frame ∧ m * ‖S.e‖ = r ∧ (∀ n : ℕ, S.pull (T.order (n / r)) = tail n) ∧ Lies (range (T.frames 0)) S := by
    obtain ⟨m, S, a, w, t⟩ := exists_complements T p
    obtain ⟨g, e, l⟩ := exists_copy_on (T.frames 0) S
    rw [T.frames_zero_fst] at e
    refine ⟨m, g • S, e ▸ a.smul g, by simpa, fun n => SetLike.coe_injective ?_, l⟩
    rw [← T.lies_order.fixed (forall_mem_range.2 (Frame.smul_eq_iff.1 e)), ← S.smul_pull, t]
    ext; simp [mem_smul_set_iff_inv_smul_mem, mem_tail, smul_eq_zero_iff_eq]
  have ea {b} (h : b ⫫ T.frames 0) : T.act b ⫫ S.e :=
    Act.apply_apart (T.act_apart a.symm) ((L.of_frame h).symm.of fun _ e => by rw [← Split.smul_e, e]).symm
  obtain ⟨U, s, e⟩ := exists_space T o b p d a w t L ea
  refine ⟨U, ⟨m, S, a, L, s ▸ U.sites.lies, fun {b} h => U.on_const (a := κ b) (κ.apart h), fun {b} h i φ => ?_⟩, s, congrArg ENNReal.ofReal w⟩
  have k : (S.map κ.toRingHom).conj (κ.series (T.act b)) = Row.map κ.toRingHom (S.conj (T.act b)) := (S.map_conj κ.toRingHom _).symm
  rw [U.on_eq, e _ h, k, Row.map_map, show (𝒪.ofConst F').toRingHom.comp κ.toRingHom = ((𝒪.ofConst F').comp κ).toRingHom from rfl, S.map_conj,
    ← NHom.series_apply₁, T.actOver_apply]
  generalize (𝒪.ofConst F').comp κ = c
  exact (S.map c.toRingHom).β_conj (commute_C c (ea h)) i φ

end QuaternionForms.DiscComparison
