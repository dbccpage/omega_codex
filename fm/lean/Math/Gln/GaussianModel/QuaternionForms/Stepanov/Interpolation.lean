import Gln.GaussianModel.QuaternionForms.Stepanov.BoundedPolynomials

noncomputable section
namespace QuaternionForms.Stepanov
open GaussianFoundations.Laurent Set Function MeasureTheory Topology Filter Ram
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {F E D ι : Type} [VField F] [VComplete F] [VField E] [VComplete E] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [Scaled.Discrete D]
  [Fintype ι] {S : Scaling F D} {Δ : Disc S} {r w δ k m h : ℝ} {P C : Profile D} {l : 𝒪 F} {B B' B'' : ι → Profile D} {θ : D}

theorem Gauss.exists_side (g : Gauss (flag Δ) w r δ l) (o : w ≤ 1) (pr : 0 ≤ r) (p : 0 < δ) (m : k ∈ Icc 0 w) (b : ∀ i, B i ≤ unit D) :
    ∃ (e : ι → 𝒪 F) (z : 𝒪 F) (c : F), (∀ i, jet Δ (B i) * l * (1 - e i) = 0 ∧ (w * r : ℝ) ≤ v (e i * z * (1 - jet Δ (B i)) : 𝒪 F).val) ∧
      jet Δ (w • unit D) * z = z ∧ c * z = jet Δ (k • unit D) ∧ (-(k * r + 2 * δ) : ℝ) ≤ v c := by
  have pw := m.1.trans m.2
  obtain ⟨τ, t, a⟩ := exists_within_apart F (show w * r + δ < w * r + 2 * δ by linarith) (Δ.frames 0)
  lift τ to 𝒪 F using le_v_of_le t.le (r := 0) (by positivity)
  have a (P) : Commute τ (jet Δ P) := ((lies_jet Δ P).of_frame (𝒪.coe_apart_iff.1 a)).comm
  obtain ⟨μ, u⟩ := 𝒪.coe_divides.1 (g.within.divides t.le)
  choose x q _ _ n using fun i => exists_quasi_int (jet Δ (B i) * l : F)
  refine ⟨fun i => .mk _ (n i), jet Δ (w • unit D) * μ, Ring.inverse (τ : F) * (jet Δ (k • unit D) * l), fun i => ⟨𝒪.ext ?_, ?_⟩,
    by rw [← mul_assoc, jet_idem Δ (mass_smul_le o)], ?_, le_v_mul_of_le (s' := (w - k) * r) t.inv ?_ (by linarith)⟩
  · simpa [mul_sub, sub_eq_zero, mul_assoc] using (q i).symm
  · have z : .mk _ (n i) * μ * (1 - jet Δ (B i)) = 0 := 𝒪.ext <| by
      have : jet Δ (B i) * (l * μ) * (1 - jet Δ (B i)) = 0 := by rw [← u, ← (a _).eq, mul_assoc, mul_one_sub, jet_idem Δ (mass_le_one (b i))]; simp
      simpa [mul_assoc] using congr(x i * 𝒪.val $this)
    rw [show jet Δ (w • unit D) * μ = μ - flag Δ w * τ by rw [u, ← mul_assoc, g.left]; simp [sub_mul], mul_sub _ μ, sub_mul, z, zero_sub, 𝒪.coe_neg, v_neg, ← mul_assoc]
    exact ((le_v_of_le t.le (by linarith)).trans (v_le_mul_left (𝒪.v_nonneg _) _)).trans (v_le_mul_right (𝒪.v_nonneg _) _)
  · have : jet Δ (k • unit D) * l * (jet Δ (w • unit D) * μ) = τ * jet Δ (k • unit D) := by
      rw [Commute.mul_mul_mul_comm g.commute.symm, jet_mul Δ (mass_smul_le o) (Profile.smul_mono m.2 le_rfl), ← u, (a _).eq]
    rw [mul_assoc, Ring.inverse_mul_eq_iff_eq_mul _ _ _ t.unit]; exact congrArg 𝒪.val this
  · refine g.le_v (y := .id _) (t := 1) (by simp) zero_le_one fun j i => ?_
    obtain u | u := le_total j k
    · exact le_v_of_le (jet Δ (k • unit D) * flag Δ j).v_nonneg (by nlinarith)
    · simp [mul_sub, ← 𝒪.coe_mul, jet_mul Δ (mass_smul_le (i.2.trans o)) (Profile.smul_mono u le_rfl)]

theorem spread_bound (plain : Δ.Plain) (t : 1 ≤ expo θ) {u} (i : IsPot univ u) (c : Continuous u) (k : tsupport C ⊆ inertia D) {s : ℝ} {a : ℝ≥0∞} (o : C.mass < s)
    (H : ∀ q ∈ (Vars.tensor _).space (.ground F), (Vars.tensor _).t q = 1 → pot Δ (.tensor _) C (.id F) q = .ofReal s → a ≤ u q) :
    a * .ofReal C.mass ≤ .ofReal s * u ((Vars.tensor _).point (.ground F) (S.move θ (.id F))) := by
  let V := Vars.tensor (𝒪.ofConst F)
  have d' : (Point.id F).depth = 1 := by simp [Point.depth]
  have d := (depthAt_ground _).trans d'
  have z := d.trans_ne one_ne_zero
  have h : Whole Δ 1 := ⟨le_rfl, plain⟩
  have ps := C.mass_nonneg.trans_lt o
  have m := hasMass_cap Δ (V := V) (P := C) z ps
  have n := hasMass_cap Δ (V := V) (P := unit D) z one_pos
  have e (q) (m : q ∈ V.space (.ground F)) (l : pot Δ V (unit D) (.id F) q ≤ 1) : pot Δ V C (.id F) q = .ofReal C.mass * pot Δ V (unit D) (.id F) q := by
    simp only [Δ.greenAt_eq_green_map, G_unit] at l ⊢; exact h.G_eq k ((depthAt_of_mem_space m).trans d) (by simpa)
  grw [← h.lintegral_le_of_le (V := V) d (i.mono (subset_univ _)) (le_trans (by simpa [d']) ((min_depth_le Δ _ _).trans_eq (G_unit Δ).symm)) (by simp [d']) t c]
  rw [← smul_eq_mul (ENNReal.ofReal s), ← lintegral_smul_measure, ← zeros_mul Δ n, ← Δ.zeros_univ m, ← lintegral_const]
  refine (lintegral_mono_ae ((ae_cap Δ ps).mono fun q m => H q m.1 (depthAt_eq_one Δ ((depthAt_of_mem_space m.1).trans d) (lt_of_not_ge fun l => ?_)) m.2)).trans
    (Δ.lintegral_zeros_mono m (n.const_mul ps.le) (fun q m => ?_) (i.mono (subset_univ _)))
  · exact o.not_ge (by simpa using (m.2.symm.trans (e q m.1 l)).trans_le (mul_le_of_le_one_right' l))
  obtain l | l := le_total (pot Δ V (unit D) (.id F) q) 1
  · grw [cap, min_le_left, e q m l, o.le]; simp [cap, l]
  · simp [cap, l]

theorem exists_interpolation (H : Whole Δ r) (t : 1 ≤ expo θ) (b : ∀ i, B i ≤ unit D) (b' : ∀ i, B' i ≤ unit D) (b'' : ∀ i, B'' i ≤ unit D)
    (f : ∀ i, (B i).Fits (B'' i).adj P) (f' : ∀ i, (B' i).Fits C (B'' i)) (sC : tsupport C ⊆ inertia D) (pm : 0 < m) (mP : P.mass + 4 * m ≤ w) (o : w ≤ 1)
    (mC : C.mass < w) (ph : 0 < h) (mh : h * w ^ 3 < m ^ 3 * C.mass) : ∃ κ > 0, ∀ δ ∈ Ioc 0 (m / 8), ∀ l, Gauss (flag Δ) w r δ l →
      ∃ (g : 𝔖) (Y : 𝒪 F) (e e' : ι → 𝒪 F), g • (l, Δ.frames 0) ⫫ (l, Δ.frames 0, e) ∧
        κ ≤ rks 0 (jet Δ (w • unit D) * S.int θ (g • jet Δ (w • unit D)) * Y : 𝒪 F).val ∧
          ∀ i, jet Δ (B i) * l * (1 - e i) = 0 ∧ jet Δ (B' i) * l * (1 - e' i) = 0 ∧
            h ≤ v (e i * S.int θ (g • e' i) * (jet Δ (w • unit D) * S.int θ (g • jet Δ (w • unit D)) * Y) : 𝒪 F).val := by
  have pr := H.pos; have r1 := H.one; have pP := P.mass_nonneg
  have pw : 0 < w := by linarith
  refine ⟨(m ^ 3 * C.mass - h * w ^ 3) / (w * (m * r)), div_pos (sub_pos.2 mh) (by positivity), fun δ ⟨pδ, mδ⟩ l G => ?_⟩
  obtain ⟨e, z, c, he, pz, cz, vc⟩ := G.exists_side (k := w - 3 * m) o pr.le pδ ⟨by linarith, by linarith⟩ b
  obtain ⟨e', z', c', he', pz', cz', vc'⟩ := G.exists_side (k := m) o pr.le pδ ⟨pm.le, by linarith⟩ b'
  obtain ⟨g, a⟩ := exists_apart_copy (l, Δ.frames 0, e', z') (l, Δ.frames 0, e, z)
  have fr : Δ.frames 0 ⫫ g • Δ.frames 0 := by simp only [Prod.smul_mk] at a; apart!
  have az (P) : jet Δ P ⫫ g • z' := ((lies_jet Δ P).of_frame (by simp only [Prod.smul_mk] at a; apart!)).symm
  have ae (P i) : jet Δ P ⫫ g • e' i := (((lies_jet Δ P).of_frame (x := g • e') (by simp only [Prod.smul_mk] at a; apart!)).apply i).symm
  have ap : g • jet Δ (w • unit D) ⫫ z := by
    simpa using ((lies_jet Δ (w • unit D)).of_frame (x := g⁻¹ • z) (smul_apart_smul (g := g).1 (by simp only [Prod.smul_mk, smul_inv_smul] at a ⊢; apart!))).symm.smul g
  set p := jet Δ (w • unit D)
  obtain ⟨d, zd, rd⟩ := exists_diagonal Δ (P := P) (by linarith) mass_unit.le (Profile.smul_le_self (c := w - 3 * m) (by linarith) (unit D))
    (Profile.smul_le_self (c := m) (by linarith) _) fr
  let V := Vars.tensor (𝒪.ofConst F)
  have sep {a b : 𝒪 F} (h : a ⫫ b) : V.var () a ⫫ V.alg b := (V.var ()).hom.apart (V.alg.apart h.symm).symm
  let T : Option ι → Vars.Ext (𝒪.ofConst F) := fun i => i.elim (1 - V.alg p * V.var () (g • p)) fun i => V.alg (e i) * V.var () (g • e' i)
  let π := V.lift (.id _) (fun _ => S.move θ (.id F)) fun _ => NHom.id_apply
  obtain ⟨x, col⟩ := exists_column .univ fun i => (π (T i) : F)
  let Φ := ∑ i, V.alg (𝒪.ofConst F (x i)) * T i
  have u := spread_bound H.plain t (IsContinuousPotential.lenTo (m * r) Φ).isPot (ENNReal.continuous_ofReal.comp' (by fun_prop)) sC
    (s := w * r) (a := .ofReal (m * r * m ^ 2)) (by nlinarith) fun q mq tq gq => by
    have dq := (depthAt_of_mem_space (a := .id F) mq).trans (show _ = 1 by simp [Point.depth])
    obtain ⟨φ, eφ⟩ := NHom.exists_vHom _ dq
    obtain ⟨ψ, eψ⟩ := NHom.exists_vHom _ tq
    have eφ (a : 𝒪 F) : (q.hom (V.alg a)).val = φ a := congr(($eφ a).val).symm
    have eψ (a : 𝒪 F) : (q.hom (V.var () a)).val = ψ a := congr(($eψ a).val).symm
    let Z := V.alg z * V.var () (g • z') * V.alg d
    have big : m ^ 2 ≤ rks ((w - 2 * m) * r + 4 * δ) (q Z) := by
      have k : ψ (g • c') * φ c * q Z = q (V.alg (jet Δ ((w - 3 * m) • unit D)) * V.var () (g • jet Δ (m • unit D)) * V.alg d) := by
        have := az ((w - 3 * m) • unit D)
        have := ((lies_jet Δ ((w - 3 * m) • unit D)).of_frame (by
          simpa using ((lies_jet Δ (m • unit D)).of_frame (by simpa using fr.smul g⁻¹ : g⁻¹ • Δ.frames 0 ⫫ _)).symm.smul g) : g • jet Δ (m • unit D) ⫫ _)
        simp only [Z, map_mul, 𝒪.coe_mul, eφ, eψ, ← mul_assoc]; congr 1
        rw [mul_assoc (ψ _), ← map_mul, cz, (Apart.comm (by apart)).right_comm, ← map_mul, 𝒪.coe_smul, ← smul_mul', cz', ← 𝒪.coe_smul]
        exact Apart.comm (by apart)
      have red (a) : red (q.hom (V.var () a)) = red (q.hom (V.alg a)) := by
        have n : rks 0 (a - 𝒪.ofConst F (Δ.residue.red a) : 𝒪 F).val = 0 := Δ.residue.red_eq_iff.1 rfl
        have x := red_eq_zero.2 ((congrArg _ (eφ _)).trans ((φ.rks_map).trans n))
        have y := red_eq_zero.2 ((congrArg _ (eψ _)).trans ((ψ.rks_map).trans n))
        simp only [map_sub, sub_eq_zero, Point.const, V.alg_const] at x y; rw [x, y]
      have := k ▸ rks_mul_le_of_left (le_v_mul (a := ψ (g • c')) (b := φ c) (s := -(m * r + 2 * δ)) (by rwa [ψ.v_map, v_smul]) (vc.trans (φ.v_map _).ge)) 0 (q Z)
      rw [← rank_red, show QuaternionForms.red _ = QuaternionForms.red (q.hom (V.alg (jet Δ ((w - 3 * m) • unit D) * g • jet Δ (m • unit D) * d))) by simp only [map_mul, red],
        rank_red, eφ, φ.rks_map] at this
      refine le_trans ?_ (rd.trans (this.trans (rks_mono _ (by linarith))))
      rw [sq]; gcongr <;> simp <;> grind
    have small : (w * r : ℝ) ≤ v (q Φ * q Z) := by
      rw [← 𝒪.coe_mul, ← map_mul, Finset.sum_mul, map_sum, ← 𝒪.incl_apply, map_sum]
      refine le_v_sum fun i _ => ?_
      rw [mul_assoc, map_mul]; refine le_trans ?_ (v_le_mul_left (𝒪.v_nonneg _) _)
      cases i with
      | none =>
        have : V.alg p * V.var () (g • p) * Z = Z := by rw [← mul_assoc, (sep ap).comm.mul_mul_mul_comm, ← map_mul, ← map_mul, ← smul_mul', pz, pz']
        simp only [T, Option.elim, one_sub_mul, this, sub_self, map_zero]; exact _root_.le_top.trans (v_eq_top.2 rfl).ge
      | some i =>
        have ez : g • e' i ⫫ z := Apart.apply (x := g • e') (by simp only [Prod.smul_mk] at a; apart!) i
        rw [show T (some i) * Z = V.alg (e i * z) * V.var () (g • e' i * g • z') * V.alg d by
          rw [map_mul, map_mul, (sep ez).symm.comm.mul_mul_mul_comm, mul_assoc]; rfl, map_mul, map_mul]
        refine le_v_jets (j := q.hom (V.alg (jet Δ (B i)))) (j' := q.hom (V.alg (g • jet Δ (B'' i)))) ((he i).2.trans ((φ.v_map _).symm.trans (by simp [eφ])).le) ?_
          ((sep (mul_apart (ae _ i).symm (az _).symm)).symm.comm.map q.hom) (by simp only [← map_mul, zd _ (b i) _ (b'' i) (f i), map_zero])
        have k := covering Δ (x := (V.var ()).map q.hom) (y := (V.old (.id F)).map q.hom) (r := 1 - q.hom (V.alg (jet Δ (B'' i)))) (mass_le_one (b'' i))
          (mass_le_one (b' i)) (f' i) (by simp [mul_sub, ← map_mul, jet_idem Δ (mass_le_one (b'' i))]) (gq.symm.trans (Δ.greenAt_eq_green_map ..)).le
        refine (le_v_add (((he' i).2.trans (ψ.v_map _).ge).trans (v_le_mul_right (1 - q.hom (V.alg (jet Δ (B'' i)))).v_nonneg _))
          (k.trans (v_le_mul_left (ψ.int (e' i * z')).v_nonneg _))).trans ((v_smul g _).symm.trans (congrArg _ ?_)).le
        simp [eφ, eψ, smul_sub]; noncomm_ring
    have := rks_sylvester (m * r) ((w - 2 * m) * r + 4 * δ) (q Φ) (q Z)
    rw [rks_eq_zero_of_le small (by nlinarith)] at this
    exact ENNReal.ofReal_le_ofReal (le_trans (by gcongr; linarith) ((mul_le_lenTo _ _).trans_eq (q.lenTo_hom ..)))
  have hm : h ≤ m := le_of_mul_le_mul_right (mh.le.trans (by rw [pow_succ' m, pow_succ w, mul_assoc]; gcongr; simp; linarith)) (by positivity)
  obtain ⟨Y, vY, rY⟩ := exists_kernel (π Φ : F) ph.le (s := m * r) (by nlinarith)
  rw [show ∑ i, x i * (π (T i) : F) = π Φ by simp only [Φ, ← 𝒪.incl_apply, map_sum, map_mul, π, V.lift_alg]; rfl] at col
  have vT (i) : h ≤ v (π (T i) * Y : F) := by obtain ⟨c, p, e⟩ := col i (by simp); rw [e, mul_assoc]; exact vY.trans (v_le_mul_left p _)
  have eT : (π (T none) : F) = 1 - (p * S.int θ (g • p) : 𝒪 F) := by simp [T, π]
  refine ⟨g, Y, e, e', by simp only [Prod.smul_mk] at a ⊢; apart!, ?_, fun i => ⟨(he i).1, (he' i).1, by
    simpa [T, π, sub_mul, mul_sub] using le_v_sub (vT (some i)) ((vT none).trans (v_le_mul_left (π (T (some i))).v_nonneg _))⟩⟩
  have r₁ := (le_abs_self _).trans (abs_rks_sub_le 0 (Y : F) (p * S.int θ (g • p) * Y : 𝒪 F))
  rw [𝒪.coe_mul, ← one_sub_mul, ← eT, rks_eq_zero_of_le (vT none) ph, ← 𝒪.coe_mul] at r₁
  have r₂ : 1 - rks 0 (π Φ : F) ≤ w ^ 2 := by
    obtain ⟨c, n, e⟩ := col none (by simp)
    have x := rks_add_le 0 (π (T none) : F) (p * S.int θ (g • p) : 𝒪 F)
    have : g • p ⫫ p := (lies_jet Δ _).of_frame (by simpa using ((lies_jet Δ (w • unit D)).of_frame (by simpa using fr.smul g⁻¹ : g⁻¹ • Δ.frames 0 ⫫ _)).symm.smul g)
    have y : ‖(p * S.int θ (g • p) : 𝒪 F).val‖ = w ^ 2 := by rw [𝒪.coe_mul, Apart.rank_mul (by apart)]; simp [p, rank_jet Δ (mass_smul_le o), pw.le, sq]
    rw [eq_sub_iff_add_eq.1 eT, rks_one, ite_eq_left le_rfl, e] at x
    linarith [rks_int_mul_le n 0 (π Φ : F), rks_le_rank 0 (p * S.int θ (g • p) : 𝒪 F).val]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (Pt.lenTo_nonneg ..))] at u
  change _ ≤ _ * lenTo _ (π Φ : F) at u
  rw [div_le_iff₀ (by positivity), ← mul_le_mul_iff_right₀ pr]
  linear_combination u + w * r * (rY + h * r₂ + m * r * r₁)

end QuaternionForms.Stepanov
