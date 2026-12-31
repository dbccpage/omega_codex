import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.Triangle.Binomial
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Cover.Triangle.Sylvester
import Gln.GaussianModel.QuaternionForms.GlobalCurve.PolynomialRules.Entire

noncomputable section
namespace QuaternionForms.Global.Export
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers MulOpposite Filter Triangle
open GaussianFoundations.Places (val)
open GaussianFoundations.Rules (comass)
variable {Λ : Lin} [World Λ] {Θ : Theta Λ} {Z : GaussianFoundations.Flow} {N : Integers.Cover Θ Z} {L : Type} [CField L] {φ : OpsIn L Λ}
  {α : Translations L Z} {A β : Profile Z} {k : ℕ} {ε : ℝ} (M : Model N)

namespace Triangle

@[simp] theorem mem_evecs_top {ι : Type} [Finite ι] {x : ι → Entire L} : x ∈ evecs φ ⊤ := fun _ => Lin.Sub.mem_top

theorem corank_le (a : M.Mild A) (b : M.Mild β) (p : 0 < β.mass) (e : A.mass + β.mass = 1) (q : 0 < k) (v) :
    k ≤ rk (val v (diag M.curve k 1 M.swap β) ⊔ val v (outer M.curve k 1 M.swap A)) + (comass β + M.curve.square.E β) := by
  obtain ⟨J⟩ := nonempty_packed (far M) q one_pos
  have w := J.width_H.trans Nat.cast_one
  have h := J.excess_value₂ (both_diag (P := β)) (both_outer (P := A)) v
  have d := J.disjoint
  rw [J.diag b, J.outer, exc_val_eq_rk_of_mass_add_eq_width d a b.1 (by rwa [mass_coe]) (by rwa [mass_coe, mass_coe, w]), Nat.cast_one, mul_one, ← J.width_F,
    J.F.rk_Γ _ ⟨J.H.reg_K _, On.compl (J.H.on_K _) d.symm⟩, J.width_F, exc] at h
  have r : rk (val v (outer M.curve k 1 M.swap A)) = k * β.mass := by
    rw [Spec.rk_eq, outer, rk_right, Emb.rk_eq, M.curve.rk_K a.profile, ← A.mass_eq]; simp [← e]
  have m : max (1 - β.mass) 0 = 1 - β.mass := by simp [← e]
  have h₁ := le_h0 (Cross.isSubbundlePair_bot₂ (J.H.bundle_kernel_of_finite b)) (J.H.bundle_kernel_of_finite b) bot_le le_rfl k
  have h₂ := (J.H.bundle_kernel_inf_truncation b le_rfl).2
  have h₃ := J.H.rk_K b.profile
  rw [J.H.T_width, inf_top_eq] at h₂
  rw [w, one_mul, mass_coe, m] at h₂ h₃
  rw [ht_bot, rk_bot, h₃] at h₁
  linarith [mul_nonneg p.le (GaussianFoundations.Rules.comass_nonneg b.profile)]

theorem mild_sharp (b : M.Mild β) (τ : Z) :
    M.Mild (β.sharp τ) ∧ comass (β.sharp τ) = comass β ∧ M.curve.square.E (β.sharp τ) = expo τ * M.curve.square.E β := by
  have e : ⇑(β.sharp τ) = Z.adj (Z.shift τ (Z.adj β)) := by ext; simp [Flow.adj, Flow.shift, discExp_flow_eq_exp]; field_simp [(Z.exp_pos _).ne']
  have h := b.adj.shift τ
  rw [Model.Mild, e, GaussianFoundations.Rules.Square.E_adj h.1.1, h.2, GaussianFoundations.Rules.Square.E_adj b.1]
  exact ⟨h.1.adj, by simp, rfl⟩

theorem exists_profiles (P : Profile Z) (h : 0 < ε) : ∃ (β A : Profile Z) (n : ℕ), M.Mild β ∧ M.Mild A ∧ β.FitsInside P A ∧ n * β.mass = 1 ∧
    A.mass + β.mass = 1 ∧ β.mass * (P.mass + ε) ≤ 1 ∧ comass β + M.curve.square.E β ≤ β.mass * (P.mass + ε) := by
  have q : 0 < ε / 4 := by positivity
  have P0 := P.mass_nonneg
  obtain ⟨γ, g, g'⟩ := ((Profile.tendsto_mass_thin (1 : Z)).eventually_mem (Ioo_mem_nhdsGT q)).exists
  obtain ⟨A, a, l, r⟩ := exists_mild_ge M (P + γ) q
  have pos : 0 < A.mass := lt_of_lt_of_le (by simp; positivity) (Profile.mass_mono l.le)
  obtain ⟨⟨V, η⟩, ⟨nhd, η0⟩, fits⟩ := (Profile.hasBasis_thin 1).eventually_iff.1 (l.mono (P' := P) (le_add_of_nonneg_right γ.zero_le) le_rfl).thin_left
  obtain ⟨ρ, ρ0, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 nhd
  let C := M.curve.square
  obtain ⟨β, ⟨n, e⟩, d, d₁, d₂, m, m'⟩ := ((C.frequently_thin pos).and_eventually ((C.eventually_diagonal q).and <| (C.eventually_diagonal ρ0).and <|
    (C.eventually_diagonal (half_pos η0)).and <| (C.eventually_mass_le q).and (C.eventually_mass_le (ε := A.mass / (P.mass + ε)) (by positivity)))).exists
  obtain ⟨β, rfl⟩ : ∃ γ : Profile Z, γ = β := ⟨⟨β, d.continuous, d.fin.1.1, d.fin.1.4⟩, rfl⟩
  have b0 := d.mass_pos; have small := d.E_le
  rw [mass_coe] at e m m' b0 small
  obtain ⟨τ, t⟩ : ∃ τ : Z, expo τ = (A.mass + β.mass)⁻¹ := ⟨Z.real (.log (A.mass + β.mass)⁻¹), by rw [expo, pos_flow, Z.pos_real, Real.exp_log (by positivity)]⟩
  obtain ⟨b, c, E⟩ := mild_sharp M d.fin τ
  refine ⟨β.sharp τ, A.sharp τ, n + 1, b, (mild_sharp M a τ).1, (fits ⟨Profile.mass_pos.1 b0,
    (closure_minimal (fun _ => d₁.1.near) Metric.isClosed_closedBall).trans sub, fun σ => (d₂.1.le σ).trans_lt (half_lt_self η0)⟩).sharp τ, ?_⟩
  rw [le_div_iff₀ (by positivity)] at m'; rw [Profile.mass_add] at r
  simp only [c, E, Profile.mass_sharp, t, d.comass, mass_coe]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp
  · push_cast; linarith
  · linarith
  · nlinarith

end Triangle

namespace Model
variable [Large Λ] (p : φ.PresentsCover N α)

theorem rules_wide (P : Profile Z) (h : 0 < ε) : ∃ w, ∀ w', Nearly ε (width (Entire L) w') (width _ w ⊔ entPart ((M.kernels p).K P)) := by
  obtain ⟨Q, m, l, -⟩ := exists_mild_ge M P one_pos
  obtain ⟨w, b⟩ := M.curve.bounded_width Unit Empty Q.compact (M.curve.pureOn_graph m.profile (subset_tsupport _)) (lt_min h one_pos)
  obtain ⟨y, b⟩ := b.exists
  refine ⟨w, fun w' => ?_⟩
  have le := w.le_add_right w'
  refine nearly_map (M.nearly p (X' := .map (.widen le) ⊤) (X := .map (.widen le) ⊤) ⟨.map (.widen le) ⊤, by simp⟩ (M.rel_K _ Q) (Class.map _ (Class.top _))
    (m.good _).tame N.field.top le_top (min_le_right ε 1) fun v => ?_) (min_le_left ..) (pad _) (fun u m => ?_) (sup_le (fun x m => ?_) fun x m => ?_)
  · have b := b 1 1 v (w + w')
    rw [← M.curve.σ.T_nat, Fibres.corank] at *
    rw [rk_top, ← sub_le_iff_le_add']
    rwa [show (Lin.Sub.inter _ ⊓ Lin.Sub.inter _ : M.Λ'.Sub _) = M.curve.K (w + w') Q from Lin.Sub.ext fun _ => ?_] at b
    simp [← Curve.K.eq_1]
  · simpa using exists_pad (k := w + w') (mem_width.2 fun n l => mem_width.1 m n (by omega))
  · refine Submodule.mem_sup_left (mem_width.2 fun n l => dite_eq_right_iff.2 fun k => CSubring.Ty.ext (ext_apply φ fun t => ?_))
    obtain ⟨_, -, e⟩ := Lin.Sub.mem_map.1 (m t)
    simpa [l.not_gt] using (congrFun e ⟨n, k⟩).symm
  · exact Submodule.mem_sup_right ((pad_mem_K p).2 fun t => M.K_anti _ l.le (m t))

theorem rules_sylvester (P : Profile Z) (h : 0 < ε) : ∃ (β P' : Profile Z) (w n : ℕ) (u : Poly (Entire L)) (q : Const L),
    β.FitsInside P P' ∧ n * β.mass = 1 ∧ 0 < w ∧ ‖q‖ ≤ β.mass ∧ u ∈ (M.kernels p).lat P' w ∧ (u, q) ⫫ M.frame ∧
      ∀ w', Nearly (β.mass * (P.mass + ε)) (box (width _ w) (width _ w'))
        (entSpan ((M.kernels p).D β w) ⊔ box (.span _ {op ((entire L).ofConst q) • u}) ⊤) := by
  obtain ⟨β, A, n, b, a, fits, e, one, small, le⟩ := exists_profiles M P h
  have tame := ((a.good 1).copy M.swap).tame
  obtain ⟨π, off, col, fix⟩ := M.exists_basis p tame (Set.countable_range M.frame) (M.off_K 1 A)
  have rank : ‖(π 0 0 : L)‖ ≤ β.mass := by
    have : (φ (π 0 0)).range ≤ (perm M.swap (M.K 1 A)).map (.pull 0) := fun u m =>
      let ⟨t, e⟩ := Op.mem_range.1 m; Lin.Sub.mem_map.2 ⟨_, col 0 t, by simp [funext_iff, e]⟩
    grw [← φ.rank_map, ← Op.rk_range, this, rk_map_le, Emb.rk_eq, M.rk_K]; simp [← one]
  obtain ⟨q, x, y, r, f, o⟩ := (small_entire (π 0 0)).exists_apart (apart_frame_iff.2 (off 0 0).2)
  have o' := apart_frame_iff.2 (off 0 0).2
  refine ⟨β, A, 1, n, pad 1 (op x • (π · 0)), q, fits, e, one_pos, r.trans rank, (pad_mem_lat p).2 (Submodule.smul_mem _ _ (col 0)), ?_, fun k => ?_⟩
  · refine (prod_apart.2 ⟨o', o⟩).of fun g k => ?_
    simp only [Prod.smul_mk, Prod.mk.injEq] at k ⊢
    exact ⟨Finsupp.ext fun n => by cases n <;> simp [pad_apply, k], k.2.1⟩
  refine nearly_map (M.nearly p (b.rel_D (k + 1) 1) (rel_outer M _ 1 A) (M.good_neutral (neutral_D b ..)).tame (Class.right _ tame) N.field.top le_top small
    fun v => ?_) le_rfl (pad₂ _ 1) (fun d m => ?_) (sup_le (fun _ m => Submodule.mem_sup_left (pad₂_mem_entSpan p b m)) fun u m => ?_)
  · grw [← le]
    exact le_trans (by simp) (corank_le M a b (pos_of_mul_pos_right (e ▸ one_pos) n.cast_nonneg) one k.succ_pos v)
  · simpa using exists_pad₂ (k := k + 1) (fun _ => row_zero m le_rfl) fun n => mem_width.2 fun i l => mem_width.1 ((mem_box.1 m).2 n) i (by omega)
  · refine Submodule.mem_sup_right (pad₂_mem_box.2 ⟨fun i => Submodule.mem_span_singleton.2 ⟨op (y * u (i, 0)), ?_⟩, by simp⟩)
    have : π 0 0 * u (i, 0) = u (i, 0) := CSubring.Ty.ext (ext_apply φ fun t => by simpa using fix _ (Lin.Sub.mem_right.1 (m t) i) 0)
    rw [← map_smul, ← map_smul]; congr 1; ext1 j
    rw [j.eq_zero]; conv_rhs => rw [← this, ← this]; arg 2; rw [f]
    simp [mul_assoc]

end Model
end QuaternionForms.Global.Export
