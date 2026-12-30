import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.GeneratedSubmodule
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.TwoSidedThickModel
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.Denominators
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.KoszulRegularityIndependence
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.GlobalComparison.Macaulay
import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.TowerRegularity

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Prime.Ends
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)
open Yoneda (mass len)
local notation "I" => ℕ × ℕ × ℕ
local notation "Cv" => Grand.Limit.IsConvex

theorem mass_succ_le {K ι : Type} [OpField K] [Fintype ι] {N : ℕ → Type} [∀ k, AddCommGroup (N k)] [∀ k, Module Kᵐᵒᵖ (N k)] [∀ k, Module.Finite Kᵐᵒᵖ (N k)]
    (f : ι → ∀ k, N k →ₗ[Kᵐᵒᵖ] N (k + 1)) (U : ∀ k, Submodule Kᵐᵒᵖ (N k)) (comm : ∀ i j k v, f i (k + 1) (f j k v) = f j (k + 1) (f i k v))
    (eq : ∀ k, U (k + 1) = ⨆ i, (U k).map (f i k)) (n : ℕ) : (n + 1) * mass (U (n + 1)) ≤ (n + Fintype.card ι) * mass (U n) := by
  let x (i) : Module.End Kᵐᵒᵖ (∀ k, N k) := .pi fun | 0 => 0 | k + 1 => f i k ∘ₗ .proj k
  let Y (k) := (U k).map (.single Kᵐᵒᵖ N k)
  have next (k) : Y (k + 1) = ⨆ i, (Y k).map (x i) := by
    simp only [Y, eq, Submodule.map_iSup, ← Submodule.map_comp]
    refine iSup_congr fun i => congrArg (Submodule.map · _) (LinearMap.ext fun v => funext fun | 0 => by simp [x] | j + 1 => ?_)
    obtain rfl | ne := eq_or_ne j k; exacts [by simp [x], by simp [x, ne]]
  have same (k) : Rk (Y k) ⊥ = Rk (U k) ⊥ := (Rk.map_bot ..).trans (by rw [LinearMap.ker_single])
  have le := Far.Lift.Wider.gauge_succ_le Rk (x := x) (Y := Y) (S := fun _ => ⊥) (fun i j => LinearMap.ext fun v => funext fun | 0 => rfl | 1 => by simp [x] | k + 2 => comm i j k (v k))
    (fun i k => Submodule.map_le_iff_le_comap.1 ((le_iSup (fun i => (Y k).map (x i)) i).trans (next k).ge)) .univ n (fun _ _ => bot_le) fun k => Rk.eq_zero (by simpa using (next k).le)
  rw [same, same] at le
  replace le := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (Yoneda.Rk_finite _ _)) le
  simp only [ENNReal.toReal_mul] at le
  unfold mass; exact_mod_cast le

variable {P : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {U D : P → ℝ}
local notation "𝐡" => Tests.Space.polar H

variable (Y) in
theorem exists_wide_axes (u : Cv U) : ∃ x : Fin (d + 1) → Subring.center Y.flat.Fn, (∀ i, (x i).1 ∈ Y.wideSec U) ∧ ∀ ⦃D⦄, Cv D → ∀ t ∈ Y.wideSec (D + (d + 1) • U),
    ∃ w : _ → Y.flat.Fn, (∀ i, w i ∈ Y.wideSec (D + d • U)) ∧ ∑ i, (x i).1 * w i = t := by
  obtain ⟨x, chart, mem, -⟩ := Y.all.params u
  refine ⟨(steadyCenter <| x ·), (steady_mem <| mem ·), fun D c t m => ?_⟩
  have big := X.isBig_first
  obtain ⟨τ, a, b, f, e⟩ := exists_den big m
  obtain ⟨⟨δ, k⟩, w, p, inv⟩ := And.intro (Eventually.exists f) (a.exists_inv big)
  choose y each sum using fun q => Near.exists_sum_chart (s := b q) chart (Divisors.add_mem c (big.smul (δ.2.1 q)).convex) (Y.sec_le (add_right_comm ..).le (k q))
  refine ⟨fun i => Y.seq (y · i) * w, fun i => ?_, ?_⟩
  · simpa only [add_zero] using mul_mem_wideSec ((NearSection₂.of (D := D + d • U) big δ fun q => Y.sec_le (add_right_comm ..).le (each q i)).mem big
      ((convex P).Convex.add_mem c (nsmul_mem (show U ∈ (convex P).Convex from u) _))) p
  rw [← mul_one t, ← inv, ← mul_assoc, e, show b = ∑ i, (fun _ => (x i).1) * (y · i) from funext fun q => by rw [Finset.sum_apply]; exact (sum q).symm, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_assoc]; rfl

theorem exists_common_left (big : X.IsBig U) (c : Cv D) (s : Finset (Y.wideSec D)) {θ : ℝ} (pos : 0 < θ) : ∃ ρ : I → Y.Ring, (∀ q, ρ q ∈ Y.all.sec (θ • U)) ∧ IsUnit (Y.seq ρ) ∧
    ∀ t ∈ s, ∃ β : I → Y.Ring, (∀ q, β q ∈ Y.all.sec (θ • U + D)) ∧ Y.seq ρ * t = Y.seq β := by
  induction s using Finset.cons_induction generalizing θ with
  | empty => obtain ⟨z, m, i, -⟩ := Free.exists_scalar Y (big.smul pos).convex; exact ⟨fun _ => z, fun _ => m, (Pi.isUnit_iff.2 fun _ => i).map _, by simp⟩
  | cons t s _ ih =>
  have half := big.smul (half_pos pos)
  obtain ⟨ρ, m, unit, each⟩ := ih (half_pos pos)
  obtain ⟨σ, β, x, y, unit', e⟩ := Free.exists_left half.convex half.pos (mul_mem_wideSec ((mem_wideSec half.convex).2 ⟨_, rfl, nearby_sec (.of_forall m)⟩ : Y.seq ρ ∈ _) t.2)
  refine ⟨σ * ρ, fun q => Y.sec_le (le_of_eq (by module)) (Y.all.mul (x q) (m q)), map_mul Y.seq σ ρ ▸ unit'.mul unit, (Finset.forall_mem_cons ..).2
    ⟨⟨β, fun q => Y.sec_le (le_of_eq (by module)) (y q), by rw [map_mul, mul_assoc]; exact e⟩, fun t i => ?_⟩⟩
  obtain ⟨β, y, e⟩ := each t i
  exact ⟨σ * β, fun q => Y.sec_le (le_of_eq (by module)) (Y.all.mul (x q) (y q)), by rw [map_mul, map_mul, mul_assoc, e]⟩

variable {M : Y.Mod H} {V : Wide Y H} [∀ a, IsLat Y.flat.C (V.obj a)] {a b : Deg H} (J : Site ↪ Site) (Z : Submodule Y.flat.Cᵐᵒᵖ (V.obj a))

def wideSpan (c : Deg H) : Submodule Y.flat.Cᵐᵒᵖ (V.obj c) := ⨆ t : Y.wideSec ↑(c - a), Z.map (nearSectionMul V a c (QuaternionForms.move J t.1))

theorem wideSpan_le {c g : Deg H} (p : Cv c.1) (u : Cv g.1) (n : ℕ) :
    (n + 1) * mass (wideSpan J Z (a + (c + (n + 1) • g + d • g))) ≤ (n + (d + 1)) * mass (wideSpan J Z (a + (c + n • g + d • g))) := by
  obtain ⟨x, mem, skoda⟩ := exists_wide_axes Y u
  obtain ⟨r, e⟩ : ∃ r : ℕ → Deg H, ∀ k, r k = a + (c + k • g + d • g) := ⟨_, fun _ => rfl⟩
  have step (i k) : (x i).1 ∈ Y.wideSec ↑(r (k + 1) - r k) := by rw [show r (k + 1) - r k = g by rw [e, e]; module]; exact mem i
  have act (i) {k t} (m : t ∈ Y.wideSec ↑(r k - a)) : nearSectionMul V a (r (k + 1)) (QuaternionForms.move J (x i * t)) = nearSectionMul V _ _ (x i) ∘ₗ nearSectionMul V a (r k) (QuaternionForms.move J t) := LinearMap.ext fun v =>
    .symm <| (wideMul_wideMul_apply V (move_mem J m) (step i k) v).trans <| congrArg (nearSectionMul V _ _ · v) <| .symm <| (map_mul (moveHom J) ..).trans <|
      congrArg (· * _) ((exists_move_eq J (x i).1).choose_spec.trans (FormsAsCovers.Near.Lift.fixed_of_central (x i).2 _))
  have key := mass_succ_le (N := (V.obj <| r ·)) (fun i k => nearSectionMul V (r k) (r (k + 1)) (x i)) (wideSpan J Z <| r ·)
    (fun i j k v => by rw [wideMul_wideMul_apply V (step ..) (step ..), wideMul_wideMul_apply V (step ..) (step ..), Subring.mem_center_iff.1 (x j).2]) (fun k => le_antisymm (iSup_le fun t => ?_) ?_) n
  · rw [← e, ← e]; simpa using key
  · obtain ⟨w, m, sum⟩ := skoda (D := ↑(c + k • g)) ((convex P).Convex.add_mem p (nsmul_mem (show g.1 ∈ (convex P).Convex from u) k)) t
      (wideSec_mono (congrArg Subtype.val (show r (k + 1) - a = c + k • g + (d + 1) • g by rw [e]; module)).le t.2)
    replace m (i) : w i ∈ Y.wideSec ↑(r k - a) := by rw [e, add_sub_cancel_left]; exact m i
    rw [← sum]
    refine (Finset.sum_induction _ (fun t => t ∈ Y.wideSec ↑(r (k + 1) - a) ∧ Z.map (nearSectionMul V a (r (k + 1)) (moveHom J t)) ≤ _) (fun s t p q => ⟨add_mem p.1 q.1, ?_⟩)
      ⟨zero_mem _, by rw [map_zero, wideMul_zero, Submodule.map_zero]; exact bot_le⟩ fun i _ => ⟨Y.wide.mul_mem_sub (m i) (step i k), le_iSup_of_le i ?_⟩).2
    · rw [map_add]; exact ((congrArg (Submodule.map · Z) (show nearSectionMul V a (r (k + 1)) (QuaternionForms.move J s + QuaternionForms.move J t) = nearSectionMul V _ _ (QuaternionForms.move J s) + nearSectionMul V _ _ (QuaternionForms.move J t) by
        rw [nearSectionMul, Y.wide.of_add (move_mem J p.1) (move_mem J q.1), map_add]; rfl)).trans_le (Submodule.map_add_le ..)).trans (sup_le p.2 q.2)
    exact ((congrArg (Submodule.map · Z) (act i (m i))).trans (Submodule.map_comp ..)).trans_le (Submodule.map_mono (le_iSup_of_le ⟨_, m i⟩ le_rfl))
  refine iSup_le fun i => (Submodule.map_iSup ..).trans_le (iSup_le fun t => le_iSup_of_le ⟨_, Y.wide.mul_mem_sub t.2 (step i k)⟩ ?_)
  rw [act i t.2, Submodule.map_comp]

theorem len_le_move {t} (m : t ∈ Y.wideSec ↑(b - a)) : len (nearSectionMul V a b t) ≤ len (nearSectionMul V a b (QuaternionForms.move J t)) := by
  obtain ⟨θ, p, q, e⟩ := exists_mover J fun (_ _ : Unit) => t
  rw [show nearSectionMul V a b t = nearSectionMul V b b θ⁻¹.1 ∘ₗ nearSectionMul V a b (QuaternionForms.move J t) ∘ₗ nearSectionMul V a a θ from LinearMap.ext fun v => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, wideMul_wideMul_apply V (self_mem a p) (move_mem J m), wideMul_wideMul_apply V (Y.wide.mul_mem_sub (self_mem a p) (move_mem J m)) (self_mem b q), e () (),
      Units.inv_mul_cancel_right, Units.inv_mul_cancel_left]]
  exact (Yoneda.len_comp ..).2.1.trans (Yoneda.len_comp ..).1

namespace Lim
variable (A : Lim M V)

theorem tendsto_one [∀ a, IsLat Y.C (M.obj a)] (u : I → M.obj a →ₗ[Y.Cᵐᵒᵖ] M.obj b) {U : V.obj a →ₗ[Y.flat.Cᵐᵒᵖ] V.obj b} (h : ∀ v, U (A.vec a v) = A.vec b fun q => u q (v q)) :
    Tendsto (len <| u ·) tripleUltrafilter (𝓝 (len U)) := by
  obtain ⟨T, e, t⟩ := A.map (a := fun _ : Unit => a) (b := fun _ : Unit => b) fun q => .piMap fun _ => u q
  obtain rfl : T = .piMap fun _ => U := LinearMap.ext fun x => funext fun j => by
    choose v eq using fun i => A.onto _ (x i)
    rw [show x = _ from (funext eq).symm, e fun q i => v i q]; exact (h _).symm
  simpa only [Yoneda.len_piMap, Fintype.sum_unique] using t

include A in
set_option maxHeartbeats 800000 in
theorem isDense (taut : IsTaut M) (big : X.IsBig H) {δ : ℝ} (pos : 0 < δ) (cv : Cv (b - a - δ • 𝐡).1) : IsDense V a b := by
  intro J Z B t fg mem all
  have := taut.space
  suffices up : mass (wideSpan J Z b) ≤ mass (wideSpan J Z b ⊓ B) by
    obtain ⟨p, e⟩ := exists_ker_eq fg
    exact le_trans (b := wideSpan J Z b) (le_iSup_of_le ⟨t, mem⟩ le_rfl) <| (eq_zero_of_null (((ENNReal.toReal_eq_zero_iff _).1
      (le_antisymm ((Yoneda.mass_sub inf_le_left).ge.trans (sub_nonpos.2 up)) ENNReal.toReal_nonneg)).resolve_right (Yoneda.Rk_finite _ _)) (inf_le_right.trans e.ge)).trans e.le
  refine le_of_forall_pos_le_add fun ε ε0 => ?_
  obtain ⟨γ, γ0, thick⟩ := taut.thick b (ε / 3) (by positivity)
  have lim (x : ℝ) := (tendsto_const_div_atTop_nhds_zero_nat x).comp (tendsto_add_atTop_nat (d + 1))
  obtain ⟨n, narrow, small⟩ := (((lim δ).eventually_le_const γ0).and ((lim (d * mass (wideSpan J Z b))).eventually_le_const (u := ε / 3) (by positivity))).exists
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one] at narrow small
  obtain ⟨θ, θ0, rfl⟩ : ∃ θ > 0, δ = θ * (n + (d + 1)) := ⟨δ / (n + (d + 1)), by positivity, by field_simp⟩
  rw [mul_div_cancel_right₀ _ (by positivity)] at narrow; rw [div_le_iff₀ (by positivity)] at small
  have u := (big.smul θ0).convex
  have growth := wideSpan_le J Z (g := θ • 𝐡) cv u n
  rw [show a + (_ + (n + 1) • θ • 𝐡 + _) = b by module, show a + (_ + n • θ • 𝐡 + _) = b - θ • 𝐡 by module] at growth
  replace growth : mass (wideSpan J Z b) ≤ mass (wideSpan J Z (b - θ • 𝐡)) + ε / 3 := le_of_mul_le_mul_left (a := (n + (d + 1) : ℝ)) (by linarith only [growth, small]) (by positivity)
  obtain ⟨s, lt⟩ := Yoneda.exists_finite _ (show mass (wideSpan J Z b) - 2 * ε / 3 < mass (wideSpan J Z (b - θ • 𝐡)) by linarith only [growth, ε0])
  obtain ⟨ρ, m, unit, each⟩ := exists_common_left big (Set.mem_of_eq_of_mem (s := {D | Cv D})
    (congrArg Subtype.val (show b - θ • 𝐡 - a = b - a - (θ * (n + (d + 1))) • 𝐡 + (n + d : ℝ) • θ • 𝐡 by module)) (Divisors.add_mem cv (Divisors.smul_mem (by positivity) u))) s θ0
  have wide : Y.seq ρ ∈ Y.wideSec ↑(b - (b - θ • 𝐡)) := by rw [sub_sub_cancel]; exact Free.seq_mem (g := θ • 𝐡) m u
  let f := nearSectionMul V (b - θ • 𝐡) b (QuaternionForms.move J (Y.seq ρ))
  have split {K N N' : Type} [OpField K] [AddCommGroup N] [Module Kᵐᵒᵖ N] [Module.Finite Kᵐᵒᵖ N] [AddCommGroup N'] [Module Kᵐᵒᵖ N'] (f : N →ₗ[Kᵐᵒᵖ] N') :
      len (.id : N →ₗ[Kᵐᵒᵖ] N) - len f = mass f.ker := sub_eq_iff_eq_add'.2 (by simpa [len, mass] using (Yoneda.mass_map f ⊤).symm)
  have ker : mass f.ker ≤ ε / 3 := by
    refine (split f).ge.trans ((sub_le_sub_left (len_le_move J wide) _).trans (le_of_tendsto ((A.tendsto_one (a := b - θ • 𝐡) (fun _ => .id) (U := .id) fun _ => rfl).sub
      (A.tendsto_one (fun q => (mul M (b - θ • 𝐡) b (ρ q)).hom) (A.act (by rw [sub_sub_cancel]; exact m) wide))) ?_))
    filter_upwards [thick, (tendsto_mk₃ (Y.fn <| ρ ·)).eventually_const_le ((sub_lt_self 1 γ0).trans_eq (isUnit_iff_rank.1 unit).symm)] with q thick large
    exact (split _).trans_le ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans (thick θ ⟨θ0, narrow⟩ _ (m q) large))
  rw [← Yoneda.mass_map f, Submodule.map_iSup] at lt
  suffices mass (wideSpan J Z b) - 2 * ε / 3 < mass (wideSpan J Z b ⊓ B) + ε / 3 by linarith only [this]
  refine lt.trans_le (add_le_add (Yoneda.mass_mono (iSup_le fun ⟨t, i⟩ => ?_)) ((Yoneda.mass_mono inf_le_right).trans ker))
  obtain ⟨β, k, e⟩ := each t i
  rw [← Submodule.map_comp, show f ∘ₗ nearSectionMul V a _ (QuaternionForms.move J t.1) = nearSectionMul V a b (QuaternionForms.move J (Y.seq ρ * t)) from LinearMap.ext fun v =>
    (wideMul_wideMul_apply V (move_mem J t.2) (move_mem J wide) v).trans (congrArg (nearSectionMul V a b · v) (map_mul (moveHom J) ..).symm)]
  exact le_inf (le_iSup_of_le ⟨_, Y.wide.mul_mem_sub t.2 wide⟩ le_rfl) (e ▸ all β fun q => Y.sec_le (congrArg Subtype.val (show θ • 𝐡 + (b - θ • 𝐡 - a) = b - a by module)).le (k q))

end Lim
end FormsAsCovers.Summit.Prime.Ends
