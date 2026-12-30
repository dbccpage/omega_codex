import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.Parameter
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.TameLimits

noncomputable section
namespace QuaternionForms.Global.Charts
open GaussianFoundations.Laurent Set Function MulOpposite
open GaussianFoundations (Flow)
open scoped ENNReal Pointwise PowerSeries
open PowerSeries (X C coeff)
variable {L k : Type} [CField L] [OpField k] {Z : Flow} {α : Translations L Z} {T : Kernels α} {b : Entire L} {v : Poly L} {g : 𝔖}

@[simp] theorem series_smul (q : kᵐᵒᵖ) (f : k⟦X⟧) : q • f = f * C q.unop := by ext; rw [PowerSeries.coeff_mul_C]; rfl

def coef (n : ℕ) : k⟦X⟧ →ₗ[kᵐᵒᵖ] k := ⟨⟨coeff n, by simp⟩, by simp⟩

@[simp] theorem coef_apply (n) (f : k⟦X⟧) : coef n f = coeff n f := rfl

variable (k) in
def level (n : ℕ) : Submodule kᵐᵒᵖ k⟦X⟧ := ⟨(img (X ^ n : k⟦X⟧)).toAddSubmonoid, fun q f m => series_smul q f ▸ RIdeal.mul_mem (I := img _) m _⟩

@[simp] theorem mem_level {n} {f : k⟦X⟧} : f ∈ level k n ↔ X ^ n ∣ f := mem_img

def times (r : k⟦X⟧) : k⟦X⟧ →ₗ[kᵐᵒᵖ] k⟦X⟧ := ⟨⟨(r * ·), mul_add r⟩, by simp [mul_assoc]⟩

@[simp] theorem times_apply (r f : k⟦X⟧) : times r f = r * f := rfl

theorem eq_zero_of_cl {M : Type} [AddCommGroup M] [Module kᵐᵒᵖ M] {Y : Submodule kᵐᵒᵖ M} {x} (m : x ∈ Rk.closure Y) (f : M →ₗ[kᵐᵒᵖ] k)
    (h : Y ≤ f.ker) : f x = 0 := (saturated_bot.comap f).closure_eq.le (Rk.closure_mono h m)

abbrev left (a : L) : Poly L →ₗ[(Const L)ᵐᵒᵖ] Poly L := DistribSMul.toLinearMap _ _ a

variable (T b) in
structure Rescaled extends Stage T b where
  q : Const L
  idem : q * q = q
  off : q ⫫ (T.frame, T.swap • T.frame, F)
  rk_one : Rk M (ξ • M ⊔ (1 - q : L) • M) = 1

theorem Stage.const_mem (S : Stage T b) {q : Const L} (p : q ⫫ (T.frame, S.F)) (m : v ∈ S.M) : (q : L) • v ∈ S.M :=
  S.fresh (a := (entire L).ofConst q) (by simp) (by apart!) (by apart!) m

theorem Stage.nonempty_rescaled (S : Stage T b) (h : Rk S.M (S.ξ • S.M) ≠ 0) : Nonempty (Rescaled T b) := by
  obtain ⟨S, l⟩ : ∃ S : Stage T b, 1 < Rk S.M (S.ξ • S.M) := by
    obtain ⟨n, p, l⟩ := ENNReal.exists_nat_pos_mul_gt h ENNReal.one_ne_top
    exact ⟨S.pow n p, l.trans_eq (S.rk_pow n).symm⟩
  obtain ⟨u, e⟩ := WithTop.ne_top_iff_exists.1 (pow_one S.ξ ▸ S.finite 1)
  replace e : Rk S.M (S.ξ • S.M) = .ofReal (u : NNReal) := e.symm.trans ENNReal.ofReal_coe_nnreal.symm
  rw [e, ENNReal.one_lt_ofReal] at l
  have i := inv_le_one_of_one_le₀ l.le
  obtain ⟨q, j, r⟩ := exists_idempotent (Const L) (by simp) i
  obtain ⟨g, p⟩ := exists_apart_copy q (T.frame, T.swap • T.frame, S.F)
  refine ⟨S, g • q, by rw [← smul_mul', j], p, ?_⟩
  have o : 1 - g • q ⫫ (T.frame, S.F) := by apart!
  have a := gauge_idem Rk ((Module.toModuleEnd (Const L)ᵐᵒᵖ (Poly L)).comp (Const.incl L).toRingHom) (X := S.M) (Y := S.ξ • S.M) (fun a p => ⟨by
    rintro _ ⟨v, m, rfl⟩; exact S.const_mem p m, by
    rintro _ ⟨_, ⟨v, m, rfl⟩, rfl⟩
    exact ⟨_, S.const_mem p m, by simp [smul_smul, (S.lies.of_frame (Const.coe_apart (apart_prod.1 p).2)).comm.eq]⟩⟩) o
  have s := Rk.sup_left ((1 - (g • q : Const L) : L) • S.M) S.M (S.ξ • S.M)
  change Rk ((1 - (g • q : Const L) : L) • S.M) _ = _ at a
  rw [sup_of_le_right (by rintro _ ⟨v, m, rfl⟩; exact S.const_mem o m), a, e, sup_comm, ← ENNReal.ofReal_mul (by simp),
    rank_one_sub (by rw [← smul_mul', j]), rank_smul, r] at s
  rw [← ENNReal.sub_eq_of_eq_add_rev (by simp) s, ← ENNReal.ofReal_sub _ (mul_nonneg (by linarith) (by simp)), ENNReal.ofReal_eq_one]
  field_simp; ring

namespace Rescaled
variable (S : Rescaled T b) {Φ Ψ : Poly L →ₗ[(Const L)ᵐᵒᵖ] (Const L)⟦X⟧}

theorem comm : Commute (S.q : L) S.ξ := (S.lies.of_frame (by have := S.off; apart!)).comm
theorem coe_idem : (S.q * S.q : L) = S.q := mod_cast S.idem

structure Hom (Ψ : Poly L →ₗ[(Const L)ᵐᵒᵖ] (Const L)⟦X⟧) : Prop where
  shift {v : Poly L} : v ∈ S.M → Ψ (S.ξ • v) = X * Ψ v
  scale {v : Poly L} : v ∈ S.M → Ψ ((S.q : L) • v) = Ψ v

structure Basis (Φ : Poly L →ₗ[(Const L)ᵐᵒᵖ] (Const L)⟦X⟧) : Prop extends S.Hom Φ where
  near {ε : ℝ} : 0 < ε → ∃ v ∈ S.M, ‖1 - coeff 0 (Φ v)‖ < ε

def conj (g : 𝔖) (Ψ : Poly L →ₗ[(Const L)ᵐᵒᵖ] (Const L)⟦X⟧) : Poly L →ₗ[(Const L)ᵐᵒᵖ] (Const L)⟦X⟧ :=
  ⟨⟨fun v => g • Ψ (g⁻¹ • v), by simp⟩, fun q v => by simp [show g⁻¹ • q • v = op (g⁻¹ • q.unop) • g⁻¹ • v by ext; simp]⟩

theorem conj_apply : conj g Ψ v = g • Ψ (g⁻¹ • v) := rfl

def coords (Ψ : Poly L →ₗ[(Const L)ᵐᵒᵖ] (Const L)⟦X⟧) (n : ℕ) := Ψ (.single n 1)

theorem coords_conj : coords (conj g Ψ) = g • coords Ψ := funext fun _ => by simp [coords, conj_apply]

theorem row_coords (φ) : row (cs L) (coords Ψ) φ = Ψ (toField φ) := by
  induction φ using Finsupp.induction_linear with
  | zero => simp [← embed_apply]
  | add _ _ a b => simp [a, b, ← embed_apply]
  | single n q => rw [show toField (.single n q) = op q • .single n 1 by ext i; by_cases e : n = i <;> simp [e], Ψ.map_smul, series_smul, row_single]; rfl

variable {S}

namespace Hom
variable (h : S.Hom Ψ)
include h

theorem pow (m : v ∈ S.M) (n : ℕ) : Ψ (S.ξ ^ n • v) = X ^ n * Ψ v := by
  induction n with
  | zero => simp
  | succ n k => rw [pow_succ', mul_smul, h.shift (S.pow_le n (Submodule.smul_mem_pointwise_smul _ _ _ m)), k, pow_succ', mul_assoc]

theorem le_ker : S.ξ • S.M ⊔ (1 - S.q : L) • S.M ≤ (coef 0 ∘ₗ Ψ).ker := by
  refine sup_le ?_ ?_ <;> rintro _ ⟨v, m, rfl⟩ <;> simp [h.shift m, h.scale m, sub_smul]

theorem conj (e : g • (T.frame, S.F, S.q) = (T.frame, S.F, S.q)) : S.Hom (conj g Ψ) := by
  obtain ⟨a, b, c⟩ : g⁻¹ • T.frame = T.frame ∧ g⁻¹ • S.F = S.F ∧ g⁻¹ • S.q = S.q := by simpa using inv_smul_eq_iff.2 e.symm
  have move {x : L} (e : g⁻¹ • x = x) (v : Poly L) : g⁻¹ • x • v = x • g⁻¹ • v := by ext; simp [e]
  exact ⟨fun m => by simp [conj_apply, move (S.lies.fixed (forall_mem_range.2 (Frame.smul_eq_iff.1 b))), h.shift (S.copy a b m)],
    fun m => by simp [conj_apply, move (x := S.q) (congrArg Const.val c), h.scale (S.copy a b m)]⟩

theorem ext (k : S.Hom Φ) (e : coords Ψ = coords Φ) (m : v ∈ S.M) : Ψ v = Φ v := PowerSeries.ext fun n => sub_eq_zero.1 <|
  eq_zero_of_cl (S.dense (n + 1) m) (coef n ∘ₗ (Ψ - Φ)) <| sup_le (by rintro _ ⟨φ, rfl⟩; simp [← row_coords, e]) <| by
    rintro _ ⟨v, m, rfl⟩; simp [h.pow m, k.pow m, PowerSeries.coeff_X_pow_mul']

end Hom

variable (S) in
theorem exists_basis : ∃ Φ, S.Basis Φ ∧ coords Φ ⫫ T.swap • T.frame := by
  obtain ⟨π, z, d⟩ := exists_dense S.rk_one.ge
  obtain ⟨ξ, e⟩ := S.unit
  let Φ : Poly L →ₗ[(Const L)ᵐᵒᵖ] (Const L)⟦X⟧ :=
    ⟨⟨fun v => .mk fun n => π (left ((ξ⁻¹).1 ^ n * S.q) v), fun _ _ => by ext1; simp only [map_add, PowerSeries.coeff_mk]⟩,
      fun _ _ => by ext1; simp only [map_smul]; simp⟩
  have c n v : coeff n (Φ v) = π (((ξ⁻¹).1 ^ n * S.q) • v) := PowerSeries.coeff_mk n fun n => π (left ((ξ⁻¹).1 ^ n * S.q) v)
  have h : S.Hom Φ := by
    refine ⟨fun {v} m => PowerSeries.ext ?_, fun _ => by ext1; simp [c, smul_smul, mul_assoc, S.coe_idem]⟩
    rintro (_ | n) <;> rw [c, smul_smul, mul_assoc, S.comm.eq]
    · simpa [mul_smul] using z (Submodule.mem_sup_left ⟨_, S.const_mem (q := S.q) (by have := S.off; apart!) m, rfl⟩)
    · simp [c, ← e, pow_succ, mul_assoc]
  obtain ⟨g, f, p⟩ := Apart.exists_copy (x := (T.frame, S.F, S.q)) (z := T.swap • T.frame) (by have := S.off; have := S.apart'; have := T.apart; apart!) (coords Φ)
  refine ⟨conj g Φ, ⟨h.conj f, fun p => ?_⟩, by rwa [coords_conj]⟩
  obtain ⟨q, l, v, m, r⟩ := mem_cl_iff.1 (Rk.le_closure_iff.2 d (x := 1) trivial) _ p
  have : π ((S.q : L) • v) = q := Eq.symm (by simpa [sub_smul, sub_eq_zero, r] using z (Submodule.mem_sup_right ⟨v, m, rfl⟩))
  exact ⟨_, S.copy (g := g) (congrArg (·.1) f) (congrArg (·.2.1) f) m, by
    rwa [conj_apply, Series.coeff_copy₁, c, inv_smul_smul, pow_zero, one_mul, this, ← smul_one g, ← smul_sub, rank_smul]⟩

namespace Basis
variable (h : S.Basis Φ)
include h

theorem first (q : Const L) : q ∈ Rk.closure (S.M.map (coef 0 ∘ₗ Φ)) :=
  RIdeal.mem_of_dvd (mem_cl_iff.2 fun _ p => let ⟨v, m, l⟩ := h.near p; ⟨_, l, v, m, by simp⟩) (one_dvd q)

theorem dense (n : ℕ) (s : (Const L)⟦X⟧) : s ∈ Rk.closure (S.M.map Φ ⊔ level _ n) := by
  induction n generalizing s with
  | zero => exact Rk.le_closure _ (Submodule.mem_sup_right (by simp))
  | succ n k =>
    refine cl_le (X := (S.M.map (coef 0 ∘ₗ Φ)).comap (coef 0)) (fun f ⟨v, m, e⟩ => ?_) (by rw [Rk.closure_comap]; exact h.first _)
    obtain ⟨t, d⟩ : X ∣ f - Φ v := by simpa [PowerSeries.X_dvd_iff, sub_eq_zero] using e.symm
    refine sub_eq_iff_eq_add.1 d ▸ add_mem (map_mem_cl (k t) (times X) ((Submodule.forall_mem_sup ..).2 ?_)) (Rk.le_closure _ (Submodule.mem_sup_left ⟨v, m, rfl⟩))
    rintro _ ⟨v, m, rfl⟩ f d
    exact Rk.le_closure _ (Submodule.mem_sup.2 ⟨_, ⟨_, S.mul m, h.shift m⟩, X * f, by simpa [pow_succ'] using mul_dvd_mul_left X (mem_level.1 d), by simp [mul_add]⟩)

theorem mem_first (m : v ∈ S.M) (z : coeff 0 (Φ v) = 0) : v ∈ Rk.closure (S.ξ • S.M ⊔ (1 - S.q : L) • S.M) := by
  have := Rk.map_add_comap (coef 0 ∘ₗ Φ) (Y' := ⊥) h.le_ker S.M
  rw [← Rk.closure_left, show Rk.closure _ = ⊤ from top_unique fun q _ => h.first q, Rk_top, S.rk_one] at this
  exact Rk.le_closure_iff.2 ((ENNReal.add_right_inj ENNReal.one_ne_top).1 (this.trans (add_zero _).symm)) ⟨m, z⟩

theorem kernel (n : ℕ) (m : v ∈ S.M) (d : X ^ n ∣ Φ v) : (S.q : L) • v ∈ Rk.closure (S.ξ ^ n • S.M) := by
  induction n generalizing v with
  | zero => exact Rk.le_closure _ (by simpa using S.const_mem (q := S.q) (by have := S.off; apart!) m)
  | succ n k =>
    refine map_mem_cl ((Rk.closure_inf _ ((level _ (n + 1)).comap Φ)).ge ⟨h.mem_first m (PowerSeries.X_pow_dvd_iff.1 d 0 (by simp)),
      Rk.le_closure _ (mem_level.2 d)⟩) (left S.q) fun _ ⟨m, d⟩ => ?_
    obtain ⟨_, ⟨u, mu, rfl⟩, _, ⟨w, mw, rfl⟩, rfl⟩ := Submodule.mem_sup.1 m
    obtain ⟨s, e⟩ := mem_level.1 d
    have := map_mem_cl (k mu ⟨s, PowerSeries.X_mul_cancel (by simpa [h.shift mu, sub_smul, h.scale mw, pow_succ', mul_assoc] using e)⟩) (left S.ξ)
      (Y := S.ξ ^ (n + 1) • S.M) (by rintro _ ⟨v, m, rfl⟩; exact Rk.le_closure _ ⟨v, m, by simp [pow_succ', mul_smul]⟩)
    simpa [smul_smul, mul_sub, S.coe_idem, S.comm.eq] using this

theorem exists_factor (k : S.Hom Ψ) : ∃ r, ∀ v ∈ S.M, Ψ v = r * Φ v := by
  have step (Ψ : Subtype S.Hom) : ∃ (r : Const L) (Ψ' : Subtype S.Hom), ∀ v ∈ S.M, Ψ.1 v = C r * Φ v + X * Ψ'.1 v := by
    obtain ⟨Ψ, k⟩ := Ψ
    obtain ⟨π, e⟩ := exists_through (X := S.M) (coef 0 ∘ₗ Φ) (coef 0 ∘ₗ Ψ) fun v m z => eq_zero_of_cl (h.mem_first m z) _ k.le_ker
    let s : (Const L)⟦X⟧ →ₗ[(Const L)ᵐᵒᵖ] (Const L)⟦X⟧ := ⟨⟨fun f => .mk fun n => coeff (n + 1) f, fun _ _ => by ext1; simp⟩, fun _ _ => by ext1; simp⟩
    obtain ⟨Ψ', d⟩ : ∃ Ψ' : _ →ₗ[(Const L)ᵐᵒᵖ] _, ∀ v ∈ S.M, X * Ψ' v = Ψ v - C (π 1) * Φ v := ⟨s ∘ₗ (Ψ - times (C (π 1)) ∘ₗ Φ), fun v m => by
      ext1 (_ | n)
      · have a := e v m; have b := π.map_smul (op (coeff 0 (Φ v))) 1
        simp_all
      · simp [s]⟩
    refine ⟨π 1, ⟨Ψ', fun m => PowerSeries.X_mul_cancel ?_, fun m => PowerSeries.X_mul_cancel ?_⟩, by simp +contextual [d]⟩
    · rw [d _ (S.mul m), d _ m, k.shift m, h.shift m, mul_sub, (PowerSeries.commute_X _).left_comm]
    · rw [d _ (S.const_mem (by have := S.off; apart!) m), d _ m, k.scale m, h.scale m]
  choose r next e using step
  let R Ψ : (Const L)⟦X⟧ := .mk fun n => r (next^[n] Ψ)
  have eq Ψ : R Ψ = C (r Ψ) + X * R (next Ψ) := by ext1 (_ | n) <;> simp [R]
  suffices ∀ v ∈ S.M, ∀ n (Ψ : Subtype S.Hom), coeff n (Ψ.1 v) = coeff n (R Ψ * Φ v) from ⟨_, fun v m => PowerSeries.ext fun n => this v m n ⟨Ψ, k⟩⟩
  intro v m n
  induction n with
  | zero => intro Ψ; rw [eq, e Ψ v m]; simp
  | succ n k => intro Ψ; rw [eq, e Ψ v m]; simp [add_mul, mul_assoc, k]

theorem cancel {r} (z : ∀ v ∈ S.M, r * Φ v = 0) : r = 0 := PowerSeries.ext fun n => by
  simpa using eq_zero_of_cl (h.dense (n + 1) 1) (coef n ∘ₗ times r) <| sup_le (by rintro _ ⟨v, m, rfl⟩; simp [z v m]) fun f d => by
    obtain ⟨s, rfl⟩ := mem_level.1 d
    simp [(PowerSeries.commute_X_pow r _).left_comm, PowerSeries.coeff_X_pow_mul']

theorem dense_dom (n : ℕ) (s : (Const L)⟦X⟧) {a : Entire L} (t : (a : L) ∈ T.tame) (p : a ⫫ T.frame) (q : a ⫫ S.F) :
    s ∈ Rk.closure ((T.dom a).map (Φ ∘ₗ embed L) ⊔ level _ n) := by
  have deep {v} (m : v ∈ S.ξ ^ n • S.M) : Φ v ∈ (T.dom a).map (Φ ∘ₗ embed L) ⊔ level _ n := by
    obtain ⟨v, m, rfl⟩ := m; exact Submodule.mem_sup_right (by simp [h.pow m])
  refine cl_le (sup_le ?_ (le_sup_right.trans (Rk.le_closure _))) (h.dense n s)
  rintro _ ⟨v, m, rfl⟩
  refine map_mem_cl (S.dense n m) Φ ((Submodule.forall_mem_sup ..).2 ?_)
  rintro _ ⟨φ, rfl⟩ w m
  refine (map_add Φ ..).symm ▸ add_mem (map_mem_cl (Rk.le_closure_iff.2 (S.hidden n t p q) (x := φ) trivial) (Φ ∘ₗ embed L) ?_) (Rk.le_closure _ (deep m))
  exact (Submodule.forall_mem_sup ..).2 fun x m y k => Rk.le_closure _ (by rw [map_add]; exact add_mem (Submodule.mem_sup_left ⟨x, m, rfl⟩) (deep k))

end Basis
end Rescaled
end QuaternionForms.Global.Charts
