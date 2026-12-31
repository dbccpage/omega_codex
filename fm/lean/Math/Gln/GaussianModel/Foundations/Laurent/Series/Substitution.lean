import Gln.GaussianModel.Foundations.Laurent.Series.AdicSums
import Gln.GaussianModel.Foundations.Laurent.Series.HomomorphismExtension

noncomputable section
namespace GaussianFoundations.Laurent.Ser
open Set Function Filter Topology
open HahnSeries (single)
variable {F F' F'' : Type} [OpField F] [OpField F'] [OpField F''] {ι : Type*} {X : Ser F} {x : F} {a r : ℝ} {m n : ℤ} {s u : Scalar (Ser F)}

@[simp] theorem hom_smul (φ : F →ₒ F') (c : Scalar F) (x : F) : φ (c • x) = φ.scalar c • φ x := by simp [Algebra.smul_def]
theorem scalar_eq_iff (φ : F →ₒ F') {c c'} : φ.scalar c = c' ↔ φ (algebraMap _ F c) = algebraMap _ F' c' := by
  rw [← φ.algebraMap_scalar, (algebraMap (Scalar F') F').injective.eq_iff]
@[simp] theorem comp_scalar_apply (φ : F →ₒ F') (ψ : F' →ₒ F'') (c) : (ψ.comp φ).scalar c = ψ.scalar (φ.scalar c) := rfl
@[simp] theorem id_scalar_apply (c) : (OpHom.id F).scalar c = c := rfl

theorem evaluable (h : 0 < ord s) : IsSubstitutable (C (F := F)).toRingHom fun n => algebraMap _ _ (s ^ n) where
  bounded := ⟨0, fun _ => Val.C⟩
  series _ := scalar_mem_series
  zero := by simp
  add _ _ := by rw [zpow_add₀ (ne_zero_of_ord h), map_mul]
  commute _ _ := Algebra.commutes ..
  small a := (eventually_ge_atTop (max 0 ⌈a⌉)).mono fun n l => Val.mono Val.scalar (Int.ceil_le.1 (by rw [ord_zpow]; nlinarith [max_le_iff.1 l]))

theorem converges_monomials (p : 0 < ord s) (h : X ∈ series F) : Converges fun n : ℤ => s ^ n • C (coeff n X) := by
  obtain ⟨P, rfl⟩ := h; simpa only [Algebra.smul_def, Algebra.commutes, coeff_of, OpHom.coe_toRingHom] using (evaluable p).converges P

theorem adicSum_monomials (h : X ∈ series F) : ∑ₜ n : ℤ, t F ^ n • C (coeff n X) = X := ext (by simp) h fun n => by
  rw [coeff_adicSum (converges_monomials (by simp) h), finsum_eq_single _ n] <;> simp; grind

class Adic (φ : Ser F →ₒ Ser F') : Prop where
  small (a : ℝ) : ∃ b, ∀ X ∈ Val b, φ X ∈ Val a

section
variable {φ ψ : Ser F →ₒ Ser F'} {χ : Ser F' →ₒ Ser F''} {f : ι → Ser F}

instance : Adic (.id (Ser F)) := ⟨fun a => ⟨a, fun _ => id⟩⟩

instance [p : Adic φ] [q : Adic χ] : Adic (χ.comp φ) := ⟨fun a => let ⟨b, h⟩ := q.small a; (p.small b).imp fun _ k X m => h _ (k X m)⟩

@[simp] protected theorem Adic.series [p : Adic φ] (h : X ∈ series F) : φ X ∈ series F' := by
  obtain ⟨⟨n, h⟩, b, k⟩ := And.intro (exists_val h) (p.small 0)
  rw [← inv_smul_smul₀ (zpow_ne_zero (⌈b⌉ - n) (t_ne_zero (F := F))) X, hom_smul]
  exact smul_mem_series (Val.series (k _ (Val.mono (Val.zpow_smul h) (by simp [Int.le_ceil]))))

theorem Converges.hom (c : Converges f) (φ : Ser F →ₒ Ser F') [p : Adic φ] : Converges fun i => φ (f i) :=
  (c.map φ.toAddMonoidHom (fun _ => p.series) p.small).1

theorem hom_adicSum (φ : Ser F →ₒ Ser F') [p : Adic φ] (c : Converges f) : φ (adicSum f) = ∑ₜ i, φ (f i) :=
  (c.map φ.toAddMonoidHom (fun _ => p.series) p.small).2.symm

theorem hom_eq_adicSum (φ : Ser F →ₒ Ser F') [Adic φ] (h : X ∈ series F) : φ X = ∑ₜ n : ℤ, φ.scalar (t F) ^ n • φ (C (coeff n X)) := by
  simpa [adicSum_monomials h] using hom_adicSum φ (converges_monomials (s := t F) (by simp) h)

theorem hom_ext [Adic φ] [Adic ψ] (c : ∀ x, φ (C x) = ψ (C x)) (e : φ.scalar (t F) = ψ.scalar (t F)) : φ = ψ :=
  ext_series fun X h => by rw [hom_eq_adicSum φ h, hom_eq_adicSum ψ h]; simp only [c, e]

structure Scales (φ : Ser F →ₒ Ser F') (r : ℝ) : Prop where
  pos : 0 < r
  val {a : ℝ} {X : Ser F} : X ∈ Val a → φ X ∈ Val (r * a)

namespace Scales

theorem adic (h : Scales φ r) : Adic φ := ⟨fun a => ⟨a / r, fun _ m => mul_div_cancel₀ a h.pos.ne' ▸ h.val m⟩⟩
theorem comp {r'} (k : Scales χ r') (h : Scales φ r) : Scales (χ.comp φ) (r' * r) := ⟨mul_pos k.pos h.pos, fun m => (mul_assoc r' r _).symm ▸ k.val (h.val m)⟩

protected theorem rk (h : Scales φ r) : rk a (φ X) = rk (a / r) X := by
  obtain ⟨a, rfl⟩ : ∃ b, r * b = a := ⟨_, mul_div_cancel₀ a h.pos.ne'⟩
  obtain ⟨Y, s⟩ := exists_smith a X
  rw [mul_div_cancel_left₀ _ h.pos.ne']
  refine le_antisymm ((rk_le (h.val s.rest)).trans (by rw [← map_sub, sub_sub_cancel, φ.rank_map, s.rank_part])) ?_
  rw [← s.rank_image, ← φ.rank_map, ← rk_idem (by rw [← map_mul, s.idem]) (mul_pos h.pos (sub_pos.2 (Int.ceil_lt_add_one a))), map_mul]
  exact rk_mul_val (h.val s.inverse)

theorem mem_val_iff (h : Scales φ r) : φ X ∈ Val a ↔ X ∈ Val (a / r) := by rw [← rk_eq_zero, h.rk, rk_eq_zero]

theorem mem_series_iff (h : Scales φ r) : φ X ∈ series F' ↔ X ∈ series F :=
  ⟨fun m => let ⟨_, m⟩ := exists_val m; Val.series (h.mem_val_iff.1 m), h.adic.series⟩

protected theorem ord (h : Scales φ r) (s) : ord (φ.scalar s) = r * ord s := by
  obtain rfl | z := eq_or_ne s 0
  · simp
  refine eq_of_forall_le_iff fun a => ?_
  rw [← scalar_mem_val_iff (by simpa), φ.algebraMap_scalar, h.mem_val_iff, scalar_mem_val_iff z, div_le_iff₀' h.pos]

end Scales
end

section
variable (φ : F →ₒ F') (ψ : F' →ₒ F'')

theorem exists_map : ∃ ψ : Ser F →ₒ Ser F', ∀ P, ψ (of P) = of (Formal.map φ.toRingHom P) :=
  exists_hom (of.comp (Formal.map φ.toRingHom)) (fun g P => by simp only [RingHom.comp_apply, ← of_smul]; congr 1; ext; simp) (by simp [← C_def])

def map : Ser F →ₒ Ser F' := (exists_map φ).choose

theorem map_of (P) : map φ (of P) = of (Formal.map φ.toRingHom P) := (exists_map φ).choose_spec P

attribute [irreducible] map

@[simp] theorem coeff_map (h : X ∈ series F) : coeff n (map φ X) = φ (coeff n X) := by obtain ⟨P, rfl⟩ := h; simp [map_of]
@[simp] theorem map_C : map φ (C x) = C (φ x) := by simp [C_def, map_of]
@[simp] theorem map_comp_C : (map φ).comp C = C.comp φ := OpHom.ext fun _ => map_C φ

theorem map_ofScalar (P) : (map φ).scalar (ofScalar P) = ofScalar (Formal.map φ.scalar P) := by
  rw [scalar_eq_iff, algebraMap_ofScalar, algebraMap_ofScalar, map_of]; rfl

@[simp] theorem map_t : (map φ).scalar (t F) = t F' := by rw [← zpow_one (t F), ← zpow_one (t F'), t_zpow, t_zpow, map_ofScalar]; simp
@[simp] theorem map_t' : map φ (algebraMap _ _ (t F)) = algebraMap _ _ (t F') := (scalar_eq_iff _).1 (map_t φ)
@[simp] theorem map_C_scalar (c) : (map φ).scalar (C.scalar c) = C.scalar (φ.scalar c) := by simp [scalar_eq_iff]
@[simp] theorem scalarEquiv_map : scalarEquiv ((map φ).scalar s) = Formal.map φ.scalar (scalarEquiv s) := by
  obtain ⟨P, rfl⟩ := ofScalar_surjective s; simp [map_ofScalar]

protected theorem Val.map {φ : F →ₒ F'} (h : X ∈ Val a) : map φ X ∈ Val a :=
  mem_val.2 ⟨by obtain ⟨P, rfl⟩ := Val.series h; simp [map_of], fun n l => by simp [Val.series h, Val.coeff_eq_zero h l]⟩

theorem scales_map : Scales (map φ) 1 := ⟨one_pos, fun h => Val.map (by simpa)⟩
instance : Adic (map φ) := (scales_map φ).adic
@[simp] theorem rk_map : rk a (map φ X) = rk a X := by simp [(scales_map φ).rk]
@[simp] theorem map_mem_val_iff : map φ X ∈ Val a ↔ X ∈ Val a := by simp [(scales_map φ).mem_val_iff]
@[simp] theorem map_mem_series_iff : map φ X ∈ series F' ↔ X ∈ series F := (scales_map φ).mem_series_iff
@[simp] theorem ord_map : ord ((map φ).scalar s) = ord s := by simpa using (scales_map φ).ord s
@[simp] theorem map_id : map (.id F) = .id _ := hom_ext (by simp) (by simp)
@[simp] theorem map_comp_map : (map ψ).comp (map φ) = map (ψ.comp φ) := hom_ext (by simp) (by simp)
@[simp] theorem map_map : map ψ (map φ X) = map (ψ.comp φ) X := DFunLike.congr_fun (map_comp_map φ ψ) X

theorem exists_map_eq {X : Ser F'} (h : X ∈ series F') (k : ∀ n, coeff n X ∈ range φ) : ∃ Y, map φ Y = X := by
  choose f e using k
  obtain ⟨m, v⟩ := exists_val h
  obtain ⟨Y, p, q⟩ := exists_coeff_eq (f := f) fun n l => φ.injective (by rw [e, Val.coeff_eq_zero v l, map_zero])
  exact ⟨Y, ext (by simp [Val.series p]) h (by simp [Val.series p, q, e])⟩

end

theorem exists_subst (p : 0 < ord s) : ∃ φ : Ser F →ₒ Ser F, ∀ P, φ (of P) = (evaluable p).hom P :=
  exists_hom _ (by simp [IsSubstitutable.hom_apply]) (by simp)

def subst (s : Scalar (Ser F)) : Ser F →ₒ Ser F := if p : 0 < ord s then (exists_subst p).choose else .id _

theorem subst_of (p : 0 < ord s) (P) : subst s (of P) = (evaluable p).hom P := by simpa [subst, p] using (exists_subst p).choose_spec P
theorem subst_of_not_ord_pos (p : ¬0 < ord s) : subst s = .id _ := by simp [subst, p]

attribute [irreducible] subst

theorem subst_eq_adicSum (p : 0 < ord s) (h : X ∈ series F) : subst s X = ∑ₜ n : ℤ, s ^ n • C (coeff n X) := by
  obtain ⟨P, rfl⟩ := h; simp only [subst_of p, IsSubstitutable.hom_apply, Algebra.smul_def, Algebra.commutes, coeff_of, OpHom.coe_toRingHom]

@[simp] theorem subst_C : subst s (C x) = C x := by by_cases p : 0 < ord s; exacts [by simpa [← C_def] using subst_of p (single 0 x), by simp [subst_of_not_ord_pos p]]
@[simp] theorem subst_comp_C : (subst s).comp C = C := OpHom.ext fun _ => subst_C
@[simp] theorem subst_C_scalar (c) : (subst s).scalar (C.scalar c) = C.scalar c := by simp [scalar_eq_iff]

@[simp] theorem subst_t' (p : 0 < ord s) : subst s (algebraMap _ _ (t F)) = algebraMap _ _ s := by
  simpa [of_single, Algebra.smul_def] using subst_of p (single 1 1)

@[simp] theorem subst_t (p : 0 < ord s) : (subst s).scalar (t F) = s := (scalar_eq_iff _).2 (subst_t' p)

theorem scales_subst (p : 0 < ord s) : Scales (subst s) (ord s) := ⟨mod_cast p, fun {a X} h => subst_eq_adicSum p (Val.series h) ▸ Val.adicSum fun n =>
  (lt_or_ge (n : ℝ) a).elim (fun l => by simp [Val.coeff_eq_zero h l]) fun l => Val.mono (Val.smul Val.C) (by simpa [mul_comm (n : ℝ), p])⟩

instance : Adic (subst s) := by by_cases p : 0 < ord s; exacts [(scales_subst p).adic, subst_of_not_ord_pos p ▸ inferInstance]
@[simp] theorem rk_subst (p : 0 < ord s) : rk a (subst s X) = rk (a / ord s) X := (scales_subst p).rk
@[simp] theorem subst_mem_val_iff (p : 0 < ord s) : subst s X ∈ Val a ↔ X ∈ Val (a / ord s) := (scales_subst p).mem_val_iff
@[simp] theorem ord_subst (p : 0 < ord s) : ord ((subst s).scalar u) = ord s * ord u := mod_cast (scales_subst p).ord u

@[simp] theorem subst_mem_series_iff : subst s X ∈ series F ↔ X ∈ series F := by
  by_cases p : 0 < ord s; exacts [(scales_subst p).mem_series_iff, by simp [subst_of_not_ord_pos p]]

@[simp] theorem subst_self : subst (t F) = .id _ := hom_ext (by simp) (by simp)

theorem subst_comp_subst (p : 0 < ord s) (q : 0 < ord u) : (subst s).comp (subst u) = subst ((subst s).scalar u) := hom_ext (by simp) (by simp [p, q])
theorem subst_subst (p : 0 < ord s) (q : 0 < ord u) : subst s (subst u X) = subst ((subst s).scalar u) X := DFunLike.congr_fun (subst_comp_subst p q) X

theorem map_comp_subst (φ : F →ₒ F') (s) : (map φ).comp (subst s) = (subst ((map φ).scalar s)).comp (map φ) := by
  by_cases p : 0 < ord s
  exacts [hom_ext (by simp) (by simp [p]), by rw [subst_of_not_ord_pos p, subst_of_not_ord_pos (by rwa [ord_map])]; rfl]

theorem map_subst (φ : F →ₒ F') (s X) : map φ (subst s X) = subst ((map φ).scalar s) (map φ X) := DFunLike.congr_fun (map_comp_subst φ s) X

theorem coeff_subst (p : 0 < ord s) (h : X ∈ series F) : coeff n (subst s X) = ∑ᶠ i : ℤ, (scalarEquiv (s ^ i)).coeff n • coeff i X := by
  rw [subst_eq_adicSum p h, coeff_adicSum (converges_monomials p h)]; simp only [Algebra.smul_def, coeff_mul_C scalar_mem_series, coeff_scalar]

theorem coeff_zero_subst (p : 0 < ord s) (h : X ∈ Val 0) : coeff 0 (subst s X) = coeff 0 X := by
  simpa [sub_eq_zero] using Val.coeff_eq_zero (n := 0) ((scales_subst p).val (Val.sub_C h)) (by simpa)

theorem coeff_rotate {c : Scalar F} (z : c ≠ 0) (h : X ∈ series F) : coeff n (subst (C.scalar c * t F) X) = c ^ n • coeff n X := by
  have p : 0 < ord (C.scalar c * t F) := by simp [z]
  rw [subst_eq_adicSum p h, coeff_adicSum (converges_monomials p h)]
  simp only [mul_zpow, ← map_zpow₀, mul_smul, coeff_C_smul, coeff_zpow_smul, coeff_C, sub_eq_zero]
  rw [finsum_eq_single _ n fun _ e => by simp [e.symm]]; simp

theorem subst_surjective (e : ord s = 1) : Surjective (subst s) := by
  have p : 0 < ord s := by omega
  have z := ne_zero_of_ord p
  let R (X : Ser F) := s⁻¹ • (X - C (coeff 0 X))
  let Y (X : Ser F) := mk 0 fun n => coeff 0 (R^[n.toNat] X)
  have step (X) : Y X = C (coeff 0 X) + t F • Y (R X) := ext mk_mem_series (add_mem C_mem_series (smul_mem_series mk_mem_series)) fun n => by
    simp only [Y, map_add, coeff_C, coeff_t_smul, coeff_mk, ← iterate_succ_apply]
    obtain l | rfl | l := lt_trichotomy n 0
    · rw [ite_eq_right, ite_eq_right, ite_eq_right, add_zero] <;> omega
    · simp
    · rw [ite_eq_left l.le, ite_eq_right l.ne', ite_eq_left (by omega), zero_add, show (n - 1).toNat.succ = n.toNat by omega]
  have k (n : ℕ) : ∀ X ∈ Val 0, subst s (Y X) - X ∈ Val n := by
    induction n with
    | zero => exact fun X h => sub_mem (by simpa [p] using mk_mem_val (F := F) (m := 0)) (by simpa)
    | succ n k =>
      intro X h
      have := Val.smul (s := s) (k (R X) (Val.mono (Val.smul (Val.sub_C h)) (by simp [e])))
      rw [smul_sub, smul_inv_smul₀ z, e] at this
      convert Val.mono (b := (n + 1 : ℕ)) this (by simp [add_comm]) using 1
      rw [step X]; simp [p]; abel
  refine fun X => denseRange_of.induction_on X (subst s).isometry.isClosedEmbedding.isClosed_range fun P => ?_
  obtain ⟨n, h⟩ := exists_val (of_mem_series P)
  have := eq_of_val fun m => k m ((s ^ n)⁻¹ • of P) (Val.mono (Val.smul h) (by simp [e]))
  exact ⟨t F ^ n • Y _, by rw [hom_smul, this, map_zpow₀, subst_t p, smul_inv_smul₀ (zpow_ne_zero _ z)]⟩

theorem exists_subst_inverse (e : ord s = 1) : ∃ u, ord u = 1 ∧ (subst s).comp (subst u) = .id _ ∧ (subst u).comp (subst s) = .id _ := by
  obtain ⟨X, h⟩ := subst_surjective e (algebraMap _ _ (t F))
  obtain ⟨u, rfl⟩ := exists_scalar (x := X) fun g => (subst s).smul_eq_iff.1 (by simp [h])
  rw [← scalar_eq_iff] at h
  have o : ord u = 1 := by simpa [e] using congrArg ord h
  have k : (subst s).comp (subst u) = .id _ := by rw [subst_comp_subst (by omega) (by omega), h, subst_self]
  exact ⟨u, o, k, OpHom.ext fun X => (subst s).injective (DFunLike.congr_fun k (subst s X))⟩

def expand (n : ℕ) : Ser F →ₒ Ser F := subst (t F ^ n)

variable {m n : ℕ}

theorem ord_t_pow_pos (z : n ≠ 0) : 0 < ord (t F ^ n) := by simp; omega
instance : Adic (expand (F := F) n) := inferInstanceAs (Adic (subst _))
theorem scales_expand (z : n ≠ 0) : Scales (expand (F := F) n) n := by simpa [expand] using scales_subst (ord_t_pow_pos (F := F) z)
@[simp] theorem expand_C : expand n (C x) = C x := subst_C
@[simp] theorem expand_comp_C : (expand n).comp (C (F := F)) = C := subst_comp_C
@[simp] theorem expand_C_scalar (c : Scalar F) : (expand n).scalar (C.scalar c) = C.scalar c := subst_C_scalar c
@[simp] theorem expand_t (z : n ≠ 0) : (expand n).scalar (t F) = t F ^ n := subst_t (ord_t_pow_pos z)
@[simp] theorem expand_one : expand (F := F) 1 = .id _ := by simp [expand]
@[simp] theorem rk_expand (z : n ≠ 0) : rk a (expand n X) = rk (a / n) X := (scales_expand z).rk
@[simp] theorem expand_mem_val_iff (z : n ≠ 0) : expand n X ∈ Val a ↔ X ∈ Val (a / n) := (scales_expand z).mem_val_iff
@[simp] theorem expand_mem_series_iff : expand n X ∈ series F ↔ X ∈ series F := subst_mem_series_iff
@[simp] theorem ord_expand (z : n ≠ 0) : ord ((expand n).scalar s) = n * ord s := mod_cast (scales_expand z).ord s

theorem expand_comp_expand (y : m ≠ 0) (z : n ≠ 0) : (expand m).comp (expand n) = expand (F := F) (m * n) := hom_ext (by simp) (by simp [y, z, pow_mul])
theorem expand_expand (y : m ≠ 0) (z : n ≠ 0) : expand m (expand n X) = expand (m * n) X := DFunLike.congr_fun (expand_comp_expand y z) X
theorem subst_comp_expand (p : 0 < ord s) (z : n ≠ 0) : (subst s).comp (expand n) = subst (s ^ n) := by simp [expand, subst_comp_subst p (ord_t_pow_pos z), p]
theorem map_comp_expand (φ : F →ₒ F') (n) : (map φ).comp (expand n) = (expand n).comp (map φ) := by simp [expand, map_comp_subst]
@[simp] theorem map_expand (φ : F →ₒ F') : map φ (expand n X) = expand n (map φ X) := DFunLike.congr_fun (map_comp_expand φ n) X

theorem coeff_expand (z : n ≠ 0) (h : X ∈ series F) (k : ℤ) : coeff k (expand n X) = if ↑n ∣ k then coeff (k / n) X else 0 := by
  rw [expand, subst_eq_adicSum (ord_t_pow_pos z) h, coeff_adicSum (converges_monomials (ord_t_pow_pos z) h)]
  simp only [← zpow_natCast, ← zpow_mul, coeff_zpow_smul, coeff_C, sub_eq_zero]
  rw [finsum_eq_single _ (k / n) fun i e => ite_eq_right (by rintro rfl; simp [z] at e)]
  exact if_congr ⟨fun e => ⟨_, e⟩, fun d => (Int.mul_ediv_cancel' d).symm⟩ rfl rfl

theorem exists_expand_eq (z : n ≠ 0) (h : X ∈ series F) (e : ∀ k : ℤ, ¬↑n ∣ k → coeff k X = 0) : ∃ Y, expand n Y = X := by
  obtain ⟨m, v⟩ := exists_val h
  obtain ⟨Y, p, q⟩ := exists_coeff_eq (a := m / n) (f := fun k => coeff (n * k) X) fun k l =>
    Val.coeff_eq_zero v (by simpa using (lt_div_iff₀' (by positivity)).1 l)
  refine ⟨Y, ext (by simp [Val.series p]) h fun k => ?_⟩
  rw [coeff_expand z (Val.series p), q]; split_ifs with d
  exacts [by rw [Int.mul_ediv_cancel' d], (e k d).symm]

macro_rules | `(tactic| val_bound) => `(tactic| with_reducible first | assumption | (apply Val.map; val_bound))
macro_rules | `(tactic| is_series) => `(tactic| with_reducible (apply Adic.series; is_series))

end GaussianFoundations.Laurent.Ser
