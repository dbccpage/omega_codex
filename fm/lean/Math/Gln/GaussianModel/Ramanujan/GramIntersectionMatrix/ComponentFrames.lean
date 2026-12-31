import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Frames.Smoothness
import Gln.GaussianModel.Ramanujan.Tube.Components.Main

noncomputable section
namespace RamanujanBound.Gram
open Tube Matrix DualNumber TrivSqZeroExt
variable {k : Type} [Field k] {m r r' : ℕ} {I : Finset (Fin (m + 1))}

theorem corner_ne (zero : 0 ∉ I) {M : GL _ k} (h : M.1.BlockTriangular (block I)) : M.1 0 0 ≠ 0 := fun z => by
  obtain ⟨a, b⟩ := triangular_iff.1 h
  have := congr($M.inv_mul 0 0)
  rw [mul_apply, Finset.sum_eq_zero] at this
  · simp at this
  intro i _
  have := a.inv 0 zero i
  have := b i
  grind

theorem same_of_entries (hr : IsPower k r) (hr' : IsPower k r') (z : (r : k) = 0) (z' : (r' : k) = 0) {t : Frame k[ε] r r' I} {w}
    (e : t.map (fstHom k k k).toRingHom = w) (left : ∀ i ∉ insert 0 I, (w.A⁻¹.1 * t.A.1.map snd) i 0 = 0)
    (right : ∀ j ∈ I, (w.B⁻¹.1 * t.B.1.map snd) 0 j = 0) : (const _ w).Same t := by
  have frob {n K} (hn : IsPower k n) (z : (n : k) = 0) b c (h : ∀ u : Frame k[ε] r r' I, Keeps K ((mat u c)⁻¹.1 * (mat u b).1.map (· ^ n))) :
      Keeps K (rel (const _ w) t c).1 := by
    have : (mat t b).1.map (· ^ n) = (mat (const k[ε] w) b).1.map (· ^ n) := by
      rw [← e, mat_map, mat_map]; ext <;> simp [algebraMap_eq_inl, z]
    have h' := this ▸ h t
    obtain ⟨σ, hσ⟩ := hn k[ε]
    rw [hσ] at h h'
    let G := GeneralLinearGroup.map σ (mat (const k[ε] w) b)
    rw [show rel (const _ w) t c = (mat (const _ w) c)⁻¹ * G * ((mat t c)⁻¹ * G)⁻¹ by simp [rel, mul_assoc]]
    exact (h _).mul (.inv h')
  have a := frob hr' z' false true Frame.lower
  have b := frob hr z true false Frame.upper
  have zero c {i j} (n : i ≠ j) (h : ((mat w c)⁻¹.1 * (mat t c).1.map snd) i j = 0) : (rel (const _ w) t c).1 i j = 0 := by
    ext
    · have := congr($(rel_map (w := const _ w) (w' := t) (fstHom k k k).toRingHom c) i j)
      rw [e, const_map, show rel (const k w) w c = 1 from inv_mul_cancel _] at this
      simpa [n] using this.symm
    · rw [rel, mat_map, ← map_inv]
      simpa [-map_inv, -coe_units_inv, mul_apply, snd_sum, algebraMap_eq_inl] using h
  refine ⟨a, fun i n j m => ?_, fun i n j m => ?_, b⟩
  · obtain rfl | m := Finset.mem_insert.1 m
    exacts [zero true (by grind) (left i n), a i (by grind) j m]
  · obtain rfl | ne := eq_or_ne i 0
    exacts [zero false (by grind) (right j m), b i (by grind) j (by grind)]
end RamanujanBound.Gram

namespace RamanujanBound.Tube.Setup
open Gram RamanujanBound.Tube.Frame Variety DualNumber
variable {𝔖 : Setup} {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin (𝔖.m + 1)) 𝔖.F.K)} {I : Finset 𝔖.N}

theorem isPower_p : IsPower 𝔖.k 𝔖.F.p := have := 𝔖.F.charP_closed 𝔖.k; pow_one 𝔖.F.p ▸ isPower_pow _ 1
theorem isPower_r' : IsPower 𝔖.k 𝔖.r' := have := 𝔖.F.charP_closed 𝔖.k; isPower_pow _ _
theorem p_dvd_r' : 𝔖.F.p ∣ 𝔖.r' := dvd_pow_self _ (by omega)

namespace Carrier
variable (C : 𝔖.Carrier Γ) (P : 𝔖.Part I) {w w' : 𝔖.Frames I 𝔖.k}

theorem pt_pair_eq : C.unif.pt (P.pair w) = C.unif.pt (P.pair w') ↔ w.Same w' := by
  have := C.small
  refine .trans ⟨fun e => ?_, congrArg _⟩ P.pair_eq_iff
  obtain ⟨γ, m, e⟩ := C.unif.pt_eq.1 e
  rwa [Pair.LiesOnComponent₂.unique (z := P.pair w) (P.range_pair.1 ⟨w', e.symm⟩) (P.range_pair.1 ⟨w, (one_smul ..).symm⟩) m Γ.one_mem, one_smul] at e

theorem val_universal (f) : (C.val P (universal (k := 𝔖.k)) f).1 = (C.val P · f) :=
  funext fun w => by simpa using (C.val_map P (value w) universal f).symm.trans (congrArg (C.val P · f) (frameOf_value w))

open Classical in
def rescale (w w' : 𝔖.Frames I 𝔖.k) : AddChar C.X.G 𝔖.k :=
  if h : w.factor w' = 0 then 1 else ⟨fun g => (w.factor w' ^ (𝔖.m + 1)) ^ C.weight g, by simp, by simp [zpow_add₀, h]⟩

include P in
theorem rescale_apply (h : w.Same w') (g) : C.rescale w w' g = (w.factor w' ^ (𝔖.m + 1)) ^ C.weight g := by
  have : w.factor w' ≠ 0 := div_ne_zero (corner_ne P.zero (same_iff.1 h false)) (corner_ne P.zero (same_iff.1 h true))
  simp [rescale, this]

@[simps] def placing : C.X.Placing (funs 𝔖.k 𝔖.F.p 𝔖.r' I) where
  val w := C.val P w
  pt w := C.unif.pt (P.pair w)
  scale := C.rescale
  regular f := C.val_universal P f ▸ SetLike.coe_mem _
  mem_pt _ := C.mem_pt_pair P
  val_scale s e := by rw [pt_pair_eq] at e; rw [C.rescale_apply P e, C.val_same P s e]

theorem same_of_val {t : 𝔖.Frames I 𝔖.k[ε]} (e : t.map (TrivSqZeroExt.fstHom 𝔖.k 𝔖.k 𝔖.k).toRingHom = w)
    (z : ∀ s : C.X.Form, C.val P w s.val = 0 → C.val P t s.val = 0) : (const _ w).Same t := by
  have := 𝔖.F.charP_closed 𝔖.k
  have h j := C.independent P (w := w) (j := j) (u := fun i => if i ∈ Iᶜ then (w.A⁻¹.1 * t.A.1.map TrivSqZeroExt.snd) i 0 else 0)
    (v := fun i => if i ∈ I then (w.B⁻¹.1 * t.B.1.map TrivSqZeroExt.snd) 0 i else 0) fun s m => by
      simp only [ite_mul, zero_mul, Fintype.sum_ite_mem, ← C.val_tangent P s t e m, z s m, TrivSqZeroExt.snd_zero]
  have := P.zero
  refine same_of_entries isPower_p isPower_r' (by simp) (by simp) e (fun i n => ?_) fun j m => ?_
  · simpa only [show i ∈ Iᶜ by simp_all, ite_true] using (h i (by grind)).1
  · simpa only [m, ite_true] using (h j (by grind)).2

theorem embeds_placing : (C.placing P).Embeds := by
  refine ⟨C.pt_pair_eq P, fun {w θ} e z => C.same_of_val P (entry_ext (by simp [e, entry_universal])) fun s m => ?_⟩
  rw [C.val_map, ← z s m]; congr 1; exact Subtype.ext (C.val_universal P _)

theorem isAtlas_placing : (C.placing P).IsAtlas :=
  have := isDomain_functionRing (k := 𝔖.k) 𝔖.F 𝔖.p_mul_r' P.zero
  (C.embeds_placing P).isAtlas isPower_p isPower_r'

def derivs (w : 𝔖.Frames I 𝔖.k) : C.X.A →ₗ[𝔖.k] Bool × 𝔖.N → 𝔖.k := .pi fun c => cond c.1 (C.left P w c.2) (C.right P w c.2)

theorem leibniz_derivs : (C.placing P).Leibniz w (C.derivs P w) := fun a b => by ext ⟨_ | _, i⟩ <;> simp [derivs, left_mul, right_mul]

@[simp] theorem derivs_zero (f b) : C.derivs P w f (b, 0) = 0 := by cases b <;> simp [derivs]

theorem exists_derivs (w) {v : Bool × 𝔖.N → 𝔖.k} (z : ∀ b, v (b, 0) = 0) : ∃ f : C.X.Form, C.val P w f.val = 0 ∧ C.derivs P w f.val = v := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (C.leibniz_derivs P (w := w)).image v).1 fun l m => ?_
  obtain ⟨c, e⟩ : ∃ c : _ → 𝔖.k, ∀ v, l v = ∑ i, c i * v i := ⟨_, fun v => (l.pi_apply_eq_sum_univ v).trans (Finset.sum_congr rfl fun _ _ => mul_comm ..)⟩
  have h j := C.independent P (w := w) (j := j) (u := (c ⟨true, ·⟩)) (v := (c ⟨false, ·⟩)) fun s z => by
    simpa [e, Fintype.sum_prod_type, derivs] using (Submodule.mem_dualAnnihilator l).1 m _ ⟨s, z, rfl⟩
  refine (e v).trans (Finset.sum_eq_zero fun ⟨b, j⟩ _ => ?_)
  obtain rfl | n := eq_or_ne j 0
  · simp [z]
  · cases b <;> simp [h j n]

theorem mem_locally {J : Ideal C.X.A} (full : ∀ s : C.X.Form, (∀ w : 𝔖.Frames I 𝔖.k, C.val P w s.val = 0) → s.val ∈ J) {f : C.X.Form}
    (z : C.val P w f.val = 0) (d : ∀ i, C.derivs P w f.val (i ∉ I, i) = 0) :
    f.val ∈ (C.unif.pt (P.pair w)).locally (J ⊔ (C.unif.pt (P.pair w)).ideal ^ 2) := (C.isAtlas_placing P).mem_locally full fun θ e => by
  ext
  · exact (e _).trans z
  rw [show (C.placing P).hom f.val = _ from Subtype.ext (C.val_universal P _).symm, ← C.val_map,
    C.val_tangent P f _ (entry_ext (by simp [e, entry_universal])) z, Finset.sum_eq_zero, Finset.sum_eq_zero]
  · simp
  all_goals exact fun i m => mul_eq_zero_of_right _ (by have := d i; simp_all [derivs])
end Carrier
end RamanujanBound.Tube.Setup
