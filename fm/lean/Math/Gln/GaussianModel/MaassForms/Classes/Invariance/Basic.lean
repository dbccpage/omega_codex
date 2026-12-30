import Gln.GaussianModel.MaassForms.Classes.Invariance.Defs
import Gln.GaussianModel.MaassForms.Classes.Invariance.CellImages
import Gln.GaussianModel.MaassForms.Classes.Invariance.EffectiveClasses
import Gln.GaussianModel.MaassForms.Classes.FixedSystems.Degree

noncomputable section
namespace Maass
open GaussianFoundations GaussianFoundations.Galois Filter Topology Varieties Function

theorem Invariance.incl_map {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {k F : SubField Ω} {k' : SubField Ω'} {X Y : Sys Ω} {ε} (h : Sys.Incl k ε X Y)
    (σ : PartialFieldEmb F Ω') (le : k ≤ F) (into : ∀ K : Ω.Sub Unit, k K → k' (σ K)) (x : X.Over k F) (y : Y.Over k F) :
    Sys.Incl k' ε (X.map σ.toPPoint) (Y.map σ.toPPoint) := by
  obtain ⟨Q, N, A, M, B, q, z, e, rfl, l, d, s⟩ := h
  have o : (sys Q ⊥).Over k F := Sys.over_const q z
  obtain ⟨n, a, -⟩ := Sys.over_sys.1 (e ▸ x.mul o); obtain ⟨m, b, -⟩ := Sys.over_sys.1 y
  have n := le n; have m := le m
  refine ⟨σ Q, σ N, σ A, σ M, σ B, into _ q, by rwa [Ne, ← rk_eq_zero, σ.rk_eq (le q), rk_eq_zero], ?_, (Sys.map_sys σ.toPPoint m b).symm, σ.mono n m l, ?_⟩
  · simpa [Sys.map_mul _ le x o, Sys.map_sys, n, a, le q] using congrArg (Sys.map σ.toPPoint) e
  rw [Sys.rank_map σ le y, ← σ.map_inf n a, ← σ.map_inf n b, ← σ.map_sup n b, σ.dist_eq (F.inf n a) (F.inf n b), σ.exc_apply_apply m (F.sup n b)]
  exact ⟨d, s⟩

namespace Products
variable {I : Type} {Ω Ω' : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] [∀ n, Tensor (Ω' n)] [∀ n, Complete (Ω' n)] {ι ι' κ α : Type}
  [Fintype ι] [Fintype ι'] [Fintype κ] {𝓥 : Products Ω ι} {𝓦 : Products Ω' ι'} {e : ι ↪ ι'} {s a : ι → ℝ} {X Y : ∀ n, Sys (Ω n)} {R : Set ι} {i : ι}

theorem From.tilt_eq (h : 𝓥.From R X) (m : i ∉ R) (Λ : ℕ) : 𝓥.out.tilt X i Λ = 0 := by
  refine (𝓥.out.lim_congr (Eventually.mono h fun n x => div_eq_zero_iff.2 (.inl ?_))).trans (Varieties.lim_const _ 0)
  have a := Class.inf _ ((𝓥.term n).const_le_fieldOn R x.source) x.kernel
  have f := (𝓥.term n).fieldOn_le R a; have v := (𝓥.term n).isVar i
  have z := mul_nonneg Λ.cast_nonneg (𝓥.unit_pos n).le
  refine (Height.tilt_nonneg _ _ z).antisymm' (div_nonpos_of_nonpos_of_nonneg ?_ x.pos.le)
  exact (tiltHt_le_ht z ((v.bdl_iff f).2 ((𝓥.term n).var_bdl_of_notMem a m))).trans_eq ((v.ht_eq f).trans ((𝓥.term n).ht_eq_zero a m))

theorem From.cls_mem_off (h : 𝓥.From R X) (m : i ∉ R) : 𝓥.out.cls X ∈ 𝓥.out.off i :=
  have : Nonempty ι := ⟨i⟩; Varieties.cls_mem_off (by simp [Varieties.deg, h.tilt_eq m])

private theorem moves (o : 𝓥.out.Over X) : (𝓥.out.Rational X ∧ ∀ i, 𝓥.out.deg X i ≤ a i) ↔ ∀ i, ∀ ε > 0, ∀ᶠ n in 𝓥.𝒰, ∃ B, ((𝓥.term n).var i).Subbundle₃ B ∧
    dist B ((X n).source ⊓ (X n).kernel) ≤ ε * (X n).rank ∧ (𝓥.term n).ht i B ≤ (a i + ε) * 𝓥.unit n * (X n).rank := by
  simpa [Sys.rank] using 𝓥.rational_iff_moves (N := fun n => (X n).source) (A := fun n => (X n).kernel) (a := a) (by simpa)

namespace Hom
variable (f : 𝓥.Hom 𝓦 e s)
include f

theorem slow_eq : 𝓦.out.slow = 𝓥.out.slow := by simp [Varieties.slow, f.filter_eq]

theorem eventually {p : I → Prop} (h : ∀ᶠ n in 𝓥.𝒰, p n) : ∀ᶠ n in 𝓦.𝒰, p n := f.filter_eq ▸ h

theorem pos (i) : 0 < s i :=
  let n := (nonempty_of_neBot (𝓥.𝒰 : Filter I)).some
  pos_of_mul_pos_left (f.scale_eq n i ▸ mul_pos ((f.term n).pos i) (𝓥.unit_pos n)) (𝓦.unit_pos n).le

def rescale (k : I → ℕ) : (𝓥.scale k).Hom (𝓦.scale k) e s := ⟨f.term, f.filter_eq, fun n i => by simp [← mul_assoc, f.scale_eq]⟩

@[simp] theorem rescale_sys (k) : (f.rescale k).sys = f.sys := rfl

@[simp] theorem sys_one : f.sys 1 = 1 := funext fun n => (f.term n).sys_one

theorem sys_mul (x : 𝓥.out.Over X) (y : 𝓥.out.Over Y) : ∀ᶠ n in 𝓦.𝒰, f.sys (X * Y) n = (f.sys X * f.sys Y) n :=
  f.eventually (by filter_upwards [x, y] with n using (f.term n).sys_mul)

theorem sys_pows (x : 𝓥.out.Over X) (k : I → ℕ) : ∀ᶠ n in 𝓦.𝒰, f.sys (fun n => X n ^ k n) n = f.sys X n ^ k n :=
  f.eventually (by filter_upwards [x] with n x using (f.term n).sys_pow x _)

theorem over_sys (x : 𝓥.out.Over X) : 𝓦.out.Over (f.sys X) := f.eventually (Eventually.mono x fun n => (f.term n).over_sys)

theorem from_sys (x : 𝓥.From R X) : 𝓦.From (e '' R) (f.sys X) := f.eventually (Eventually.mono x fun n => (f.term n).overOn)

theorem deg_eq_zero {j} (x : 𝓥.out.Over X) (h : j ∉ Set.range e) : 𝓦.out.deg (f.sys X) j = 0 := by
  simp [Varieties.deg, (f.from_sys (R := .univ) x).tilt_eq (i := j) (by simpa using h)]

theorem rational (x : 𝓥.out.Rational X) : 𝓦.out.Rational (f.sys X) := by
  refine ((𝓦.rational_iff_moves (a := extend e (s * 𝓥.out.deg X) 0) (f.over_sys x.over)).2 fun j ε p => f.eventually ?_).1
  by_cases m : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := m
    have z := f.pos i
    filter_upwards [(moves x.over).1 ⟨x, fun _ => le_rfl⟩ i (min ε (ε / s i)) (by positivity), x.over] with n ⟨B, b, d, h⟩ o
    have a := (𝓥.term n).const_le o.source; have k : (𝓥.term n).field _ := o.kernel; have c : (𝓥.term n).field B := (𝓥.term n).var_field i ▸ b.1
    have := o.pos; have := 𝓥.unit_pos n; have := (f.term n).pos i
    simp only [PartialFieldEmb.toPPoint_apply, (f.term n).emb.exc_apply_apply a k, ← (f.term n).emb.map_inf a k]
    refine ⟨_, ((f.term n).var_finiteHeight_emb_iff i c).2 b, by grw [(f.term n).emb.dist_eq c (Class.inf _ a k), d, min_le_left]; rfl, ?_⟩
    grw [(f.term n).ht_eq i c, h, min_le_right, e.injective.extend_apply, eq_div_of_mul_eq (𝓥.unit_pos n).ne' (f.scale_eq n i), Pi.mul_apply]
    exact le_of_eq (by field_simp; rfl)
  · filter_upwards [x.over] with n o
    obtain ⟨a, k, r⟩ := Sys.over_sys.1 ((f.term n).overOn (R := .univ) o)
    have b := Class.inf _ (Product.const_le_fieldOn _ _ a) k; have := 𝓦.unit_pos n
    exact ⟨_, Product.var_bdl_of_notMem _ b (by simpa using m), by rw [dist_self]; positivity,
      by rw [Product.ht_eq_zero _ b (by simpa using m), extend_apply' _ _ _ m, Pi.zero_apply]; positivity⟩

theorem even (x : 𝓥.out.Even X a) : 𝓦.out.Even (f.sys X) (Function.extend e (s * a) 0) := by
  refine ⟨f.over_sys x.over, fun j ε p => f.eventually ?_⟩
  by_cases m : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := m
    have z := f.pos i
    filter_upwards [x.even i (min ε (ε / s i)) (by positivity), x.over] with n h o
    have := (f.term n).even o (h.mono (mul_le_mul_of_nonneg_right inf_le_right (𝓥.unit_pos n).le) inf_le_left)
    simp only [out_unit, mul_left_comm (f.scale n i), f.scale_eq] at this
    rw [e.injective.extend_apply, Pi.mul_apply, mul_assoc, mul_left_comm]
    rwa [← mul_assoc (ε / _), div_mul_cancel₀ _ z.ne'] at this
  · filter_upwards [x.over] with n o
    rw [extend_apply' _ _ _ m, Pi.zero_apply, zero_mul]
    exact Product.even_of_const (((f.term n).overOn (R := .univ) o).mono le_rfl (Product.fieldOn_mono _ (by simpa using m))) (mul_pos p (𝓦.unit_pos n)).le p.le

theorem box (x : 𝓥.out.Box X a) : 𝓦.out.Box (f.sys X) (Function.extend e (s * a) 0) := by
  classical
  obtain ⟨V, v, h⟩ := x.exists_factors
  let L : (ι → ℝ) →ₗ[ℝ] ι' → ℝ := ExtendByZero.linearMap ℝ e ∘ₗ LinearMap.mulLeft ℝ s
  have b (t : Finset ι) : 𝓦.out.Box (∏ i ∈ t, f.sys (V i)) (L (∑ i ∈ t, Pi.single i (a i))) := by
    induction t using Finset.induction with
    | empty => simpa using Box.one
    | insert i t n h =>
      rw [Finset.prod_insert n, Finset.sum_insert n, map_add]
      refine ((f.even (v i)).box (i := e i) fun j ne => ?_).mul h
      by_cases m : ∃ i, e i = j
      · obtain ⟨k, rfl⟩ := m; simp [e.injective.extend_apply, e.injective.ne_iff.1 ne]
      · exact extend_apply' _ _ _ m
  have b := b .univ; rw [Finset.univ_sum_single] at b
  intro ε p
  filter_upwards [b ε p, f.eventually h, f.eventually (eventually_all.2 fun i => (v i).over)] with n ⟨W, w, q⟩ h o
  exact ⟨W, w, by rw [q, sys, ← h, (f.term n).sys_prod fun i _ => o i, Finset.prod_apply]; rfl⟩

theorem incl (h : 𝓥.out.Incl X Y) (x : 𝓥.out.Over X) (y : 𝓥.out.Over Y) : 𝓦.out.Incl (f.sys X) (f.sys Y) := fun ε p => f.eventually <| by
  filter_upwards [h ε p, x, y] with n h using Invariance.incl_map h (f.term n).emb (Product.const_le _) fun _ => (f.term n).const

theorem cls_mul (x : 𝓥.out.Rational X) (y : 𝓥.out.Rational Y) : 𝓦.out.cls (f.sys (X * Y)) = 𝓦.out.cls (f.sys X) + 𝓦.out.cls (f.sys Y) :=
  (cls_congr (f.sys_mul x.over y.over)).trans (Varieties.cls_mul (f.rational x) (f.rational y))

theorem cls_pow (x : 𝓥.out.Rational X) (m : ℕ) : 𝓦.out.cls (f.sys (X ^ m)) = (m : ℝ) • 𝓦.out.cls (f.sys X) :=
  (cls_congr (f.sys_pows x.over fun _ => m)).trans (Varieties.cls_pow (f.rational x) m)

theorem cls_box (x : 𝓥.out.Box X a) : 𝓦.out.cls (f.sys X) = ∑ i, (s i * a i) • 𝓦.out.ruling (e i) :=
  (f.box x).cls_eq.trans (Fintype.sum_of_injective e e.injective _ _ (fun j m => by simp [extend_apply' _ _ _ m]) (by simp [e.injective.extend_apply])).symm

theorem up_cls (x : 𝓥.out.Rational X) : ∀ᶠ k in 𝓥.out.slow, 𝓦.out.up k (𝓦.out.cls (f.sys X)) = (𝓦.out.scale k).cls (f.sys fun n => X n ^ k n) :=
  f.slow_eq ▸ (Varieties.up_cls (f.rational x)).mono fun k h => h.trans (cls_congr (𝓕 := 𝓦.out.scale k) (f.sys_pows x.over k)).symm

end Hom

variable (𝓥) in
abbrev overOthers (t : κ ↪ ι) : Products Ω κ := 𝓥.on fun n => (𝓥.term n).fibre t

theorem over_overOthers (t : κ ↪ ι) (x : 𝓥.out.Over X) : (𝓥.overOthers t).out.Over X :=
  Eventually.mono x fun n x => x.mono (Product.const_le_fieldOn ..) ((𝓥.term n).fibre_field t).ge

theorem rational_overOthers (t : κ ↪ ι) (x : 𝓥.out.Rational X) : (𝓥.overOthers t).out.Rational X :=
  ((moves (a := fun i => 𝓥.out.deg X (t i)) (over_overOthers t x.over)).2 fun i ε p =>
    ((moves x.over).1 ⟨x, fun _ => le_rfl⟩ (t i) ε p).mono fun n h => by simp only [Product.ht, ← (𝓥.term n).fibre_var t i] at h; exact h).1

theorem incl_overOthers (t : κ ↪ ι) (h : 𝓥.out.Incl X Y) : (𝓥.overOthers t).out.Incl X Y := fun ε p =>
  (h ε p).mono fun _ ⟨Q, N, A, M, B, q, h⟩ => ⟨Q, N, A, M, B, Product.const_le_fieldOn _ _ q, h⟩

end Products
end Maass
