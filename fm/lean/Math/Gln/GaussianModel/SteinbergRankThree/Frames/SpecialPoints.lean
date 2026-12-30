import Gln.GaussianModel.SteinbergRankThree.Frames.Model
import Gln.GaussianModel.SteinbergRankThree.Shimura.SpecialPoints.PairAction
import Gln.GaussianModel.SteinbergRankThree.Surface.RigidPoints.Defs
noncomputable section
namespace SteinbergRankThree
open GaussianFoundations Maass Filter Topology

namespace Rigidity
open Ideles (Adele)
variable {I : Type*} {l : Filter I}

theorem tendsto_root {A : Type*} [NormedField A] {w a b c : I → A} (e : ∀ᶠ i in l, w i ^ 3 = a i * w i ^ 2 + b i * w i + c i)
    (p : Tendsto a l (𝓝 0)) (q : Tendsto b l (𝓝 0)) (r : Tendsto c l (𝓝 0)) : Tendsto w l (𝓝 0) := by
  simp only [Metric.tendsto_nhds, dist_zero_right] at *
  intro ε z
  filter_upwards [e, p (ε / 3) (by positivity), q (ε ^ 2 / 3) (by positivity), r (ε ^ 3 / 3) (by positivity)] with i e p q r
  by_contra! h
  have n : ‖w i ^ 3‖ ≤ ‖a i * w i ^ 2‖ + ‖b i * w i‖ + ‖c i‖ := e ▸ norm_add₃_le
  simp only [norm_mul, norm_pow] at n
  grw [h] at p q r
  grw [p.le, q.le] at n
  linarith

theorem norm_root_le {A : Type*} [NormedField A] [IsUltrametricDist A] {w a b c : A} {t : ℝ} (e : w ^ 3 = a * w ^ 2 + b * w + c)
    (p : ‖a‖ ≤ t) (q : ‖b‖ ≤ t ^ 2) (r : ‖c‖ ≤ t ^ 3) : ‖w‖ ≤ t := by
  by_contra! h
  have z := (norm_nonneg _).trans p
  have o := z.trans_lt h
  have add {u v : A} (x : ‖u‖ < ‖w‖ ^ 3) (y : ‖v‖ < ‖w‖ ^ 3) := (IsUltrametricDist.norm_add_le_max u v).trans_lt (max_lt x y)
  refine (add (add ?_ ?_) (r.trans_lt (by gcongr))).ne ((congrArg _ e.symm).trans (norm_pow w 3))
  · grw [norm_mul, norm_pow, p, pow_succ' _ 2]; gcongr
  · grw [norm_mul, q, pow_succ _ 2]; gcongr

theorem tendsto_adele {K : Type} [Field K] [NumberField K] {w a b c : I → Adele K} (e : ∀ᶠ i in l, w i ^ 3 = a i * w i ^ 2 + b i * w i + c i)
    (p : Tendsto a l (𝓝 0)) (q : Tendsto b l (𝓝 0)) (r : Tendsto c l (𝓝 0)) : Tendsto w l (𝓝 0) := by
  classical
  have k {A : Type} [NormedField A] (f : NumberField.mixedEmbedding.mixedSpace K →+* A) (h : Continuous f) :
      Tendsto (fun i => f (Ideles.arch (w i))) l (𝓝 0) :=
    have t : Tendsto (fun z : Adele K => f (Ideles.arch z)) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    tendsto_root (e.mono fun i e => by simpa using congr(f (Ideles.arch $e))) (t.comp p) (t.comp q) (t.comp r)
  have t : Tendsto (fun i => Ideles.arch (w i)) l (𝓝 0) := (Prod.tendsto_iff ..).2
    ⟨tendsto_pi_nhds.2 fun v => k ((Pi.evalRingHom _ v).comp (.fst ..)) ((continuous_apply v).comp continuous_fst),
      tendsto_pi_nhds.2 fun v => k ((Pi.evalRingHom _ v).comp (.snd ..)) ((continuous_apply v).comp continuous_snd)⟩
  rw [Ideles.hasBasis_small.tendsto_right_iff] at p q r ⊢
  intro N n
  filter_upwards [e, p N n, q _ (pow_ne_zero 2 n), r _ (pow_ne_zero 3 n), Metric.tendsto_nhds.1 t (N : ℝ)⁻¹ (by positivity)] with i e p q r t
  exact ⟨by simpa using t.le, fun v => norm_root_le (b := Ideles.ev v (b i)) (c := Ideles.ev v (c i)) (by simpa using congr(Ideles.ev v $e)) (p.2 v)
    (by simpa using q.2 v) (by simpa using r.2 v)⟩

variable [Datum] {x : Special} {δ : Dˣ}

theorem reducedTrace_conj_pow (g : Addrˣ) (w : Addr) (n : ℕ) : trd ((g.1 * w * g⁻¹.1) ^ n) = trd (w ^ n) := by
  rw [Units.conj_pow, reducedTrace_comm]; simp

theorem tendsto_of_conj {w : I → Addr} {g : I → Addrˣ} (c : ∀ᶠ i in l, ∀ a, Commute (w i) (addr (x.incl a)))
    (t : Tendsto (fun i => g i * w i * (g i)⁻¹.1) l (𝓝 0)) : Tendsto w l (𝓝 0) := by
  have k (f : Addr → Scal) (h : Continuous f) (z : f 0 = 0) (e : ∀ i, f (g i * w i * (g i)⁻¹.1) = f (w i)) :
      ∃ a : I → Away x.prime, (∀ i, x.away (a i) = algebraMap Scal Addr (f (w i))) ∧ Tendsto (fun i => (a i).adele) l (𝓝 0) := by
    choose a k using fun i => x.exists_away_eq fun _ => Algebra.commute_algebraMap_left (f (w i)) _
    refine ⟨a, k, (Away.continuous_adele.tendsto' 0 0 (map_zero _)).comp (x.isClosedEmbedding_away.tendsto_nhds_iff.2 ?_)⟩
    simpa only [Function.comp_def, k, e, z, map_zero] using (((continuous_algebraMap Scal Addr).comp h).tendsto 0).comp t
  have one (i) : trd ((g i).1 * w i * (g i)⁻¹.1) = trd (w i) := by simpa using reducedTrace_conj_pow (g i) (w i) 1
  obtain ⟨a, ea, p⟩ := k trd continuous_reducedTrace (by simp) one
  obtain ⟨b, eb, q⟩ := k (-reducedMiddleCoeff ·) (by fun_prop) (by simp [reducedMiddleCoeff]) (by simp [reducedMiddleCoeff, one, reducedTrace_conj_pow])
  obtain ⟨d, ed, r⟩ := k reducedNorm₂ continuous_reducedNorm₂ (by simp) (by simp only [reducedNorm_apply, one, reducedTrace_conj_pow, implies_true])
  obtain rfl | _ := l.eq_or_neBot
  · exact tendsto_bot
  obtain ⟨u, e⟩ := (c.mono fun _ => x.exists_away_eq).choice
  have s := tendsto_adele (w := fun i => (u i).adele) (e.mono fun i e => by
    have : u i ^ 3 = a i * u i ^ 2 + b i * u i + d i := x.isClosedEmbedding_away.injective
      (by simpa [e, ea, eb, ed, Algebra.smul_def, sub_eq_add_neg] using (w i).cube)
    simpa only [pow_three, sq, map_add, map_mul] using congr(Away.adele $this)) p q r
  exact ((Continuous.tendsto' (f := fun z => x.away (Away.proj _ z)) (by fun_prop) 0 0 (by simp)).comp s).congr' (e.mono (by simp))

theorem commute_incl (m : δ.1 ∈ x.pt.field) (n : δ.1 ∉ (⊥ : Subalgebra E D)) {w : Addr} (c : Commute w (addr δ)) (a) : Commute w (addr (x.incl a)) := by
  have h := (Half.Hs.adjoin_eq_field m n).ge (x.incl_mem a)
  generalize x.incl a = b at h
  induction h using Algebra.adjoin_induction with
  | mem _ e => exact e ▸ c
  | algebraMap r => rw [Alg.of_algebraMap]; exact Algebra.commute_algebraMap_right ..
  | add _ _ _ _ u v => rw [map_add]; exact u.add_right v
  | mul _ _ _ _ u v => rw [map_mul]; exact u.mul_right v

theorem commute_of_fixed (m : δ.1 ∈ x.pt.field) {d : Gt} (f : toGt δ • d • x.point = d • x.point) (t : trd d.1.1 ≠ 0) : Commute d.1.1 (addr δ) := by
  obtain ⟨ε, n, e⟩ := (x.smul_point_eq_iff (g := d⁻¹ * (toGt δ * d))).1 (by simp [mul_smul, f])
  have e : d.1.1 * addr ε = addr δ * d.1.1 := congr($(eq_inv_mul_iff_mul_eq.1 e).1.1)
  obtain ⟨a, p⟩ := x.exists_incl m
  obtain ⟨b, q⟩ := x.exists_incl n
  rw [← p, ← q] at e
  obtain rfl | z := eq_or_ne a b
  · exact p ▸ e
  have k (c) : trd (addr (x.incl (c * a - b * c)) * d.1.1) = 0 := by
    simp only [map_sub, map_mul, sub_mul, mul_assoc]
    rw [← e, reducedTrace_comm (addr (x.incl b)), mul_assoc, sub_self]
  have := k (a - b)⁻¹
  rw [mul_comm b, ← mul_sub, inv_mul_cancel₀ (sub_ne_zero.2 z)] at this
  exact (t (by simpa using this)).elim

theorem tendsto_of_fixed (m : δ.1 ∈ x.pt.field) (n : δ.1 ∉ (⊥ : Subalgebra E D)) {g d : I → Gt}
    (f : ∀ᶠ i in l, toGt δ • d i • x.point = d i • x.point) (t : Tendsto (fun i => g i * d i * (g i)⁻¹) l (𝓝 1)) : Tendsto d l (𝓝 1) := by
  have v : Tendsto (fun d : Gt => d.1.1) (𝓝 1) (𝓝 1) := Continuous.tendsto' (by fun_prop) _ _ rfl
  have k {d : I → Gt} (c : ∀ᶠ i in l, Commute (d i).1.1 (addr δ)) (t : Tendsto (fun i => g i * d i * (g i)⁻¹) l (𝓝 1)) :
      Tendsto (fun i => (d i).1.1) l (𝓝 1) :=
    tendsto_sub_nhds_zero_iff.1 (tendsto_of_conj (g := fun i => (g i).1) (c.mono fun i c => commute_incl m n (c.sub_left (.one_left _)))
      (by simpa [mul_sub, sub_mul] using (v.comp t).sub_const 1))
  have z : trd (1 : Addr) ≠ 0 := by rw [reducedTrace_one₂, ← map_ofNat (algebraMap E Scal)]; exact (map_ne_zero _).2 three_ne_zero
  have c : ∀ᶠ i in l, Commute (d i).1.1 (addr δ) := by
    filter_upwards [f, ((continuous_reducedTrace.tendsto 1).comp (v.comp t)).eventually_ne z] with i f z
    exact commute_of_fixed m f (by simpa [reducedTrace_comm _ (g i).1⁻¹.1] using z)
  refine tendsto_subtype_rng.2 (Units.isEmbedding_embedProduct.tendsto_nhds_iff.2 ((k c t).prodMk_nhds ?_))
  exact (MulOpposite.continuous_op.tendsto _).comp (k (d := fun i => (d i)⁻¹) (c.mono fun _ => Commute.units_inv_left) (by simpa [mul_assoc] using t.inv))

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {P : Type} [MulAction 𝔾 P] {S : Surface Ω 𝔾 P}

theorem rigid_cm (m : δ.1 ∈ x.pt.field) (n : δ.1 ∉ (⊥ : Subalgebra E D)) (cm : CMPoint →[𝔾] P)
    (s : ∀ {y : CMPoint} {g : 𝔾}, g • y ≠ y → S.Apart (cm y) (cm (g • y))) (h : 𝔾) : S.Rigid (h * toGt δ * h⁻¹) (cm (h • x.point)) := by
  refine ⟨?_, fun V₀ v => ?_⟩
  · rw [← map_smul, mul_smul, mul_smul, inv_smul_smul, x.smul_point_eq_iff.2 ⟨δ, m, rfl⟩]
  have t := tendsto_of_fixed (g := fun p : Gt × Gt => p.1 * h) (d := fun p => h⁻¹ * p.2 * h) (l := comap (fun p => p.1 * p.2 * p.1⁻¹) (𝓝 1) ⊓ 𝓟 _) m n
    (mem_inf_of_right (mem_principal_self _)) (tendsto_inf_left (tendsto_comap.congr fun p => by group))
  obtain ⟨V, o, k⟩ := mem_inf_principal.1 ((Continuous.tendsto' (f := fun d : Gt => h * d * h⁻¹) (by fun_prop) 1 1 (by simp)).comp t v)
  refine ⟨V, o, fun g d a b => ?_⟩
  simp only [← map_smul]
  refine s fun e => b ?_
  simpa [mul_assoc] using k (a := (g, d)) a (by simpa [mul_smul] using congr(h⁻¹ • $e))

end Rigidity

variable [Datum] {Z : Flow} {Ω : Lin} [Tensor Ω] [Complete Ω] {W : Weil Z} {P : Type} [MulAction 𝔾 P] {S : Surface Ω 𝔾 P}

theorem Weil.Moves.exists_rigid {φ y y'} (h : W.Moves φ y y') (cm : CMPoint →[𝔾] P)
    (s : ∀ {y : CMPoint} {g : 𝔾}, g • y ≠ y → ∀ T ∈ S.frames, ∀ᶠ α in thin 𝔾, T.K (cm y) α ⊔ T.K (cm (g • y)) α = T.space) :
    ∃ γ, S.Rigid γ (cm y) ∧ S.Rigid ((scaling φ).aut γ) (cm y') := by
  obtain ⟨x, g, g', t, rfl, rfl, -, e⟩ := h
  obtain ⟨a, n, -⟩ := x.exists_generator
  obtain ⟨T, m, -⟩ := S.exists_frame one_pos
  let δ := Units.mk0 (x.incl a) fun z => n (z ▸ zero_mem _)
  have r := Rigidity.rigid_cm (δ := δ) (x.incl_mem a) n cm fun z => ⟨T, m, s z T m⟩
  have c : Commute (x.idele t) (unitAddr δ) := .units_of_val (by simpa [δ] using (Commute.all (Away.proj _ t.1) (algebraMap _ _ a)).map x.away)
  refine ⟨_, r g, ?_⟩
  convert r g' using 1
  refine Subtype.ext (show φ.2⁻¹ * (g.1 * unitAddr δ * g.1⁻¹) * φ.2⁻¹⁻¹ = g'.1 * unitAddr δ * g'.1⁻¹ from ?_)
  rw [eq_inv_mul_iff_mul_eq.2 e]
  conv_lhs => rw [← c.mul_inv_cancel]
  group

end SteinbergRankThree
