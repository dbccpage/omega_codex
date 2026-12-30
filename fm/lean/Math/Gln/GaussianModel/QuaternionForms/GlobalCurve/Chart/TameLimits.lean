import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.Defs
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.LinearFunctional

noncomputable section
namespace QuaternionForms.Global.Charts
open GaussianFoundations.Laurent Set Function MulOpposite Filter Topology
open GaussianFoundations (Flow)
open scoped ENNReal
variable {L k M : Type} [CField L] [OpField k] [AddCommGroup M] {Z : Flow} {α : Translations L Z}
  {γ δ : Type*} [MulAction 𝔖 γ] [MulAction 𝔖 δ] {z : γ} {w : δ}

theorem exists_countable [Module kᵐᵒᵖ M] {s t : Set M} (c : t.Countable) (l : s ⊆ Submodule.span kᵐᵒᵖ t) :
    ∃ u ⊆ s, u.Countable ∧ s ⊆ Rk.closure (Submodule.span kᵐᵒᵖ u) := by
  have := (countable_ofPred_finite_subset c).to_subtype
  have (F : {F | F.Finite ∧ F ⊆ t}) (n : ℕ) : ∃ u ⊆ s, u.Finite ∧ Rk (.span kᵐᵒᵖ (s ∩ Submodule.span kᵐᵒᵖ F.1)) (.span _ u) ≤ (n : ℝ≥0∞)⁻¹ := by
    obtain ⟨_, l, ⟨v, rfl⟩, o⟩ := Rk.exists_fg_near (X := .span kᵐᵒᵖ (s ∩ Submodule.span kᵐᵒᵖ F.1)) (ε := (n : ℝ≥0∞)⁻¹)
      (Rk.ne_top_of_le (Rk_ne_top (Submodule.fg_span F.2.1) ⊥) (Submodule.span_le.2 inter_subset_right) le_rfl) (by simp)
    obtain ⟨u, a, b⟩ := Submodule.subset_span_finite_of_subset_span (Submodule.span_le.1 l)
    exact ⟨u, a.trans inter_subset_left, u.finite_toSet, (Rk.anti_right (by simpa [Submodule.span_le])).trans o.le⟩
  choose u a b o using this
  refine ⟨⋃ F, ⋃ n, u F n, iUnion₂_subset a, countable_iUnion fun F => countable_iUnion fun n => (b F n).countable, fun x m => mem_cl.2 ?_⟩
  obtain ⟨F, f, n⟩ := Submodule.mem_span_finite_of_mem_span (l m)
  refine le_zero_iff.1 (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun i => le_trans ?_ (o ⟨F, F.finite_toSet, f⟩ i))
  exact Rk.mono (Submodule.span_mono (singleton_subset_iff.2 ⟨m, n⟩)) (Submodule.span_mono (subset_iUnion₂ (s := u) ..))

theorem rk_of_fresh [Module kᵐᵒᵖ M] [DistribMulAction 𝔖 M] {ι : Type*} [MulAction 𝔖 ι] [Nominal ι] {P : ι → M → Prop} {N : Submodule kᵐᵒᵖ M}
    (compat : ∀ (g : 𝔖) (a : k) (x : M), g • op a • x = op (g • a) • g • x)
    (small : ∃ s : Set M, s.Countable ∧ ∀ i x, P i x → x ∈ Submodule.span kᵐᵒᵖ s) (p : w ⫫ z)
    (inv : ∀ g : 𝔖, g • w = w → ∀ i x, P i x → P (g • i) (g • x)) (h : ∀ i x, P i x → i ⫫ z → x ∈ N) {i x} (m : P i x) :
    Rk (kᵐᵒᵖ ∙ x) N = 0 := by
  obtain ⟨t, c, l⟩ := small
  obtain ⟨u, s, c, d⟩ := exists_countable (s := {x | ∃ i, P i x}) c fun x ⟨i, m⟩ => l i x m
  have := c.to_subtype
  choose I o using fun x : u => s x.2
  obtain ⟨g, e, a⟩ := p.exists_copy I
  have into {y} (m : y ∈ Submodule.span kᵐᵒᵖ u) : g • y ∈ N := by
    induction m using Submodule.span_induction with
    | mem y m => exact h _ _ (inv g e _ _ (o ⟨y, m⟩)) (a.apply _)
    | zero => simp
    | add _ _ _ _ a b => simpa using add_mem a b
    | smul b y _ m => rw [← op_unop b, compat]; exact N.smul_mem _ m
  refine mem_cl.1 (mem_cl_iff.2 fun ε p => ?_)
  obtain ⟨q, l, n⟩ := mem_cl_iff.1 (d ⟨_, inv g⁻¹ (inv_smul_eq_iff.2 e.symm) _ _ m⟩) ε p
  exact ⟨g • q, by rwa [← smul_one g, ← smul_sub, rank_smul], by simpa [compat] using into n⟩

theorem linear_of_add {μ : ℝ → ℝ≥0∞} (zero : μ 0 = 0) (add : ∀ s t, 0 ≤ s → 0 ≤ t → s + t ≤ 1 → μ (s + t) = μ s + μ t) {t} (a : 0 ≤ t) (b : t ≤ 1) :
    μ t = .ofReal t * μ 1 := by
  have mono {s t} (a : 0 ≤ s) (l : s ≤ t) (b : t ≤ 1) : μ s ≤ μ t := by
    rw [← add_sub_cancel s t, add _ _ a (by linarith) (by linarith)]; exact le_self_add
  have mul {s : ℝ} (a : 0 ≤ s) (n : ℕ) (l : n * s ≤ 1) : μ (n * s) = n * μ s := by
    induction n with
    | zero => simpa
    | succ n i => push_cast at *; rw [add_one_mul, add _ _ (by positivity) a (by linarith), i (by linarith), add_one_mul]
  have rat (r : ℚ) (a : (0 : ℝ) ≤ r) (b : (r : ℝ) ≤ 1) : μ r = .ofReal r * μ 1 := by
    obtain ⟨n, e⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 (mod_cast a))
    have d : (r.den : ℝ) * (r.den : ℝ)⁻¹ = 1 := by simp
    have q : (r : ℝ) = n * (r.den : ℝ)⁻¹ := by simp [Rat.cast_def, e, div_eq_mul_inv]
    rw [← d, mul (by simp) _ d.le, ← mul_assoc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul a, q, mul (by simp) _ (q ▸ b)]; simp
  obtain rfl | a' := a.eq_or_lt
  · simpa
  obtain rfl | b' := b.eq_or_lt
  · simp
  refine (ENNReal.le_mul_of_forall_lt (by simp [a']) (by simp) fun x l y m => ?_).antisymm (ENNReal.mul_le_of_forall_lt fun x l y m => ?_)
  · obtain ⟨r, n, u, v⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (lt_min l (ENNReal.ofReal_lt_one.2 b'))
    have o := (ENNReal.ofReal_lt_one.1 (lt_min_iff.1 v).2).le
    exact (mono a (ENNReal.ofReal_lt_ofReal_iff'.1 u).1.le o).trans ((rat r (mod_cast n) o).trans_le (mul_le_mul' (lt_min_iff.1 v).1.le m.le))
  · obtain ⟨r, n, u, v⟩ := ENNReal.lt_iff_exists_rat_btwn.1 l
    have o := (ENNReal.ofReal_lt_ofReal_iff'.1 v).1.le
    exact (mul_le_mul' u.le m.le).trans ((rat r (mod_cast n) (o.trans b)).ge.trans (mono (mod_cast n) o b))

theorem gauge_idem [Nominal γ] {Λ : Type} [Ring Λ] [Module Λ M] (G : Gauge Λ) (l : k →+* Module.End Λ M) {X Y : Submodule Λ M}
    (h : ∀ a, a ⫫ z → X.map (l a) ≤ X ∧ Y.map (l a) ≤ Y) {q : k} (p : q ⫫ z) : G (X.map (l q)) Y = .ofReal ‖q‖ * G X Y := by
  have mul a b x : l a (l b x) = l (a * b) x := by simp
  have mono {a b : k} (p : a ⫫ z) (q : b ⫫ z) (r : ‖a‖ ≤ ‖b‖) : G (X.map (l a)) Y ≤ G (X.map (l b)) Y := by
    obtain ⟨⟨x, y⟩, rfl, o⟩ := (p.prod q).exists_fresh (P := fun u : k × k => u.1 * b * u.2 = a) (by simpa using exists_factor r)
      fun g e u f => by simpa [(Prod.mk.inj e).1, (Prod.mk.inj e).2] using congrArg (g • ·) f
    refine (G.mono ?_ (h x (prod_apart.1 o).1).2).trans (G.map_le (l x) ..)
    rintro _ ⟨v, m, rfl⟩; exact ⟨_, ⟨_, (h y (prod_apart.1 o).2).1 ⟨v, m, rfl⟩, rfl⟩, by simp⟩
  let μ (t : ℝ) := ⨆ (a : k) (_ : a ⫫ z ∧ ‖a‖ ≤ t), G (X.map (l a)) Y
  have eq {a : k} (p : a ⫫ z) : μ ‖a‖ = G (X.map (l a)) Y := (iSup₂_le fun _ o => mono o.1 p o.2).antisymm (le_iSup₂_of_le a ⟨p, le_rfl⟩ le_rfl)
  rw [← eq p, linear_of_add (μ := μ) (by simpa using eq zero_apart) _ (norm_nonneg q) (rank_le_one q)]
  · rw [← norm_one (α := k), eq one_apart]; simp [Module.End.one_eq_id]
  intro s t a b c
  obtain ⟨F, o⟩ := exists_frame z
  obtain ⟨f, j, r⟩ := exists_idempotent k (add_nonneg a b) c
  obtain ⟨e, i, fe, ef, rfl⟩ := exists_part j a (by linarith)
  obtain ⟨φ, n, p⟩ : ∃ φ : k →+* k, (∀ a, ‖φ a‖ = ‖a‖) ∧ ∀ a, φ a ⫫ z := ⟨freshHom F 0, by simp, fun _ => o.of_frame (fresh_apart ..)⟩
  have mul a b x : l (φ a) (l (φ b) x) = l (φ (a * b)) x := by simp
  have : t = ‖f - e‖ := by simpa [sub_mul, ef, r] using (rank_one_sub_mul i fe).symm
  rw [← r, this, ← n f, ← n e, ← n (f - e), eq (p _), eq (p _), eq (p _)]
  have : X.map (l (φ f)) = X.map (l (φ e)) ⊔ X.map (l (φ (f - e))) := by
    refine le_antisymm ?_ (sup_le ?_ ?_) <;> rintro _ ⟨v, m, rfl⟩
    · exact Submodule.mem_sup.2 ⟨_, ⟨v, m, rfl⟩, _, ⟨v, m, rfl⟩, by simp⟩
    · exact ⟨_, (h _ (p e)).1 ⟨v, m, rfl⟩, by rw [mul, fe]⟩
    · exact ⟨_, (h _ (p (f - e))).1 ⟨v, m, rfl⟩, by rw [mul, mul_sub, j, fe]⟩
  rw [this, G.sup_left]
  refine congrArg _ ((G.anti_right le_sup_right).antisymm ((G.anti_right ?_).trans (G.self_inf ..).le))
  rintro _ ⟨⟨v, -, rfl⟩, m⟩
  obtain ⟨_, ⟨u, -, rfl⟩, y, m, s⟩ := Submodule.mem_sup.1 m
  refine (h _ (p (f - e))).2 ⟨y, m, ?_⟩
  simpa only [map_add, mul, sub_mul, mul_sub, i, j, fe, ef, sub_self, sub_zero, map_zero, LinearMap.zero_apply, zero_add] using congrArg (l (φ (f - e))) s

theorem exists_act [Nominal δ] {B : Type} [NRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [CompleteSpace B] [T2Space B]
    (T : Kernels α) (c : Const L →ᵣ B) (cont : ∀ g : 𝔖, Continuous fun b : B => g • b) (small : ∀ U ∈ 𝓝 (0 : B), ∃ ε > 0, ∀ b, Small c ε b → b ∈ U)
    (G : Subring (Entire L × B)) (p : w ⫫ z) (smul : ∀ g : 𝔖, g • w = w → ∀ a r, (a, r) ∈ G → (g • a, g • r) ∈ G)
    (total : ∀ a : Entire L, (a : L) ∈ T.tame → a ⫫ w → ∃ r, (a, r) ∈ G) (unique : ∀ r, (0, r) ∈ G → r = 0)
    (const : ∀ q, q ⫫ w → ((entire L).ofConst q, c q) ∈ G) :
    ∃ ρ : Act (Entire L) B, ρ ⫫ z ∧ Over c ρ ∧ ∀ a : Entire L, (a : L) ∈ T.tame → a ⫫ w → a ⫫ ρ → (a, ρ a) ∈ G := by
  let H : Subring (L × B) := G.map ((entire L).incl.toRingHom.prodMap (.id B)) ⊓ (T.tame.toSubring ⊓ apartFrom L w).comap (.fst L B)
  have into {a : Entire L} {r} (m : (a, r) ∈ G) (t : (a : L) ∈ T.tame) (p : a ⫫ w) : ((a : L), r) ∈ H := ⟨⟨_, m, rfl⟩, t, CSubring.Ty.coe_apart p⟩
  have key {ι : Type} {l : Filter ι} {x : ι → L × B} (m : ∀ᶠ i in l, x i ∈ H) (t : Tendsto (x · |>.1) l (𝓝 0)) : Tendsto (x · |>.2) l (𝓝 0) := by
    refine tendsto_def.2 fun U o => ?_
    obtain ⟨ε, p, s⟩ := small U o
    filter_upwards [m, NormedAddGroup.tendsto_nhds_zero.1 t ε p] with i ⟨⟨⟨a, r⟩, m, e⟩, t, p⟩ l
    rw [mem_preimage]; rw [← e] at t p l ⊢
    obtain ⟨q, u, v, tu, tv, n, e⟩ := T.exists_factor (a := a) t
    obtain ⟨g, f, o⟩ := (CSubring.Ty.coe_apart_iff.1 p : a ⫫ w).exists_copy (q, u, v)
    simp only [Prod.smul_mk, prod_apart] at o
    obtain ⟨x, mu⟩ := total (g • u) (by simpa) o.2.1
    obtain ⟨y, mv⟩ := total (g • v) (by simpa) o.2.2
    refine s _ ⟨g • q, x, y, by simpa using n.trans l.le, sub_eq_zero.1 (unique _ ?_)⟩
    replace e : a = g • u * (entire L).ofConst (g • q) * g • v := f.symm.trans (by simp [e])
    simpa [e] using sub_mem m (mul_mem (mul_mem mu (const _ o.1)) mv)
  have ex (a : Entire L) (p : a ⫫ w) : ∃ r, ((a : L), r) ∈ H.topologicalClosure := by
    choose b t l o using fun n : ℕ => T.exists_tame (ε := 1 / (n + 1)) (by positivity) p
    choose r m using fun n => total _ (t n) (o n)
    replace m n := into (m n) (t n) (o n)
    have t : Tendsto (fun n => (b n : L)) atTop (𝓝 a) := tendsto_iff_norm_sub_tendsto_zero.2 <|
      squeeze_zero (by simp) (fun n => (norm_sub_rev ..).trans_le (l n).le) tendsto_one_div_add_atTop_nhds_zero_nat
    obtain ⟨s, u⟩ := cauchySeq_tendsto_of_complete (u := r) <| (IsUniformAddGroup.cauchy_map_iff_tendsto ..).2 ⟨inferInstance,
      key (x := fun i : ℕ × ℕ => (b i.1 - b i.2, r i.1 - r i.2)) (.of_forall fun i => sub_mem (m i.1) (m i.2)) (by simpa using (t.comp tendsto_fst).sub (t.comp tendsto_snd))⟩
    exact ⟨s, mem_closure_of_tendsto (t.prodMk_nhds u) (.of_forall m)⟩
  choose! F f using ex
  have eq {a : Entire L} {r} (p : a ⫫ w) (m : ((a : L), r) ∈ H.topologicalClosure) : F a = r := by
    have : (0, F a - r) ∈ H.topologicalClosure := by simpa using sub_mem (f a p) m
    have := mem_closure_iff_nhdsWithin_neBot.1 this
    exact sub_eq_zero.1 (tendsto_nhds_unique (l := 𝓝[H] ((0 : L), F a - r)) continuous_snd.continuousWithinAt
      (key self_mem_nhdsWithin continuous_fst.continuousWithinAt))
  obtain ⟨ρ, o, -, e, -⟩ := Act.exists_of_partial F p
    (fun g e a p => eq (e ▸ p.smul g) <| map_mem_closure (f := fun x : L × B => (g • x.1, g • x.2)) (x := (a, F a))
      ((continuous_const_smul g).prodMap (cont g)) (f a p) <| by
        rintro _ ⟨⟨⟨a, r⟩, m, rfl⟩, t, p⟩
        exact into (smul g e a r m) (T.tame.smul_mem g t) (e ▸ (CSubring.Ty.coe_apart_iff.1 p).smul g))
    (fun a b p q => eq (by apart) (add_mem (f a p) (f b q))) fun a b p q => eq (by apart) (mul_mem (f a p) (f b q))
  have m (a : Entire L) (t : (a : L) ∈ T.tame) (p : a ⫫ w) (q : a ⫫ ρ) {r} (m : (a, r) ∈ G) : ρ a = r := (e a p q).trans (eq p (subset_closure (into m t p)))
  refine ⟨ρ, o, fun q p => ?_, fun a t p q => let ⟨r, n⟩ := total a t p; m a t p q n ▸ n⟩
  refine p.wlog (P := fun q => ρ ((entire L).ofConst q) = c q) w (fun g e => by simp [Act.smul_eq_iff.1 e]) fun q p o => ?_
  exact m _ (by simp) (by apart) (by apart) (const q o)

theorem copy_toField (g : 𝔖) (φ : Poly (Const L)) : g • toField φ = toField (g • φ) := by ext; simp

theorem vanishes_copy {T : Kernels α} {m} {a : Fin m → L} {φ : Fin m → Poly (Const L)} {ψ} (h : T.Vanishes (toField ψ - ∑ i, a i • toField (φ i)))
    {g : 𝔖} (e : g • T.frame = T.frame) : T.Vanishes (toField (g • ψ) - ∑ i, (g • a i) • toField (g • φ i)) :=
  (congrArg T.Vanishes (by ext; simp [Finset.smul_sum, smul_sub])).mp (h.copy e)

theorem mem_span_single (φ : Poly k) : φ ∈ Submodule.span kᵐᵒᵖ (range (Finsupp.single · 1)) :=
  let ⟨_, m⟩ := (Polys.eventually_width φ).exists
  Polys.sum_single m ▸ sum_mem fun n _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

theorem mem_hull_of_cl {B : Type} [NRing B] [Module kᵐᵒᵖ M] {c : k →ᵣ B} {f : M →ₛₗ[c.toRingHom.op] B} {Y : RIdeal B} {x}
    (m : x ∈ Rk.closure (Y.comap f)) : f x ∈ hull c Y := fun ε p =>
  let ⟨q, l, m⟩ := mem_cl_iff.1 m ε p; ⟨_, m, 1 - q, f x, 1, l.le, by simp [mul_sub]⟩

namespace Linear
variable {B : Type} [NRing B] {T : Kernels α} {c : Const L →ᵣ B} {f : Frame} {π : ℕ → B} {ρ : Act (Entire L) B} (h : Linear T c f π ρ)
include h

theorem sections_mem {J n} (l : J ≤ width _ n) (p : T.frame ⫫ f) (q : w ⫫ f)
    (inv : ∀ g : 𝔖, g • T.frame = T.frame → g • w = w → ∀ v ∈ J, g • v ∈ J) (j : ℕ → B) {Y : RIdeal B}
    (k : ∀ v ∈ J, v ⫫ T.frame → v ⫫ f → ∑ i ∈ .range n, j i * ρ (v i) ∈ Y) {d} (m : d ∈ T.sections J) :
    ∑ i ∈ .range n, j i * row c π (d i) ∈ hull c Y := by
  let Φ : (Fin n → Poly (Const L)) →ₛₗ[c.toRingHom.op] B :=
    ⟨⟨fun d => ∑ i : Fin n, j i * row c π (d i), by simp [mul_add, Finset.sum_add_distrib]⟩, by simp [Finset.sum_mul, mul_assoc]⟩
  rw [Finset.sum_range]
  refine mem_hull_of_cl (f := Φ) (Submodule.span_le (p := (Rk.closure (Y.comap Φ)).comap (.funLeft _ _ Fin.val)).2 ?_ m)
  rintro d ⟨m, v, φ, o, t, e⟩
  refine mem_cl.2 (rk_of_fresh (P := fun (v : Fin m → Poly (Entire L)) d => (∀ i, v i ∈ J) ∧ (∀ i n, (v i n : L) ∈ T.tame ∧ v i n ⫫ T.frame) ∧
    ∃ φ : Fin m → _, ∀ n : Fin n, T.Vanishes (toField (d n) - ∑ i, (v i n : L) • toField (φ i))) (fun _ _ _ => by ext; simp)
    ⟨_, countable_iUnion fun i : Fin n => (countable_range (Finsupp.single · 1)).image (LinearMap.single (Const L)ᵐᵒᵖ (fun _ => Poly (Const L)) i), fun _ d _ => ?_⟩
    (p.prod q) (fun g e v d ⟨o, t, φ, z⟩ => ?_) (fun v d ⟨o, t, φ, z⟩ a => ?_) (i := v) ⟨o, t, φ, fun n => e n⟩)
  · rw [← Finset.univ_sum_single d, Submodule.span_iUnion]
    exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i (Submodule.apply_mem_span_image_of_mem_span (.single _ (fun _ => Poly (Const L)) i) (mem_span_single _))
  · obtain ⟨e, e'⟩ := Prod.mk.inj e
    exact ⟨fun i => inv g e e' _ (o i), fun i n => ⟨T.tame.smul_mem g (t i n).1, (e : g • T.frame = _) ▸ (t i n).2.smul g⟩, _, fun n => vanishes_copy (z n) e⟩
  · have r (n : Fin n) := h (fun i => ⟨(t i n).1, (t i n).2, (coe_apart.2 (a.apply i)).apply _⟩) (z n)
    change ∑ i : Fin n, j i * row c π (d i) ∈ Y
    simp only [r, Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
    exact sum_mem fun i _ => by
      simpa [Finset.sum_range, Finset.sum_mul] using RIdeal.mul_mem (k _ (o i) (coe_apart.1 (pi_apart_frame.2 fun n => (t i n).2)) (a.apply i)) (row c π (φ i))

theorem zeros_mem {b : Entire L} (t : (b : L) ∈ T.tame) (o : b ⫫ T.frame) (p : T.frame ⫫ f) (q : b ⫫ f) {φ} (m : φ ∈ zeros T b) :
    row c π φ ∈ hull c (img (ρ b)) := by
  refine mem_hull_of_cl (Submodule.span_le.2 ?_ m)
  rintro ψ ⟨m, a, e⟩
  refine mem_cl.2 (rk_of_fresh (P := fun (a : Fin m → Entire L) ψ => ∃ φ : Fin m → _, (∀ i, (a i : L) ∈ T.tame ∧ a i ⫫ T.frame) ∧
    T.Vanishes (toField ψ - ∑ i, ((b * a i : Entire L) : L) • toField (φ i))) (fun _ _ _ => by ext; simp)
    ⟨_, countable_range _, fun _ _ _ => mem_span_single _⟩ (p.prod q) (fun g e a ψ ⟨φ, s, z⟩ => ?_) (fun a ψ ⟨φ, s, z⟩ n => ?_) e)
  · obtain ⟨e, e'⟩ : g • T.frame = T.frame ∧ g • b = b := Prod.mk.inj e
    refine ⟨g • φ, fun i => ⟨T.tame.smul_mem g (s i).1, e ▸ (s i).2.smul g⟩, ?_⟩
    rw [← e']; simpa using vanishes_copy z e
  · rw [Submodule.mem_comap, h (a := (b * a ·)) (fun i => ⟨mul_mem t (s i).1, mul_apart o (s i).2, mul_apart q (n.apply i)⟩) z]
    exact sum_mem fun i _ => by simp [mul_assoc]

end Linear
end QuaternionForms.Global.Charts
