import Gln.GaussianModel.Foundations.Statement.Towers
import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.IntervalWeights
import Gln.GaussianModel.Foundations.Motives.ClassicalTheorems.Main

noncomputable section
namespace GaussianFoundations.Motives.Recurrence
open Lin.Sub Filter Topology MeasureTheory Galois Integers Integers.Symmetry
open _root_.GaussianFoundations.Flow (line)
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Finite κ] {X : line → L.Sub ι} {Y : line → L.Sub κ} {A : ℝ → L.Sub Unit} {K : L.Sub ι}

theorem smallFamily_comp_of_nonexpansive (h : SubspaceFamilyCondition X) (F : L.Sub ι → L.Sub κ) (d : ∀ X Y, dist (F X) (F Y) ≤ dist X Y) (b : ∀ X, Bdl X → Bdl (F X) ∧ ht (F X) ≤ ht X) :
    SubspaceFamilyCondition fun z => F (X z) := fun ε e => (h ε e).imp fun _ h z => have ⟨X, x, l, k⟩ := h z; ⟨F X, (b X x).1, (d ..).trans l, (b X x).2.trans k⟩

theorem smallFamily_prod (h : SubspaceFamilyCondition X) (k : SubspaceFamilyCondition Y) : SubspaceFamilyCondition fun z => (X z).prod (Y z) := fun ε e => by
  obtain ⟨C, h⟩ := h _ (half_pos e); obtain ⟨C', k⟩ := k _ (half_pos e)
  refine ⟨C + C', fun z => ?_⟩
  obtain ⟨X, x, _, _⟩ := h z; obtain ⟨Y, y, _, _⟩ := k z
  exact ⟨X.prod Y, Bdl.prod x y, by rw [dist_prod]; linarith, by rw [Degrees.ht_prod x y]; linarith⟩

variable [Sheaves L] [Places L] (D : PrimeDivisors L Nat.Primes)

@[simps] def global {ℓ : ℝ} (p : 0 < ℓ) : Classes D line where
  given := .univ
  cls x := line.real (Real.log x.1)
  measurableSet := .univ
  measurable := (Measurable.of_discrete (f := fun p : Nat.Primes => line.real (Real.log p))).comp measurable_fst
  pos_cls _ := rfl
  length := ℓ
  heavy := (exists_between (ENNReal.ofReal_pos.2 p)).imp fun _ => .imp_right (PrimeWeights.tendsto_window D p.le).eventually_const_le

def drift (X : line → L.Sub ι) (z : line) (q : ℝ × PrimePlace L) : ℝ := thickDist D q.2 q.1 (X z) (X (z * (line.real (Real.log q.2.1))⁻¹))

def good (A : ℝ → L.Sub Unit) : Filter (ℝ × PrimePlace L) :=
  (⨆ ℓ, inMeasure ((𝓝[>] (0 : ℝ)).curry atTop) fun q => (window D ℓ q.2).map (Prod.mk q.1)) ⊓
    ⨅ z, (𝓝 0).comap (drift D (fun z => A (line.pos z)) z)

structure Follows (A : ℝ → L.Sub Unit) (X : line → L.Sub ι) : Prop where
  uniformContinuous : UniformContinuous X
  cheap : SubspaceFamilyCondition X
  tendsto (z) : Tendsto (drift D X z) (good D A) (𝓝 0)

variable {D}

theorem mem_thin {Q : Set (ℝ × PrimePlace L)} {ℓ} : Q ∈ inMeasure ((𝓝[>] (0 : ℝ)).curry atTop) (fun q => (window D ℓ q.2).map (Prod.mk q.1)) ↔
    ∀ c > 0, ∀ᶠ h in 𝓝[>] 0, ∀ᶠ P in atTop, window D ℓ P {x | (h, x) ∉ Q} < c := by
  simp only [inMeasure, mem_comk, (measurableEmbedding_prodMk_left _).map_apply, ENNReal.nhds_zero_basis.tendsto_right_iff]; rfl

theorem eventually_good {Q : ℝ × PrimePlace L → Prop} (h : ∀ h > 0, ∀ᶠ x in most D, Q (h, x)) : ∀ᶠ q in good D A, Q q :=
  mem_inf_of_left (mem_iSup.2 fun ℓ => mem_thin.2 fun _ p => eventually_nhdsWithin_of_forall fun t o => (most_iff.2 (h t o) ℓ).eventually_lt_const p)

theorem good_pos : ∀ᶠ q in good D A, 0 < q.1 * depth D q.2 := eventually_good fun _ p => (most_depth_pos D).mono fun _ => mul_pos p

theorem _root_.GaussianFoundations.Motives.Recurrent.follows (h : Recurrent D A) : Follows D A fun z => A (line.pos z) :=
  ⟨h.uniformContinuous, h.cheap, fun z => tendsto_inf_right (tendsto_iInf' z tendsto_comap)⟩

theorem _root_.GaussianFoundations.Motives.Recurrent.exists_good (h : Recurrent D A) {Q : ℝ × PrimePlace L → Prop} (k : ∀ᶠ q in good D A, Q q) {ℓ : ℝ} (p : 0 < ℓ) :
    ∀ᶠ P in atTop, ∃ q, Q q ∧ Real.log q.2.1 ∈ Set.Ico P (P + ℓ) := by
  obtain ⟨s, m, t, n, k⟩ := eventually_inf.1 k
  obtain ⟨Ξ, U, u, rfl⟩ := ((mem_iInf_finite t).1 n).imp fun _ => mem_iInf_finset.1
  obtain ⟨ε, e, small⟩ := ((eventually_all_finset Ξ (l := 𝓝 (0 : ℝ))).2 fun z m =>
    have ⟨V, v, l⟩ := u z m; (eventually_closedBall_subset v).mono fun _ k => (Set.preimage_mono k).trans l).exists_gt
  obtain ⟨t, o, c, pos, heavy⟩ := h.recurs Ξ ε e ℓ p
  obtain ⟨t', m, l⟩ := ((mem_thin.1 (mem_iSup.1 m ℓ) c pos).and (Ioo_mem_nhdsGT o)).exists
  filter_upwards [heavy, m] with P heavy light
  by_contra! no
  refine light.not_ge (heavy.trans (measure_mono_ae ((ae_window D ℓ P).mono fun x w g a => no _ (k _ ⟨a, Set.mem_iInter₂.2 fun z m => ?_⟩) w.1)))
  exact small z m (mem_closedBall_zero_iff.2 ((Real.norm_of_nonneg (locDist_nonneg ..)).trans_le ((thickDist_mono x _ _ l.2.le).trans (g z m))))

theorem follows_theta (Θ : Theta L) : Follows Θ.primes A fun z => Θ.A (line.pos z) := by
  have code {ℓ} (p : 0 < ℓ) := (global Θ.primes p).isCode_theta
  refine ⟨Θ.uniformContinuous, (code one_pos).cheap, fun z => Metric.tendsto_nhds.2 fun δ d => mem_inf_of_left (mem_iSup.2 fun ℓ => mem_thin.2 fun c pos => ?_)⟩
  obtain n | p := le_or_gt ℓ 0
  · have e P : primesIn ℓ P = ∅ := by ext; simp; intro; linarith
    simp [window_apply, e, pos]
  obtain ⟨ε, e, l, l'⟩ := ((eventually_lt_nhds d).and ((ENNReal.continuous_ofReal.tendsto' 0 0 (by simp)).eventually_lt_const pos)).exists_gt
  obtain ⟨t, o, k⟩ := (code p).crosses ε e
  filter_upwards [Ioo_mem_nhdsGT (mul_pos o (line.exp_pos z))] with h m
  refine (k z).mono fun P k => (k.trans' (measure_mono fun x n => ⟨trivial, ?_⟩)).trans_lt l'
  exact l.trans_le ((not_lt.1 n).trans (((dist_zero_right _).trans (Real.norm_of_nonneg (locDist_nonneg ..))).trans_le (thickDist_mono x _ _ m.2.le)))

namespace Follows
variable (h : Follows D A X)
include h

theorem typical (k : Neutral K) (z) : Tendsto (fun q : ℝ × PrimePlace L => drift D X z q + (locLoss q.2.2 (q.1 * depth D q.2) (X z) K +
    locLoss q.2.2 (q.1 * depth D q.2) (X (z * (line.real (Real.log q.2.1))⁻¹)) K)) (good D A) (𝓝 0) := by
  refine add_zero (0 : ℝ) ▸ (h.tendsto z).add (tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (add_nonneg (locLoss_nonneg ..) (locLoss_nonneg ..)),
    fun ε e => eventually_good fun t p => ?_⟩)
  exact ((tendsto_loss D p (X z) k.1).add (tendsto_loss_low D h.1 h.2 p k (global D one_pos) z)).eventually_lt_const (by simpa)

theorem op (F : L.Sub ι → L.Sub κ) (d : ∀ X Y, dist (F X) (F Y) ≤ dist X Y) (b : ∀ X, Bdl X → Bdl (F X) ∧ ht (F X) ≤ ht X) (k : Neutral K)
    (l : ∀ v X Y, ∀ a > 0, locDist v a (F X) (F Y) ≤ locDist v a X Y + (locLoss v a X K + locLoss v a Y K)) : Follows D A fun z => F (X z) :=
  ⟨(LipschitzWith.mk_one d).uniformContinuous.comp h.1, smallFamily_comp_of_nonexpansive h.2 F d b, fun z =>
    squeeze_zero' (.of_forall fun _ => locDist_nonneg ..) (good_pos.mono fun _ => l _ _ _ _) (h.typical k z)⟩

theorem map (f : Mat ι κ) : Follows D A fun z => (X z).map f :=
  h.op _ (dist_map_le f) (fun _ x => ⟨Bdl.map x, ht_map_le f x⟩) (by in_class) fun v X Y _ p => locDist_map_le v X Y p f

theorem comap (f : Mat κ ι) : Follows D A fun z => (X z).comap f :=
  h.op _ (dist_comap_le f) (fun _ x => ⟨Bdl.comap x, ht_comap_le f x⟩) (by in_class) fun v X Y _ p => locDist_comap_le v X Y p f

theorem copy (g) : Follows D A fun z => perm g (X z) :=
  h.op (K := ⊤) (perm g ·) (by simp) (fun _ b => ⟨Invariant.bdl_perm g b, (Invariant.ht_perm g b).le⟩) (by in_class) fun _ _ _ _ _ => by simp [add_nonneg, locLoss_nonneg]

theorem prod (k : Follows D A Y) : Follows D A fun z => (X z).prod (Y z) := by
  refine ⟨?_, smallFamily_prod h.2 k.2, fun z => add_zero (0 : ℝ) ▸ ((h.3 z).add (k.3 z)).congr fun _ => (locDist_prod ..).symm⟩
  have h := h.1; have k := k.1
  rw [UniformContinuous, tendsto_uniformity_iff_dist_tendsto_zero] at *
  simpa [dist_prod] using h.add k

theorem inf {Y : line → L.Sub ι} (k : Follows D A Y) : Follows D A fun z => X z ⊓ Y z := by convert (h.prod k).comap (.pair (1 : Mat ι ι) 1) using 2; ext; simp

theorem translate (u) : Follows D A fun z => X (u * z) :=
  ⟨h.1.comp (isometry_mul_left u).uniformContinuous, fun ε e => (h.2 ε e).elim fun C k => ⟨C * line.exp u, fun z => by simpa [mul_assoc] using k (u * z)⟩,
    fun z => (h.3 (u * z)).congr fun _ => by simp only [drift, mul_assoc]⟩

theorem dist_eq (r : Recurrent D A) (k : Neutral K) (u) : dist (X u) K = dist (X 1) K := by
  suffices ∀ u, Tendsto (fun P => dist (X (line.real (-P))) K) atTop (𝓝 (dist (X u) K)) from tendsto_nhds_unique (this u) (this 1)
  refine fun u => Metric.tendsto_nhds.2 fun ε e => ?_
  obtain ⟨δ, d, cont⟩ := Metric.uniformContinuous_iff.1 h.1 _ (half_pos e)
  filter_upwards [(tendsto_atTop_add_const_right _ (line.pos u) tendsto_id).eventually
    (r.exists_good (good_pos.and ((h.typical k u).eventually_lt_const (half_pos e))) d)] with P ⟨q, ⟨p, l⟩, m⟩
  have a := (abs_dist_sub_le q.2.2 _ _ K p).trans_lt l
  have b := (_root_.abs_dist_sub_le _ _ K).trans_lt (@cont (line.real (-P)) (u * (line.real (Real.log q.2.1))⁻¹) (by simp [Flow.line.dist_eq]; grind))
  rw [Real.dist_eq]; clear * - a b; grind

end Follows

theorem Follows.pi {n : ℕ} {X : Fin n → line → L.Sub ι} (h : ∀ k, Follows D A (X k)) : Follows D A fun z => .pi (X · z) :=
  Families.pi (L := fun _ : line => L) ⟨Follows D A, ⟨uniformContinuous_const, fun _ e => ⟨0, fun _ => ⟨⊤, by simp [e.le]⟩⟩, fun _ =>
    squeeze_zero (fun _ => locDist_nonneg ..) (fun _ => (locDist_le ..).trans (dist_self _).le) tendsto_const_nhds⟩, (·.inf ·), (·.map _), (·.comap _)⟩ h

theorem exists_above {Θ : Theta L} (r : Recurrent Θ.primes A) : ∃ F : Above Θ line, (∀ ξ, F.field (A ξ)) ∧ (∀ u ξ, F.act u (A ξ) = A (ξ + line.pos u)) ∧
    (∀ N : SubField L, Θ.field ≤ N → (∀ ξ, N (A ξ)) → F.field ≤ N) ∧ ∀ (ι : Type) [Finite ι] (X : L.Sub ι), F.field X → SubspaceFamilyCondition (F.act · X) := by
  let B (z : line) := (A (line.pos z)).prod (Θ.A (line.pos z))
  have h : Follows Θ.primes A B := r.follows.prod (follows_theta Θ)
  obtain ⟨ρ, act⟩ := exists_acts h.1.continuous (.id _) fun u => mem_symmetries_iff.2 <| by
    rintro _ ⟨n, g, z, K, k, rfl⟩; exact (Follows.pi fun k => (h.translate (z k)).copy (g k)).dist_eq r k u
  have mem (f : Mat _ Unit) t := (fieldOf B).map (f := f) (fieldOf_self B (line.real t))
  have eq (f : Mat _ Unit) u t := ((ρ u).map_map f (fieldOf_self B (line.real t))).trans (congrArg _ (act ..))
  refine ⟨⟨_, ρ, fieldOf_le.2 ⟨constants_le_fieldOf _, by simpa [B] using mem .snd⟩, by simpa [B] using eq .snd⟩, by simpa [B] using mem .fst,
    by simpa [B] using eq .fst, fun N l a => fieldOf_le.2 ⟨Θ.constants_le.trans l, fun z => N.prod (a _) (l (Θ.mem _))⟩, fun ι _ X x ε e => ?_⟩
  let P := (fieldOf B).toClass.sep (fun X => Follows Θ.primes A (ρ · X)) (fun {κ} _ => by convert h.comap (0 : Mat κ _) using 2; ext; simp)
    (fun X Y x y c c' => by simpa only [(ρ _).map_inf x y] using c.inf c') (fun f X x c => by simpa only [(ρ _).map_map f x] using c.map f)
    fun f X x c => by simpa only [(ρ _).map_comap f x] using c.comap f
  have le : fieldOf B ≤ .ofClass P fun g _ k => ⟨(fieldOf B).perm_mem g k.1, by simpa only [(ρ _).map_perm g k.1] using k.2.copy g⟩ :=
    fieldOf_le.2 ⟨fun _ _ K (k : Neutral K) => P.le_closure ⟨ρ.constants_le k, by
      simpa [k] using h.op (K := ⊤) (fun _ => K) (by simp) (fun _ b => ⟨k.1, k.2.trans_le (Degrees.ht_nonneg b)⟩) (by in_class)
        fun _ _ _ _ _ => (locDist_le ..).trans (by simp [add_nonneg, locLoss_nonneg, locDist_nonneg])⟩,
      fun z => P.le_closure ⟨fieldOf_self B z, by simp only [act]; exact h.translate z⟩⟩
  obtain ⟨Y, ⟨y, k⟩, d⟩ := Class.closure_iff.1 (le x) _ (half_pos e)
  exact (k.cheap _ (half_pos e)).imp fun _ k z => (k z).imp fun V k => ⟨k.1, by
    linarith [dist_triangle_right V (ρ z X) (ρ z Y), (ρ z).dist_eq x y, k.2.1], k.2.2⟩

end GaussianFoundations.Motives.Recurrence
