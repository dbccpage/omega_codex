import Gln.GaussianModel.QuaternionForms.Walls.Smooth.Boxes

noncomputable section
namespace QuaternionForms.Walls
open Set Filter Topology MeasureTheory
open scoped ENNReal ContDiff

variable {X X' X'' κ : Type} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace X''] {H H₁ : Set (X → ℝ≥0∞)} {H' : Set (X' → ℝ≥0∞)}
  {H'' : Set (X'' → ℝ≥0∞)} {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {x : X} {K U V : Set X} {f g φ ψ : X → ℝ} {u w : X → F} {h : X → ℝ≥0∞} {r : ℝ} {q : Form X} {c c' : Multiset (Form X)} {π : X' → X}

namespace Elem

theorem linearOn_mono (s : U ⊆ K) : linearOn H K ≤ linearOn H U :=
  Submodule.span_mono (insert_subset_insert (image_mono fun _ m => ⟨m.1, m.2.1.mono s, fun x i => m.2.2 x (s i)⟩))

theorem one_mem_linearOn : 1 ∈ linearOn H K := Submodule.subset_span (.inl rfl)

theorem coord_mem_linearOn (m : h ∈ H) (k : ContinuousOn h K) (n : ∀ x ∈ K, h x ≠ ⊤) : (fun x => (h x).toReal) ∈ linearOn H K :=
  Submodule.subset_span (.inr ⟨h, ⟨m, k, n⟩, rfl⟩)

@[elab_as_elim] theorem linearOn_induction {P : (X → ℝ) → Prop} (m : f ∈ linearOn H K) (one : P 1)
    (coord : ∀ h ∈ H, ContinuousOn h K → (∀ x ∈ K, h x ≠ ⊤) → P fun x => (h x).toReal)
    (add : ∀ f g, P f → P g → P (f + g)) (smul : ∀ (r : ℝ) f, P f → P (r • f)) : P f := by
  induction m using Submodule.span_induction with
  | mem f m =>
    obtain rfl | ⟨h, ⟨m, k, n⟩, rfl⟩ := m
    exacts [one, coord h m k n]
  | zero => simpa using smul 0 _ one
  | add f g _ _ a b => exact add f g a b
  | smul r f _ a => exact smul r f a

theorem continuousOn_linear (m : f ∈ linearOn H K) : ContinuousOn f K :=
  linearOn_induction m continuousOn_const (fun _ _ k n => ENNReal.continuousOn_toReal.comp k n) (fun _ _ => .add) fun r _ a => a.const_smul r

theorem polyhedralOn_iff : PolyhedralOn H f K ↔ ∃ (ι : Type) (_ : Finite ι) (_ : Nonempty ι) (l : ι → X → ℝ), (∀ a, l a ∈ linearOn H K) ∧
    ∀ x ∈ K, (∀ a, f x ≤ l a x) ∧ ∃ a, l a x = f x := by
  constructor
  · rintro ⟨n, l, m, e⟩
    refine ⟨_, inferInstance, inferInstance, l, m, fun x i => ?_⟩
    rw [e x i]
    exact ⟨ciInf_le (Finite.bddBelow_range _), exists_eq_ciInf_of_finite⟩
  · rintro ⟨ι, _, ⟨i⟩, l, m, e⟩
    obtain ⟨_ | n, ⟨σ⟩⟩ := Finite.exists_equiv_fin ι
    · exact (σ i).elim0
    refine ⟨n, l ∘ σ.symm, fun _ => m _, fun x i => ?_⟩
    obtain ⟨b, a, e⟩ := e x i
    exact le_antisymm (le_ciInf fun _ => b _) (ciInf_le_of_le (Finite.bddBelow_range _) (σ a) (by simp [e]))

theorem polyhedralOn_add (a : PolyhedralOn H f K) (b : PolyhedralOn H g K) : PolyhedralOn H (fun x => f x + g x) K := by
  rw [polyhedralOn_iff] at *
  obtain ⟨ι, _, _, l, m, e⟩ := a
  obtain ⟨ι', _, _, l', m', e'⟩ := b
  refine ⟨ι × ι', inferInstance, inferInstance, fun a => l a.1 + l' a.2, fun _ => add_mem (m _) (m' _), fun x i => ?_⟩
  obtain ⟨b, a, e⟩ := e x i
  obtain ⟨b', a', e'⟩ := e' x i
  exact ⟨fun _ => add_le_add (b _) (b' _), (a, a'), by simp [e, e']⟩

theorem polyhedralOn_min (a : PolyhedralOn H f K) (b : PolyhedralOn H g K) : PolyhedralOn H (fun x => min (f x) (g x)) K := by
  rw [polyhedralOn_iff] at *
  obtain ⟨ι, _, _, l, m, e⟩ := a
  obtain ⟨ι', _, _, l', m', e'⟩ := b
  refine ⟨ι ⊕ ι', inferInstance, inferInstance, Sum.elim l l', Sum.rec m m', fun x i => ?_⟩
  obtain ⟨b, a, e⟩ := e x i
  obtain ⟨b', a', e'⟩ := e' x i
  refine ⟨Sum.rec (fun _ => min_le_of_left_le (b _)) fun _ => min_le_of_right_le (b' _), ?_⟩
  obtain k | k := min_choice (f x) (g x) <;> rw [k]
  exacts [⟨.inl a, e⟩, ⟨.inr a', e'⟩]

end Elem
open Elem

theorem affineOn_linear (m : f ∈ linearOn H K) : AffineOn H f K := fun ε p => ⟨f, m, fun _ _ => by simpa using p.le⟩

theorem affineOn_coord (m : h ∈ H) (k : ContinuousOn h K) (n : ∀ x ∈ K, h x ≠ ⊤) : AffineOn H (fun x => (h x).toReal) K :=
  affineOn_linear (coord_mem_linearOn m k n)

theorem affineOn_const : AffineOn H (fun _ => r) K := fun ε p =>
  ⟨r • 1, Submodule.smul_mem _ r one_mem_linearOn, fun _ _ => by simpa using p.le⟩

theorem AffineOn.add (a : AffineOn H f K) (b : AffineOn H g K) : AffineOn H (fun x => f x + g x) K := fun ε p => by
  obtain ⟨l, m, a⟩ := a _ (half_pos p)
  obtain ⟨l', m', b⟩ := b _ (half_pos p)
  refine ⟨l + l', add_mem m m', fun x i => ?_⟩
  grind [a x i, b x i, Pi.add_apply]

theorem AffineOn.const_mul (a : AffineOn H f K) : AffineOn H (fun x => r * f x) K := fun ε p => by
  obtain ⟨δ, p, b⟩ := exists_pos_mul_lt p |r|
  obtain ⟨l, m, a⟩ := a δ p
  refine ⟨r • l, Submodule.smul_mem _ r m, fun x i => ?_⟩
  grw [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, a x i, b]

theorem AffineOn.mono (a : AffineOn H f K) (s : U ⊆ K) : AffineOn H f U := fun ε p =>
  (a ε p).imp fun _ a => ⟨linearOn_mono s a.1, fun x i => a.2 x (s i)⟩

theorem AffineOn.congr (a : AffineOn H f K) (e : EqOn g f K) : AffineOn H g K := fun ε p =>
  (a ε p).imp fun _ a => ⟨a.1, fun x i => e i ▸ a.2 x i⟩

theorem AffineOn.of_approx (a : ∀ ε > 0, ∃ g, AffineOn H g K ∧ ∀ x ∈ K, |f x - g x| ≤ ε) : AffineOn H f K := fun ε p => by
  obtain ⟨g, b, a⟩ := a _ (half_pos p)
  obtain ⟨l, m, b⟩ := b _ (half_pos p)
  exact ⟨l, m, fun x i => by grw [abs_sub_le _ (g x), a x i, b x i, add_halves]⟩

theorem AffineOn.concOn (a : AffineOn H f K) : PolyhedralLimitOn H f K := fun ε p =>
  (a ε p).imp fun l a => ⟨⟨0, fun _ => l, fun _ => a.1, by simp⟩, a.2⟩

theorem PolyhedralOn.concOn (a : PolyhedralOn H f K) : PolyhedralLimitOn H f K := fun ε p => ⟨f, a, fun _ _ => by simpa using p.le⟩

theorem PolyhedralLimitOn.add (a : PolyhedralLimitOn H f K) (b : PolyhedralLimitOn H g K) : PolyhedralLimitOn H (fun x => f x + g x) K := fun ε p => by
  obtain ⟨l, m, a⟩ := a _ (half_pos p)
  obtain ⟨l', m', b⟩ := b _ (half_pos p)
  exact ⟨_, polyhedralOn_add m m', fun x i => by grind [a x i, b x i]⟩

theorem PolyhedralLimitOn.min (a : PolyhedralLimitOn H f K) (b : PolyhedralLimitOn H g K) : PolyhedralLimitOn H (fun x => min (f x) (g x)) K := fun ε p => by
  obtain ⟨l, m, a⟩ := a ε p
  obtain ⟨l', m', b⟩ := b ε p
  exact ⟨_, polyhedralOn_min m m', fun x i => (abs_min_sub_min_le_max ..).trans (max_le (a x i) (b x i))⟩

theorem PolyhedralLimitOn.const_mul (a : PolyhedralLimitOn H f K) (p : 0 ≤ r) : PolyhedralLimitOn H (fun x => r * f x) K := fun ε q => by
  obtain ⟨δ, q, b⟩ := exists_pos_mul_lt q |r|
  obtain ⟨g, ⟨n, l, m, e⟩, a⟩ := a δ q
  refine ⟨fun x => r * g x, ⟨n, fun a => r • l a, fun a => Submodule.smul_mem _ r (m a), fun x i => ?_⟩, fun x i => ?_⟩
  · simp [e x i, Real.mul_iInf_of_nonneg p]
  · grw [← mul_sub, abs_mul, a x i, b]

theorem PolyhedralLimitOn.mono (a : PolyhedralLimitOn H f K) (s : U ⊆ K) : PolyhedralLimitOn H f U := fun ε p => by
  obtain ⟨g, ⟨n, l, m, e⟩, a⟩ := a ε p
  exact ⟨g, ⟨n, l, fun a => linearOn_mono s (m a), fun x i => e x (s i)⟩, fun x i => a x (s i)⟩

theorem PolyhedralLimitOn.congr (a : PolyhedralLimitOn H f K) (e : EqOn g f K) : PolyhedralLimitOn H g K := fun ε p =>
  (a ε p).imp fun _ a => ⟨a.1, fun x i => e i ▸ a.2 x i⟩

theorem PolyhedralLimitOn.of_approx (a : ∀ ε > 0, ∃ g, PolyhedralLimitOn H g K ∧ ∀ x ∈ K, |f x - g x| ≤ ε) : PolyhedralLimitOn H f K := fun ε p => by
  obtain ⟨g, b, a⟩ := a _ (half_pos p)
  obtain ⟨l, m, b⟩ := b _ (half_pos p)
  exact ⟨l, m, fun x i => by grw [abs_sub_le _ (g x), a x i, b x i, add_halves]⟩

theorem PolyhedralLimitOn.continuousOn (a : PolyhedralLimitOn H f K) : ContinuousOn f K := by
  refine continuousOn_of_uniform_approx_of_continuousOn fun s m => ?_
  obtain ⟨ε, p, b⟩ := Metric.uniformity_basis_dist_le.mem_iff.1 m
  obtain ⟨g, ⟨n, l, m, e⟩, a⟩ := a ε p
  refine ⟨g, .congr (f := fun x => ⨅ a, l a x) ?_ e, fun x i => b (a x i)⟩
  simp only [← Finset.inf'_univ_eq_ciInf]
  exact .finset_inf'_apply _ fun a _ => continuousOn_linear (m a)

theorem Elem.exists_support [FiniteDimensional ℝ F] {Φ : F → ℝ} {O y} (o : IsOpen O) (p : ConcaveOn ℝ O Φ) (m : y ∈ O) :
    ∃ l : F →L[ℝ] ℝ, ∀ z ∈ O, Φ z ≤ l z + (Φ y - l y) := by
  have k : IsOpen {z : F × ℝ | z.1 ∈ O ∧ z.2 < Φ z.1} :=
    (continuousOn_snd.prodMk ((p.continuousOn o).comp continuousOn_fst (mapsTo_preimage _ _))).isOpen_inter_preimage
      (o.preimage continuous_fst) isOpen_lt_prod
  obtain ⟨T, b⟩ := geometric_hahn_banach_open_point p.convex_strict_hypograph k (x := (y, Φ y)) (by simp)
  have e (z s) : T (z, s) = T (z, 0) + s * T (0, 1) := by rw [← smul_eq_mul, ← map_smul, ← map_add]; simp
  replace b z (m : z ∈ O) s (l : s < Φ z) := (e ..).symm.trans_lt ((b (z, s) ⟨m, l⟩).trans_eq (e ..))
  have q : 0 < T (0, 1) := by linarith [b y m _ (sub_one_lt _)]
  refine ⟨-(T (0, 1))⁻¹ • T.comp (.inl ..), fun z m => le_of_forall_lt fun s l => ?_⟩
  change s < -(T (0, 1))⁻¹ * T (z, 0) + (Φ y - -(T (0, 1))⁻¹ * T (y, 0))
  field_simp
  linarith [b z m s l]

theorem concOn_comp [Fintype κ] {t : κ → X → ℝ} {Φ : (κ → ℝ) → ℝ} {O} (k : IsCompact K) (a : ∀ i, AffineOn H (t i) K) (o : IsOpen O)
    (p : ConcaveOn ℝ O Φ) (m : ∀ x ∈ K, (t · x) ∈ O) : PolyhedralLimitOn H (fun x => Φ (t · x)) K := by
  refine .of_approx fun ε q => ?_
  have d : ContinuousOn (fun x => Φ (t · x)) K := (p.continuousOn o).comp (continuousOn_pi.2 fun i => (a i).concOn.continuousOn) m
  suffices ∃ g, PolyhedralLimitOn H g K ∧ (∀ x ∈ K, Φ (t · x) ≤ g x) ∧ ∀ x ∈ K, g x < Φ (t · x) + ε from
    this.imp fun g b => ⟨b.1, fun x i => by grind [b.2.1 x i, b.2.2 x i]⟩
  refine k.induction_on (p := fun S => ∃ g, PolyhedralLimitOn H g K ∧ (∀ x ∈ K, Φ (t · x) ≤ g x) ∧ ∀ x ∈ S, g x < Φ (t · x) + ε) ?_ ?_ ?_ fun x i => ?_
  · obtain ⟨r, b⟩ := k.bddAbove_image d
    exact ⟨fun _ => r, affineOn_const.concOn, fun x i => b ⟨x, i, rfl⟩, by simp⟩
  · exact fun S T s ⟨g, a, b, l⟩ => ⟨g, a, b, fun x i => l x (s i)⟩
  · exact fun S T ⟨g, a, b, l⟩ ⟨g', a', b', l'⟩ =>
      ⟨_, a.min a', fun x i => le_min (b x i) (b' x i), fun x i => min_lt_iff.2 (i.imp (l x) (l' x))⟩
  obtain ⟨l, b⟩ := exists_support o p (m x i)
  have e : AffineOn H (fun x => l (t · x)) K := by
    classical
    refine .congr ?_ fun x _ => l.toLinearMap.pi_apply_eq_sum_univ (t · x)
    induction (Finset.univ : Finset κ) using Finset.induction with
    | empty => exact affineOn_const
    | insert i s n e => exact ((a i).const_mul.add e).congr fun _ _ => (Finset.sum_insert n).trans (congrArg (· + _) (mul_comm ..))
  have e := (e.add (affineOn_const (r := Φ (t · x) - l (t · x)))).concOn
  exact ⟨_, (e.continuousOn x i).eventually_lt ((d x i).add_const ε) (by simpa), _, e, fun y i => b _ (m y i), fun _ => id⟩

theorem affineAt_coord (m : h ∈ H) (k : Continuous h) (n : h x ≠ ⊤) : AffineAt H (fun x => (h x).toReal) x :=
  ⟨_, (tendsto_coord m k).eventually_ne n, affineOn_coord m k.continuousOn fun _ => id⟩

@[fun_prop, simp] theorem affineAt_const : AffineAt H (fun _ => r) x := ⟨_, univ_mem, affineOn_const⟩

@[fun_prop] theorem AffineAt.add (a : AffineAt H f x) (b : AffineAt H g x) : AffineAt H (fun x => f x + g x) x :=
  let ⟨_, m, a⟩ := a
  let ⟨_, n, b⟩ := b
  ⟨_, inter_mem m n, (a.mono inter_subset_left).add (b.mono inter_subset_right)⟩

@[fun_prop] theorem AffineAt.const_mul (a : AffineAt H f x) : AffineAt H (fun x => r * f x) x := a.imp fun _ a => ⟨a.1, a.2.const_mul⟩
@[fun_prop] theorem AffineAt.neg (a : AffineAt H f x) : AffineAt H (fun x => -f x) x := by simpa using a.const_mul (r := -1)

@[fun_prop] theorem AffineAt.sub (a : AffineAt H f x) (b : AffineAt H g x) : AffineAt H (fun x => f x - g x) x := by
  simpa only [sub_eq_add_neg] using a.add b.neg

@[fun_prop] theorem AffineAt.sum {s : Finset κ} {t : κ → X → ℝ} (a : ∀ i ∈ s, AffineAt H (t i) x) : AffineAt H (fun x => ∑ i ∈ s, t i x) x := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction t (AffineAt H · x) (fun _ _ => .add) affineAt_const a

theorem AffineAt.congr (a : AffineAt H f x) (e : g =ᶠ[boxes H x] f) : AffineAt H g x :=
  let ⟨_, m, a⟩ := a
  ⟨_, inter_mem m e, (a.mono inter_subset_left).congr fun _ i => i.2⟩

theorem AffineAt.concaveAt (a : AffineAt H f x) : ConcaveAt H f x := a.imp fun _ a => ⟨a.1, a.2.concOn⟩

@[fun_prop] theorem AffineAt.smoothAt (a : AffineAt H f x) : SmoothAt H f x :=
  ⟨1, fun _ => f, (· 0), by fun_prop, fun _ => a, .rfl⟩

end QuaternionForms.Walls
