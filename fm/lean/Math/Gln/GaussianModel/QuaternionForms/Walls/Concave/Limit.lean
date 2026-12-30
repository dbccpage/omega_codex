import Gln.GaussianModel.QuaternionForms.Walls.Concave.Locality

noncomputable section
namespace QuaternionForms.Walls.Concave
open Set Function Filter Topology MeasureTheory
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

theorem exists_perm {ι β : Type} [Fintype ι] {f g : ι → β} (e : Finset.univ.val.map f = Finset.univ.val.map g) : ∃ σ : Equiv.Perm ι, g ∘ σ = f := by
  classical
  have (b : β) : {i // f i = b} ≃ {i // g i = b} := Fintype.equivOfCardEq <| by
    have := congr(Multiset.count b $e)
    simp only [Multiset.count_map, @eq_comm _ b] at this
    rwa [Fintype.card_subtype, Fintype.card_subtype]
  exact ⟨.ofFiberEquiv this, funext (Equiv.ofFiberEquiv_map this)⟩

variable {X ι α β : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] {H : Set (X → ℝ≥0∞)} [IsCone H] [Boxed H]
  [LocallyCompactSpace X] {𝓕 : Filter α} {K L : Set X} {φ : X → ℝ} {i : ι}

namespace Setup

structure Approx (S : Setup H ι) (𝓕 : Filter α) (K : Set X) (i : ι) (f : X → ℝ) (ψ : α → X → ℝ) : Prop where
  proper (a) : S.Proper i (ψ a)
  near : ∀ δ > 0, ∀ᶠ a in 𝓕, Near H K δ (ψ a) f

variable {S : Setup H ι}

section
variable {f g : X → ℝ} {ψ χ : α → X → ℝ}

theorem approx_const (p : S.Proper i f) : S.Approx 𝓕 K i f fun _ => f := ⟨fun _ => p, fun _ q => .of_forall fun _ => .refl q.le⟩

theorem approx_of_near {ψ : ℕ → X → ℝ} (p : ∀ n, S.Proper i (ψ n)) (h : ∀ n : ℕ, Near H K (1 / (n + 1)) (ψ n) f) : S.Approx atTop K i f ψ :=
  ⟨p, fun _ q => (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const q).mono fun n => (h n).le⟩

theorem Approx.mono (a : S.Approx 𝓕 K i f ψ) (s : L ⊆ K) : S.Approx 𝓕 L i f ψ := ⟨a.1, fun δ p => (a.2 δ p).mono fun _ n => n.mono s⟩
theorem Approx.congr (a : S.Approx 𝓕 K i f ψ) (e : EqOn f g K) : S.Approx 𝓕 K i g ψ := ⟨a.1, fun δ p => (a.2 δ p).mono fun _ n => n.congr e⟩

theorem Approx.comp {𝓖 : Filter β} {u : β → α} (a : S.Approx 𝓕 K i f ψ) (t : Tendsto u 𝓖 𝓕) : S.Approx 𝓖 K i f fun b => ψ (u b) :=
  ⟨fun _ => a.1 _, fun δ p => t.eventually (a.2 δ p)⟩

theorem Approx.add (a : S.Approx 𝓕 K i f ψ) (b : S.Approx 𝓕 K i g χ) : S.Approx 𝓕 K i (f + g) fun a => ψ a + χ a :=
  ⟨fun _ => S.proper_add (a.1 _) (b.1 _), fun δ p => by filter_upwards [a.2 _ (half_pos p), b.2 _ (half_pos p)] with _ u v; simpa using u.add v⟩

theorem Approx.smul {r : ℝ≥0} (a : S.Approx 𝓕 K i f ψ) (q : 0 < r) : S.Approx 𝓕 K i ((r : ℝ) • f) fun a => (r : ℝ) • ψ a :=
  ⟨fun _ => S.proper_smul (a.1 _) q, fun δ p => (a.2 (δ / r) (by positivity)).mono fun _ n => (n.smul r.coe_nonneg).le (by field_simp; rfl)⟩

theorem Approx.move (a : S.Approx 𝓕 K i f ψ) (k : IsCompact K) (j) : ∃ χ, S.Approx 𝓕 K j f χ ∧ ∀ a, Near H K 0 (χ a) (ψ a) := by
  choose χ p _ e using fun n => S.exists_proper j k (S.pot (a.1 n))
  exact ⟨χ, ⟨p, fun δ q => (a.2 δ q).mono fun n h => by simpa using (Near.of_eq 1 (e n)).trans h⟩, fun n => .of_eq 1 (e n)⟩

variable (S i) in
theorem exists_approx (k : IsCompact K) (c : IsUniformLimitOfMinima H K f) : ∃ ψ : ℕ → X → ℝ, S.Approx atTop K i f ψ := by
  have (n : ℕ) : ∃ ψ, S.Proper i ψ ∧ Near H K (1 / (n + 1)) ψ f := by
    obtain ⟨p, ⟨u, w, m, t, e⟩, l⟩ := c (1 / (n + 1)) (by positivity)
    obtain ⟨ψ, q, -, h⟩ := S.exists_proper i k (S.potential_of_isMin m)
    exact ⟨ψ, q, ((Near.of_eq 1 h).trans (t.near fun x m => by rw [e x m, add_sub_cancel_right, abs_sub_comm]; exact l x m)).le (by simp)⟩
  choose ψ p h using this
  exact ⟨ψ, approx_of_near p h⟩

end

variable [Fintype ι] [DecidableEq ι] {z : (ι → X → ℝ) → Measure X} {f : ι → X → ℝ} {ψ χ : α → ι → X → ℝ}

theorem approx_update {g w} (a : ∀ j, S.Approx 𝓕 K j (f j) (ψ · j)) (b : S.Approx 𝓕 K i g w) (j) :
    S.Approx 𝓕 K j (update f i g j) fun a => update (ψ a) i (w a) j := by
  obtain rfl | n := eq_or_ne j i
  · simpa
  · simpa [n] using a j

variable (S z) in
def IsLim (f : ι → X → ℝ) (ν : Measure X) : Prop :=
  ∀ ⦃K⦄ ⦃ψ : ℕ → ι → X → ℝ⦄, IsCompact K → (∀ i, S.Approx atTop K i (f i) (ψ · i)) → Conv (inside H K) (fun n => z (ψ n)) ν

variable (S z) in
structure AreLims (μ : Multiset (X → ℝ) → Measure X) : Prop where
  inner (c) : (μ c).InnerRegular
  card {c} : c.card ≠ Fintype.card ι → μ c = 0
  conv (f : ι → X → ℝ) : S.IsLim z f (μ (Finset.univ.val.map f))

namespace IsZeros
variable (Z : S.IsZeros z)
include Z

theorem mass_le [𝓕.NeBot] (k : IsCompact K) (a : ∀ j, S.Approx 𝓕 K j (f j) (ψ · j)) (l : IsCompact L) (s : L ⊆ inside H K) :
    ∃ D > 0, ∀ᶠ a in 𝓕, (z (ψ a)).real L ≤ D := by
  obtain ⟨I, e⟩ : ∃ I : Finset ι, ∀ a, ∀ i ∉ I, ψ a i = f i := ⟨.univ, by simp⟩
  have := Z.finite
  induction I using Finset.induction generalizing f ψ L with
  | empty => exact ⟨(z f).real L + 1, by positivity, .of_forall fun a => by simp [show ψ a = f from funext fun i => e a i (by simp)]⟩
  | insert i I _ ih =>
    obtain ⟨M, m, o, u, v⟩ := exists_between l s
    obtain ⟨A, A', P, -, -, le⟩ := S.exists_properMinimum_pair_measure_le_integral i l m u
    have h {A} (p : S.Proper i A) := ih (approx_update a (approx_const p)) m v (by grind)
    obtain ⟨D, _, d⟩ := h P.1
    obtain ⟨D', _, d'⟩ := h P.2
    obtain ⟨b, n⟩ := ((a i).2 1 one_pos).exists
    obtain ⟨C, c⟩ := S.bounded (S.pot ((a i).1 b))
    have c : Near H K C (ψ b i) 0 := ⟨0, zero_mem _, fun x _ => by simpa [abs_of_nonneg (S.nonneg (S.pot ((a i).1 b)) x)] using c x⟩
    refine ⟨(1 + 1 + C) * (D + D'), by positivity, ?_⟩
    filter_upwards [d, d', (a i).2 1 one_pos] with t d d' r
    have := (Z.slot (fun j => (a j).1 t) i).estimate k v o P ((a i).1 t) (fun _ => integrable_zero ..) ((r.trans n.symm).trans c)
    simp only [update_eq_self, Pi.zero_apply, integral_zero, sub_zero] at this
    grw [le, le_abs_self (∫ _, _ ∂_), this, d, d']

theorem tendsto_update [𝓕.NeBot] {w} (k : IsCompact K) (a : ∀ j, S.Approx 𝓕 K j (f j) (ψ · j)) (b : S.Approx 𝓕 K i (f i) w)
    (c : IsCompactlySupportedIn (inside H K) φ) : Tendsto (fun a => ∫ x, φ x ∂z (ψ a) - ∫ x, φ x ∂z (update (ψ a) i (w a))) 𝓕 (𝓝 0) := by
  have := Z.finite
  obtain ⟨L, l, o, u, v⟩ := exists_between c.2 c.3
  obtain ⟨D, _, d⟩ := Z.mass_le k a l v
  obtain ⟨D', _, d'⟩ := Z.mass_le k (approx_update a b) l v
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  obtain ⟨η, q, hη⟩ := exists_pos_mul_lt (half_pos p) (D + D')
  obtain ⟨A, A', P, n⟩ := S.exists_near i ⟨c.1, c.2, u⟩ l q
  obtain ⟨E, _, e⟩ := Z.mass_le k (approx_update a (approx_const P.1)) l v
  obtain ⟨E', _, e'⟩ := Z.mass_le k (approx_update a (approx_const P.2)) l v
  obtain ⟨δ, r, hδ⟩ := exists_pos_mul_lt (half_pos p) (E + E')
  filter_upwards [d, d', e, e', (a i).2 _ (half_pos r), b.2 _ (half_pos r)] with t d d' e e' s s'
  have M := Z.slot (fun j => (a j).1 t) i
  have h := M.estimate k v o P ((a i).1 t) (fun _ => S.integrable (S.pot (b.1 t))) (s.trans s'.symm)
  rw [← M.reciprocity k v o P (b.1 t) (.refl le_rfl), update_eq_self, add_halves] at h
  have x := n (z (ψ t))
  have y := n (z (update (ψ t) i (w t)))
  grw [e, e'] at h
  grw [d] at x
  grw [d'] at y
  rw [abs_le] at h x y
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [h.1, h.2, x.1, x.2, y.1, y.2]

theorem tendsto_sub [𝓕.NeBot] (k : IsCompact K) (a : ∀ j, S.Approx 𝓕 K j (f j) (ψ · j)) (b : ∀ j, S.Approx 𝓕 K j (f j) (χ · j))
    (c : IsCompactlySupportedIn (inside H K) φ) : Tendsto (fun a => ∫ x, φ x ∂z (ψ a) - ∫ x, φ x ∂z (χ a)) 𝓕 (𝓝 0) := by
  suffices ∀ I : Finset ι, Tendsto (fun a => ∫ x, φ x ∂z (ψ a) - ∫ x, φ x ∂z (I.piecewise (χ a) (ψ a))) 𝓕 (𝓝 0) by simpa using this .univ
  intro I
  induction I using Finset.induction with
  | empty => simp
  | insert i I _ ih =>
    simpa [Finset.piecewise_insert] using ih.add <| Z.tendsto_update (f := f) (ψ := fun a => I.piecewise (χ a) (ψ a)) k
      (fun j => by by_cases m : j ∈ I <;> simp [m, a j, b j]) (b i) c

theorem exists_lim (f : ι → X → ℝ) : ∃ ν : Measure X, ν.InnerRegular ∧ S.IsLim z f ν := by
  obtain ⟨ν, r, h⟩ := exists_conv (α := {p : Set X × (ℕ → ι → X → ℝ) // IsCompact p.1 ∧ ∀ i, S.Approx atTop p.1 i (f i) (p.2 · i)})
    (V := fun p => inside H p.1.1) (m := fun p n => z (p.1.2 n)) (fun _ _ => Z.finite _) (fun _ => isOpen_inside) fun p q φ c => by
      rw [← prod_atTop_atTop_eq]
      simpa [Real.dist_eq] using (Z.tendsto_sub (𝓕 := atTop ×ˢ atTop) (ψ := fun n : ℕ × ℕ => p.1.2 n.1) (χ := fun n => q.1.2 n.2) (p.2.1.inter q.2.1)
        (fun j => ((p.2.2 j).mono inter_subset_left).comp tendsto_fst) (fun j => ((q.2.2 j).mono inter_subset_right).comp tendsto_snd)
        (c.mono fun _ m => inter_mem m.1 m.2)).abs
  exact ⟨ν, r, fun K ψ k a => h ⟨(K, ψ), k, a⟩⟩

theorem integral_swap {j u w} (k : IsCompact K) (n : i ≠ j) (p : ∀ l, S.Proper l (f l)) (a : S.Proper i u) (b : S.Proper j w)
    (e : Near H K 0 u (f j)) (h : Near H K 0 w (f i)) (c : IsCompactlySupportedIn (inside H K) φ) : ∫ x, φ x ∂z (update (update f j w) i u) = ∫ x, φ x ∂z f := by
  have := Z.finite
  obtain ⟨L, l, o, s, v⟩ := exists_between c.2 c.3
  have q {i A} (a : S.Proper i A) (l) : S.Proper l (update f i A l) := by grind
  refine eq_of_forall_dist_le fun ε r => ?_
  obtain ⟨η, r, hη⟩ := exists_pos_mul_lt r ((z f).real L + (z (update (update f j w) i u)).real L)
  obtain ⟨A, A', P, d⟩ := S.exists_near i ⟨c.1, c.2, s⟩ l r
  have x := (Z.slot p i).reciprocity' k v o P (p i) h.symm (S.pot b)
  have y := (Z.slot (q b) i).reciprocity' k v o P a e (S.pot (p j))
  have t {A} (a : S.Proper i A) := (Z.slot (q a) j).comm (p j) b
  simp only [update_comm n, update_eq_self] at x t
  have d₁ := abs_le.1 (d (z f))
  have d₂ := abs_le.1 (d (z (update (update f j w) i u)))
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith [t P.1, t P.2, d₁.1, d₁.2, d₂.1, d₂.2]

theorem isLim_perm {ν} (h : S.IsLim z f ν) (σ : Equiv.Perm ι) : S.IsLim z (f ∘ σ) ν := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => exact h
  | mul_swap σ i j n ih =>
    intro K ψ k a
    obtain ⟨u, p, e⟩ := (a j).move k i
    obtain ⟨w, q, e'⟩ := (a i).move k j
    have c := ih (ψ := fun n => update (update (ψ n) j (w n)) i (u n)) k fun l => by
      convert approx_update (approx_update a q) p l using 1
      simp only [update_apply, comp_apply, Equiv.Perm.mul_apply]
      grind
    exact ⟨c.1, fun _ => Z.finite _, fun t => (c.tendsto t).congr fun m => Z.integral_swap k n (fun l => (a l).1 m) (p.1 m) (q.1 m) (e m) (e' m) t⟩

theorem exists_lims : ∃ μ, S.AreLims z μ := by
  have (c : Multiset (X → ℝ)) : ∃ ν : Measure X, ν.InnerRegular ∧ (c.card ≠ Fintype.card ι → ν = 0) ∧ ∀ f, Finset.univ.val.map f = c → S.IsLim z f ν := by
    by_cases e : ∃ f : ι → X → ℝ, Finset.univ.val.map f = c
    · obtain ⟨f, rfl⟩ := e
      obtain ⟨ν, r, h⟩ := Z.exists_lim f
      refine ⟨ν, r, by simp, fun g e => ?_⟩
      obtain ⟨σ, rfl⟩ := exists_perm e
      exact Z.isLim_perm h σ
    · exact ⟨0, inferInstance, by simp, fun f h => (e ⟨f, h⟩).elim⟩
  choose μ a b c using this
  exact ⟨μ, a, b _, fun f => c _ f rfl⟩

end IsZeros
end Setup
end QuaternionForms.Walls.Concave
