import Gln.GaussianModel.SteinbergRankThree.Lamination.PoincareSeries.Convergence

noncomputable section

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Filter Topology MeasureTheory Cuts MulOpposite
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P Γ H κ : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H]
  {δ : ℝ}

theorem Cuts.exists_of_errors [OpensMeasurableSpace H] {L : Cuts K P H} {M : L.Sub} (c : IsClosed (M : Set L.Fun)) {E : κ → L.End}
    (e : ∀ k, Continuous (E k)) {ν : κ → σ → H → P → ℝ≥0} {τ} (w : ∀ k, IsWeight (ν k)) (w' : IsWeight τ) (p : 0 < δ)
    (h : ∀ u : κ → L.Fun, (∀ k, L.Le (u k) (ν k)) → ∃ s ∈ M, L.Le s τ ∧
      ∀ k, ∃ v, (L.Le v fun i g z => size (-δ) i * ν k i g z) ∧ E k (u k) - E k v = E k s)
    {u : κ → L.Fun} (b : ∀ k, L.Le (u k) (ν k)) : ∃ s ∈ M, ∀ k, E k s = E k (u k) := by
  choose s m l v n q using h
  let B := {u : κ → L.Fun // ∀ k, L.Le (u k) (ν k)}
  let next (x : B) : B := ⟨fun k => op (dilate K δ) • v x x.2 k, fun k => by
    simpa [← mul_assoc, ← size_add] using (le_dilate (t := δ)).2 (n x x.2 k)⟩
  let x (n : ℕ) : B := Nat.rec ⟨u, b⟩ (fun _ => next) n
  have t : Tendsto (fun n : ℕ => n * -δ) atTop atBot := tendsto_natCast_atTop_atTop.atTop_mul_const_of_neg (neg_neg_of_pos p)
  obtain ⟨S, h⟩ := NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (tendsto_zero_of_le w' (fun n => le_dilate.2 (l _ (x n).2)) (Nat.cofinite_eq_atTop ▸ t))
  refine ⟨S, c.mem_of_tendsto h (.of_forall fun _ => M.sum_mem fun _ _ => M.smul_mem _ (m ..)), fun k => ?_⟩
  refine tendsto_nhds_unique (h.map _ (e k)).tendsto_sum_nat ?_
  convert (((e k).tendsto 0).comp (tendsto_zero_of_le (w k) (fun n => le_dilate.2 ((x n).2 k)) t)).const_sub (E k (u k)) using 2 with n
  · induction n with
    | zero => simp [x]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have : (x (n + 1)).1 k = op (dilate K δ) • v _ (x n).2 k := rfl
      simp only [Function.comp_apply, this, map_smul, ← q, smul_smul, ← op_mul, ← dilate_add, smul_sub, sub_add_sub_cancel]
      congr 4; push_cast; ring
  · simp

theorem exists_stair {α : Type*} {p : α → σ → P → ℝ → Prop} (h : ∀ R, ∃ t, ∀ a, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, p a i z t) :
    ∃ b : ℕ → ℝ, ∀ a R, ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R, p a i z (b (level z)) := by
  choose b h using h
  exact ⟨b, fun a R => ((Set.finite_Iic R).eventually_all.2 fun R _ => h R a).mono fun i h z m => h _ (level_le.2 m) z (level_le.1 le_rfl)⟩

variable [Group Γ] [MulAction Γ P] [MulAction Γ H] [IsFoliation P Γ H] {j : Cocycle σ P Γ}

theorem Cocycle.Decays.bounded {τ : σ → H → P → ℝ≥0} (h : j.Decays τ) {C : Set H} (R) (c : IsCompact C) :
    ∀ᶠ t in atTop, ∀ γ : Γ, ∀ᶠ i in σ.𝒰, ∀ g ∈ C, γ⁻¹ • g ∈ C → ∀ z ∈ region P R, j.translate γ τ i g z ≤ size t i := by
  filter_upwards [eventually_ge_atTop 0,
    (eventually_cofinite.1 (h.small R 0 c)).eventually_all.2 fun γ _ => (h.1.translate j γ).eventually_le R c] with t p k γ
  by_contra n
  exact n ((k γ fun h => n (h.mono fun i h g x y z m => (h g x y z m).trans (size_mono p))).mono fun i h g x _ => h g x)

def solved {𝕜 : Coef} {A : κ → (P → Cl) → P → Cl} (l : ∀ k, IsLinear 𝕜 (A k)) (Y : Set P) (τ : P → ℝ≥0) (p : κ → Prop) :
    Submodule 𝕜.int (κ → P → Cl) where
  carrier := {h | (∀ k, IsFn 𝕜 (h k)) ∧ ∃ f ∈ Sec 𝕜 Y τ, ∀ k, p k → A k f = A k (h k)}
  zero_mem' := ⟨fun _ => isFn_zero, 0, zero_mem _, fun _ _ => rfl⟩
  add_mem' := fun ⟨a, f, m, e⟩ ⟨a', f', m', e'⟩ => ⟨fun k => (a k).add (a' k), _, add_mem m m', fun k p => by
    rw [Pi.add_apply, (l k).add m.1 m'.1, (l k).add (a k) (a' k), e k p, e' k p]⟩
  smul_mem' c h := fun ⟨a, f, m, e⟩ => ⟨fun k => (isFn_int c).mul (a k), _, Submodule.smul_mem _ c m, fun k p =>
    ((l k).smul c.2.1 m.1).trans (e k p ▸ ((l k).smul c.2.1 (a k)).symm)⟩

namespace Cocycle.Patches

variable [Finite κ] {L : Label K P Γ H} {Z : κ → Set H} {Y : κ → Set P} {μ τ : κ → σ → P → ℝ≥0} {A : κ → σ → (P → Cl) → P → Cl}

open Classical in
variable (Z τ) in
def total (i : σ) (g : H) (z : P) : ℝ≥0 := (Fintype.ofFinite κ).elems.sup fun k => if g ∈ Z k then τ k i z else 0

theorem le_total {k g} (m : g ∈ Z k) (i z) : τ k i z ≤ total Z τ i g z :=
  Finset.le_sup_of_le ((Fintype.ofFinite κ).complete k) (by simp [m])

theorem mul_total_le {a c i g z} (h : ∀ k, g ∈ Z k → a * τ k i z ≤ c) : a * total Z τ i g z ≤ c := by
  rw [total, NNReal.mul_finset_sup]; exact Finset.sup_le fun k _ => by split_ifs <;> simp [*]

theorem decays_total (p : j.Patches Z Y μ τ δ) : j.Decays (total Z τ) := by
  classical
  exact ⟨.finsetSup fun k _ => .ite (p.measurable k) (p.decays k).1 (.const 0), fun R t c =>
    (eventually_all.2 fun k => (p.decays k).small R t c).mono fun γ h => (eventually_all.2 h).mono fun i h g x y z m =>
      mul_total_le fun k _ => h k g x y z m⟩

theorem onto_of_near (p : j.Patches Z Y μ τ δ) (a : ∀ k, IsOper (A k))
    (h : ∀ᶠ 𝕜 in atTop, ∀ R t, ∀ᶠ i in σ.𝒰, ∀ g, ∀ h ∈ Submodule.pi .univ fun k => Sec 𝕜 (Y k) (μ k i),
      ∃ f ∈ Sec 𝕜 (region P R) (total Z τ i g), ∀ k, g ∈ Z k → ∀ z ∈ region P R, ‖A k i f z - A k i (h k) z‖₊ ≤ size t i) (u : κ → L.Fun) :
    ∃ s ∈ L.sections j, ∀ k, L.only (Z k) (L.app (A k) s) = L.only (Z k) (L.app (A k) (u k)) := by
  classical
  lamination_instances P Γ H
  have d := p.decays_total
  choose b₀ l₀ using fun k => exists_le (s := L.only .univ (u k)) (by simp [only_only])
  obtain ⟨b, l⟩ := exists_stair (p := fun (γ : Γ) i z t => ∀ g ∈ L.window, γ⁻¹ • g ∈ L.window → j.translate γ (total Z τ) i g z ≤ size t i)
    fun R => (d.bounded R L.bounded).exists.imp fun t h γ => (h γ).mono fun i h z m g x y => h g (subset_closure x) (subset_closure y) z m
  let ν₀ (k) (i : σ) (g : H) (z : P) := stair (b₀ k) i g z ⊔ size δ i * stair b i g z
  have w₀ (k) : IsWeight (ν₀ k) := (isMetric_stair _).1.sup ((IsMetric.size δ).mul (isMetric_stair b)).1
  let ν (k i g z) := if z ∈ Y k then μ k i z ⊓ ν₀ k i g z else ν₀ k i g z
  have le_ν {k i g z c} : c ≤ ν k i g z ↔ (z ∈ Y k → c ≤ μ k i z) ∧ c ≤ ν₀ k i g z := by simp only [ν]; split_ifs <;> simp [*]
  have w (k) : IsWeight (ν k) := ⟨fun R => (IsStep.const ()).mono fun _ _ _ => rfl,
    fun R g => ((w₀ k).le R g).imp fun _ h => h.mono fun i h z m => (le_ν.1 le_rfl).2.trans (h z m)⟩
  have this (k) : ∀ᶠ t in atBot, L.Le (op (dilate K t) • L.only .univ (u k)) (ν k) := by
    obtain ⟨⟨R, r⟩, c, x⟩ := And.intro (p.bounded k) (p.ge k)
    obtain ⟨c', y⟩ := ((isMetric_stair (σ := σ) (P := P) (b₀ k)).eventually_le R L.bounded).exists
    filter_upwards [eventually_le_atBot 0, eventually_le_atBot (c - c')] with t n n'
    refine (le_dilate.2 (l₀ k)).mono fun _ => (x.and y).mono fun i h g m z _ => le_ν.2 ⟨fun k => ?_, ?_⟩
    · grw [h.2 g (subset_closure m) z (r k), n', ← size_add, sub_add_cancel, h.1 z k]
    · exact mul_le_of_le_one_of_le (size_le_one.2 n) le_sup_left
  obtain ⟨t, q⟩ := (eventually_all.2 this).exists
  obtain ⟨s, m, e⟩ := exists_of_errors (M := L.sections j) (E := fun k => L.only (Z k) * L.app (A k)) Label.isClosed_sections
    (fun k => (continuous_only _).comp (Jets.continuous_app (a k))) w (isMetric_stair b).1 p.pos (fun u q => by
      obtain ⟨φ, x, e⟩ := transfer (τ := fun _ => total Z τ) (fun k => ((Models.var k).app (a k)).only (p.measurable k))
        (fun k => ((Models.var ()).app (a k)).only (p.measurable k)) w (fun _ => d.1) q (h.mono fun 𝕜 h => by
          filter_upwards [L.shadow_obeys 𝕜 u ν] with x o F R t ε n
          choose R' r using p.bounded
          filter_upwards [h R t, eventually_all.2 fun k => o.2.2 k (R' k)] with i h o
          obtain ⟨f, m, e⟩ := h (x.g i) (x.f i) fun k _ => Sec_mono (r k) (fun z => (le_ν.1 le_rfl).1) (o k)
          refine ⟨fun _ => f, fun _ => Sec_mono subset_rfl (fun z _ => le_mul_of_one_le_left' (one_le_size.2 n.le)) m, fun k _ z r => ?_⟩
          dsimp only; split_ifs with y; exacts [e k y z r, by simp])
      refine ⟨L.series j (φ ()), Label.series_mem _, ?_, fun k => ⟨-L.only (Z k) (L.series j (φ ()) - φ ()), .neg ?_, ?_⟩⟩
      · simpa using Label.le_series_tail (ρ := stair b) (x ()) d ∅ fun γ _ R => (l γ R).mono fun i l g x y z m => l z m g x y
      · refine (Label.le_series_sub (ρ := fun i g z => if g ∈ Z k then size (-δ) i * ν k i g z else stair b i g z) (x ()) d fun γ n R => ?_).only
          (p.measurable k) fun _ => .of_forall (by simp +contextual)
        filter_upwards [l γ R, eventually_all.2 fun k' => eventually_imp_distrib_left.2 (p.small k' k n)] with i l h g x y z m
        split_ifs with c
        · rw [size_neg, le_inv_mul_iff₀ (size_pos ..)]
          refine le_ν.2 ⟨fun r => ?_, le_sup_of_le_right (mul_le_mul_right (l z m g x y) _)⟩
          rw [← le_inv_mul_iff₀ (size_pos ..), ← size_neg]
          exact mul_total_le fun k' c' => h k' ⟨_, c', by simpa⟩ z r
        · exact l z m g x y
      · simp [← e k, ← only_app _ (a k), only_only (p.measurable k) (p.measurable k)]) q
  refine ⟨op (dilate K (-t)) • s, Submodule.smul_mem _ _ m, fun k => ?_⟩
  simp only [Module.End.mul_apply] at e
  simp only [map_smul, e k, smul_smul, ← op_mul, ← dilate_add]
  simp [← only_app _ (a k), only_only (p.measurable k)]

theorem onto (p : j.Patches Z Y μ τ δ) (w : ∀ k, Z k ⊆ L.window) (a : ∀ k, IsOper (A k))
    (h : ∀ k, ∀ᶠ 𝕜 in atTop, ∀ R, ∀ᶠ i in σ.𝒰, ∀ h ∈ Sec 𝕜 (Y k) (μ k i), ∃ f ∈ Sec 𝕜 (region P R) (τ k i),
      A k i f = A k i h ∧ ∀ k' ≠ k, (Z k ∩ Z k').Nonempty → A k' i f = 0) (u : κ → L.Fun) :
    ∃ s ∈ L.sections j, ∀ k, L.only (Z k) (L.app (A k) s) = L.only (Z k) (L.app (A k) (u k)) := by
  classical
  refine p.onto_of_near a ((eventually_all.2 fun k => (h k).and (a k).eventually).mono fun 𝕜 h R t => ?_) u
  filter_upwards [eventually_all.2 fun k => (h k).1 R, eventually_all.2 fun k => (h k).2.1] with i h l g v m
  suffices v ∈ solved l (region P R) (total Z τ i g) (g ∈ Z ·) from this.2.imp fun f h => ⟨h.1, fun k x => by simp [h.2 k x]⟩
  refine SetLike.le_def.1 (Submodule.iSup_map_single.ge.trans (iSup_le fun k => ?_)) m
  rintro _ ⟨v, m, rfl⟩
  refine ⟨fun k' => by rcases eq_or_ne k' k with rfl | n <;> simp [*, m.1, show IsFn 𝕜 (0 : P → Cl) from isFn_zero], ?_⟩
  by_cases x : g ∈ Z k
  · obtain ⟨f, b, e, e'⟩ := h k v m
    refine ⟨f, Sec_mono subset_rfl (fun z _ => le_total x i z) b, fun k' y => ?_⟩
    rcases eq_or_ne k' k with rfl | n
    · simpa
    · simp [n, e' k' n ⟨g, x, y⟩, (l k').zero]
  · exact ⟨0, zero_mem _, fun k' y => by simp [show k' ≠ k by rintro rfl; exact x y]⟩

theorem onto_of_errors (p : j.Patches Z Y μ τ δ) (w : ∀ k, Z k ⊆ L.window) (a : ∀ k, IsOper (A k))
    (b : ∀ k, ∀ᶠ 𝕜 in atTop, ∀ R, ∃ t, ∀ᶠ i in σ.𝒰, ∀ h ∈ Sec 𝕜 (Y k) (μ k i), ∀ z ∈ region P R, ‖A k i h z‖₊ ≤ size t i)
    (h : ∀ k, ∀ᶠ 𝕜 in atTop, ∀ R, ∀ᶠ i in σ.𝒰, ∀ h ∈ Sec 𝕜 (Y k) (μ k i), ∃ f ∈ Sec 𝕜 (region P R) (τ k i),
      (∃ e ∈ Sec 𝕜 (Y k) (size (-δ) i • μ k i), A k i f = A k i h + A k i e) ∧
        ∀ k' ≠ k, (Z k ∩ Z k').Nonempty → ∃ e ∈ Sec 𝕜 (Y k') (size (-δ) i • μ k' i), A k' i f = A k' i e) (u : κ → L.Fun) :
    ∃ s ∈ L.sections j, ∀ k, L.only (Z k) (L.app (A k) s) = L.only (Z k) (L.app (A k) (u k)) := by
  classical
  refine p.onto_of_near a ((eventually_all.2 fun k => ((h k).and (b k)).and (a k).eventually).mono fun 𝕜 h R t => ?_) u
  choose c b using fun k => (h k).1.2 R
  filter_upwards [eventually_all.2 fun k => (h k).1.1 R, eventually_all.2 fun k => (h k).2.1, eventually_all.2 b,
    size_le_const (inv_pos.2 ell_pos) (neg_neg_of_pos p.pos)] with i h l b d g v m
  set M := Submodule.pi .univ fun k => Sec 𝕜 (Y k) (μ k i)
  let N := solved l (region P R) (total Z τ i g) (g ∈ Z ·)
  have step : M ≤ N ⊔ (ℓ : 𝕜.int) • M := by
    refine Submodule.iSup_map_single.ge.trans (iSup_le fun k => ?_)
    rintro _ ⟨v, m, rfl⟩
    have o (k') : IsFn 𝕜 ((Pi.single k v : κ → P → Cl) k') := by rw [Pi.single_apply]; split_ifs; exacts [m.1, isFn_zero]
    by_cases x : g ∈ Z k; swap
    · exact Submodule.mem_sup_left ⟨o, 0, zero_mem _, fun k' y => by simp [show k' ≠ k by rintro rfl; exact x y]⟩
    obtain ⟨f, b, e, e'⟩ := h k v m
    have this (k') : ∃ e ∈ Sec 𝕜 (Y k') (size (-δ) i • μ k' i), g ∈ Z k' → A k' i f = A k' i ((Pi.single k v : κ → P → Cl) k') + A k' i e := by
      by_cases y : g ∈ Z k'
      · rcases eq_or_ne k' k with rfl | n
        · simpa [y]
        · simpa [n, y, (l k').zero] using e' k' n ⟨g, x, y⟩
      · exact ⟨0, zero_mem _, y.elim⟩
    choose e n q using this
    refine Submodule.mem_sup.2 ⟨Pi.single k v + e, ⟨fun k => (o k).add (n k).1, f, Sec_mono subset_rfl (fun z _ => le_total x i z) b,
      fun k y => (q k y).trans ((l k).add (o k) (n k).1).symm⟩, -e, neg_mem ⟨(ℓ : Cl)⁻¹ • e, fun k _ => ⟨?_, fun z y => ?_⟩, ?_⟩, by simp⟩
    · exact (isFn_const (inv_mem (natCast_mem 𝕜 ℓ))).mul (n k).1
    · have := ((n k).2 z y).trans (mul_le_mul_left d _)
      simpa using (le_inv_mul_iff₀ ell_pos).1 this
    · exact smul_inv_smul₀ (α := Cl) (Nat.cast_ne_zero.2 (Nat.cast_ne_zero.1 ell_pos.ne')) e
  have steps (n) : M ≤ N ⊔ (ℓ : 𝕜.int) ^ n • M := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine step.trans (sup_le le_sup_left ((smul_mono_right _ ih).trans ?_))
      rw [Submodule.smul_sup', pow_succ', mul_smul]; exact sup_le_sup_right (Submodule.smul_le_self_of_tower ..) _
  obtain ⟨n, x⟩ := (eventually_all.2 fun k => ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (inv_lt_one_of_one_lt₀ one_lt_ell)).mul_const
    (size (c k) i)).eventually_le_const (u := size t i) (by simp)).exists
  obtain ⟨v, ⟨o, f, r, e⟩, _, ⟨v', m', rfl⟩, rfl⟩ := Submodule.mem_sup.1 (steps n m)
  refine ⟨f, r, fun k y z r => le_trans ?_ (x k)⟩
  have o' := (m' k trivial).1
  have s : (ℓ : Cl) ^ n ∈ 𝕜 := pow_mem (natCast_mem ..) _
  change ‖_ - A k i (v k + (ℓ : Cl) ^ n • v' k) z‖₊ ≤ _
  rw [(l k).add (o k) (g := (ℓ : Cl) ^ n • v' k) ((isFn_const s).mul o'), (l k).smul s o']
  simpa [e k y] using mul_le_mul_right (b k _ (m' k trivial) z r) ((ℓ : ℝ≥0) ^ n)⁻¹

end Cocycle.Patches

end SteinbergRankThree.Lam
