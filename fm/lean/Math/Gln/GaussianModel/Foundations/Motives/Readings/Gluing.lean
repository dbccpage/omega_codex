import Gln.GaussianModel.Foundations.Motives.Readings.SampleSpaces
import Gln.GaussianModel.Foundations.Motives.Readings.RegisterFlags
import Gln.GaussianModel.Foundations.Motives.Limits.Main

noncomputable section
namespace GaussianFoundations.Motives
open Set Filter Topology GaussianFoundations.Flag
variable {L : Lin} [World L] {ℓ : ℕ} {I : Type} {𝒰 : Ultrafilter ℕ}

namespace SubspaceLimitRule
open Lin.Map
variable {Λ : SubspaceLimitRule 𝒰 L L} {f g : ℕ → L.Map Unit Unit} {f' g' : L.Map Unit Unit}

theorem to_comp (k : Λ.To (fun n => (g n).graph) g'.graph) (h : Λ.To (fun n => (f n).graph) f'.graph) : Λ.To (fun n => (g n * f n).graph) (g' * f').graph := by
  change Λ.To (fun n => ((g n).comp (f n)).graph) (g'.comp f').graph
  simp only [graph_comp]; exact ((h.comap _).inf ((k.comap _).comap _)).map _

theorem eventually_aut (τ : ℕ → Aut L) : ∀ᶠ Λ in limiterFilter 𝒰 L, ∃ σ : Aut L, Λ.To (fun n => Aut.graph (τ n)) (Aut.graph σ) := by
  have one (τ : ℕ → Aut L) : ∀ᶠ Λ in limiterFilter 𝒰 L, ∃ g : L.Map Unit Unit, Λ.To (fun n => Aut.graph (τ n)) g.graph :=
    (eventually_to (.of_ht_le (.of_forall fun n => neutral_iff_le.1 (τ n).2.1))).mono fun Λ h =>
      ⟨ofGraph _ ((h.map _).unique (by simpa using Λ.to_top)) ((h.comap _).unique (by simpa using Λ.to_bot)), by rwa [graph_ofGraph]⟩
  filter_upwards [one τ, one fun n => (τ n)⁻¹, eventually_const 𝒰 (1 : L.Map Unit Unit).graph] with Λ ⟨f, h⟩ ⟨g, k⟩ o
  exact ⟨⟨⟨f, g, graph_injective ((to_comp h k).unique (by simpa using o)), graph_injective ((to_comp k h).unique (by simpa using o))⟩,
    h.neutral (.of_forall fun n => (τ n).2.1), k.neutral (.of_forall fun n => (τ n).2.2)⟩, h⟩

theorem eventually_chart [Countable I] {q : (I →₀ ℝ) → L.SubspaceFlag} (h : ∀ c c', pair (q c) (q c') = c.sum fun i a => a * c' i) :
    ∀ᶠ Λ in limiterFilter 𝒰 L, ∀ c, Λ.Tends (fun _ => q c) (q c) := by
  have add : Additive q := additive_of_pair fun _ _ _ => by simp [h, mul_add]
  filter_upwards [eventually_tends_const 𝒰 (q 0), eventually_countable_forall.2 fun a : I × ℚ => eventually_tends_const 𝒰 (q (.single a.1 a.2))] with Λ zero rat c
  induction c using Finsupp.induction_linear with
  | zero => exact zero
  | add c c' a b => simpa only [add c c'] using a.add b
  | single i a =>
    refine .of_near fun ε p => ?_
    obtain ⟨r, near⟩ := exists_rat_near a p
    have : d2 (q (.single i r)) (q (.single i a)) ≤ ε := (le_of_sq_le_sq (by simp [d2_sq, ← pair_self, h]; linarith) (abs_nonneg _)).trans near.le
    exact ⟨_, _, rat (i, r), .of_forall fun _ => this, this⟩

end SubspaceLimitRule

namespace GaussianModel
variable (G : GaussianModel L ℓ I) {A T : Finset I}

theorem gate_one (T) : G.gate T 1 = 1 := by simpa using G.gate_mul (T := T) (γ := 1) (δ := 1) .one .one

theorem q_zero (T) : G.q T 0 = 0 := eq_of_le_pair (by simp [← pair_self, G.pair_q])

def chart (T : Finset I) (γ : Gate I (Fin ℓ)) (c : I →₀ ℝ) : L.SubspaceFlag := G.gate T γ • G.q T c

def Fits (T : Finset I) (γ : Gate I (Fin ℓ)) (c : I →₀ ℝ) : Prop := GateOn T γ.1 ∧ c.support ⊆ T

theorem exists_split [DecidableEq I] (l : A ⊆ T) : ∃ τ ∈ Aut.on (L := L) (range G.site), ∀ {γ c},
    (Fits A γ c → τ • G.chart T γ c = G.chart A γ c) ∧ (Fits (T \ A) γ c → τ • G.chart T γ c = G.chart (T \ A) γ c) := by
  obtain ⟨τ, o, h⟩ := G.product (Finset.disjoint_sdiff (s := A) (t := T))
  simp only [Finset.disjUnion_eq_union, Finset.union_sdiff_of_subset l] at h
  refine ⟨τ⁻¹, inv_mem (On.mono o (image_subset_range ..)), fun {γ c} => ⟨fun f => inv_smul_eq_iff.2 (.symm ?_), fun f => inv_smul_eq_iff.2 (.symm ?_)⟩⟩
  · simpa [q_zero, chart] using h (δ := 1) (c' := 0) f.1 .one f.2 (by simp)
  · simpa [q_zero, chart] using h (γ := 1) (c := 0) .one f.1 (by simp) f.2

structure Glued where
  T : ℕ → Finset I
  top : Tendsto T atTop atTop
  fits (γ : Gate I (Fin ℓ)) (c) : ∀ᶠ n in atTop, Fits (T n) γ c
  Φ : ℕ → Aut L
  on (n) : Φ n ∈ Aut.on (range G.site)
  Y : Gate I (Fin ℓ) → (I →₀ ℝ) → L.SubspaceFlag
  eq {n γ c} : Fits (T n) γ c → Y γ c = Φ n • G.chart (T n) γ c

variable [Countable I]

theorem nonempty_glued : Nonempty G.Glued := by
  classical
  obtain ⟨T, mono, top⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset I)
  have fits (γ : Gate I (Fin ℓ)) (c) : ∀ᶠ n in atTop, Fits (T n) γ c := (Gate.exists_finset γ).elim fun S g =>
    ((top.eventually_ge_atTop S).mono fun _ l => g.mono (mod_cast l)).and (top.eventually_ge_atTop _)
  obtain ⟨Φ, on, step⟩ : ∃ Φ : ℕ → Aut L, (∀ n, Φ n ∈ Aut.on (range G.site)) ∧
      ∀ {n γ c}, Fits (T n) γ c → Φ (n + 1) • G.chart (T (n + 1)) γ c = Φ n • G.chart (T n) γ c := by
    choose τ o h using fun n : ℕ => G.exists_split (mono n.le_succ)
    obtain ⟨Φ, zero, succ⟩ : ∃ Φ : ℕ → Aut L, Φ 0 = 1 ∧ ∀ n, Φ (n + 1) = Φ n * τ n := ⟨fun n => ((List.range n).map τ).prod, by simp [List.range_succ]⟩
    refine ⟨Φ, fun n => ?_, fun {n γ c} f => by rw [succ, mul_smul, (h n).1 f]⟩
    induction n with
    | zero => rw [zero]; exact one_mem _
    | succ n k => rw [succ]; exact mul_mem k (o n)
  have stable {n γ c} (f : Fits (T n) γ c) : ∀ᶠ m in atTop, Φ m • G.chart (T m) γ c = Φ n • G.chart (T n) γ c := by
    refine eventually_atTop.2 ⟨n, fun m l => ?_⟩
    induction m, l using Nat.le_induction with
    | base => rfl
    | succ m l e => rw [step ⟨f.1.mono (Finset.coe_subset.2 (mono l)), f.2.trans (mono l)⟩, e]
  obtain ⟨Y, eq⟩ : ∃ Y : _ → _ → L.SubspaceFlag, ∀ {n γ c}, Fits (T n) γ c → Y γ c = Φ n • G.chart (T n) γ c := by
    choose n h using fun γ c => (fits γ c).exists
    exact ⟨fun γ c => Φ (n γ c) • G.chart (T (n γ c)) γ c, fun {_ γ c} f => ((stable (h γ c)).and (stable f)).exists.elim fun _ e => e.1.symm.trans e.2⟩
  exact ⟨T, top, fits, Φ, on, Y, eq⟩

instance [Fact (1 < ℓ)] : Countable (Gate I (Fin ℓ)) := by
  classical
  exact Function.Surjective.countable (f := fun a : Σ T : Finset I, Equiv.Perm (T → Fin ℓ) => Gate.ofPerm a.1 a.2)
    fun γ => let ⟨T, g⟩ := Gate.exists_finset γ; let ⟨σ, e⟩ := g.exists_perm; ⟨⟨T, σ⟩, e⟩

omit [Countable I] in
theorem Fits.inter {γ : Gate I (Fin ℓ)} {c S} (f : Fits T γ c) (g : GateOn S γ.1) (s : ↑c.support ⊆ S) (l : ∀ i ∈ T, i ∈ S → i ∈ A) : Fits A γ c :=
  ⟨.mono (S := ↑T ∩ S) ⟨fun x i m => (not_and_or.1 m).elim (f.1.writes x i) (g.writes x i), fun e i m =>
    dependsOn_inter (k := (γ.1 · i)) (S := T) (T := S) (fun _ _ e => f.1.reads e m.1) (fun _ _ e => g.reads e m.2) e⟩ fun i m => l i m.1 m.2, fun i m => l i (f.2 m) (s m)⟩

namespace Glued
variable {G} (J : G.Glued)

omit [Countable I] in
theorem pair_Y (γ c c') : pair (J.Y γ c) (J.Y γ c') = c.sum fun i a => a * c' i := by
  obtain ⟨n, a, b⟩ := ((J.fits γ c).and (J.fits γ c')).exists; simp [J.eq a, J.eq b, chart, G.pair_q a.2 b.2]

variable [HasCopies L] [Fact (1 < ℓ)]

theorem exists_limit {α : Type} [Countable α] (τ : α → ℕ → Aut L) : ∃ (Λ : SubspaceLimitRule (hyperfilter ℕ) L L) (σ : α → Aut L),
    (∀ γ c, Λ.Tends (fun _ => J.Y γ c) (J.Y γ c)) ∧ ∀ a, Λ.To (fun n => Aut.graph (τ a n)) (Aut.graph (σ a)) := by
  have := neBot_limiterFilter (L := L) Nat.hyperfilter_le_atTop
  obtain ⟨Λ, fixed, h⟩ := ((eventually_countable_forall.2 fun γ => SubspaceLimitRule.eventually_chart (𝒰 := hyperfilter ℕ) (J.pair_Y γ)).and
    (eventually_countable_forall.2 fun a => SubspaceLimitRule.eventually_aut (τ a))).exists
  choose σ h using h
  exact ⟨Λ, σ, fixed, h⟩

theorem exists_charts : ∃ R : Charts L ℓ I, ∀ γ c, R.gate γ • R.q c = J.Y γ c := by
  obtain ⟨Λ, σ, fixed, h⟩ := J.exists_limit fun γ n => J.Φ n * G.gate (J.T n) γ * (J.Φ n)⁻¹
  have mul γ δ : σ (γ * δ) = σ γ * σ δ := by
    refine Subtype.ext (Units.ext (Lin.Map.graph_injective ((h _).unique ((SubspaceLimitRule.to_comp (h γ) (h δ)).congr (Eventually.filter_mono Λ.le_atTop ?_)))))
    filter_upwards [J.fits γ 0, J.fits δ 0] with n a b
    rw [G.gate_mul a.1 b.1, ← conj_mul]; rfl
  have act γ c : σ γ • J.Y 1 c = J.Y γ c := by
    refine (((fixed 1 c).aut (h γ)).congr (Eventually.filter_mono Λ.le_atTop ?_)).unique (fixed γ c)
    filter_upwards [J.fits 1 c, J.fits γ c] with n a b using by simp [J.eq a, J.eq b, chart, gate_one, mul_smul]
  exact ⟨{
    gate := .mk' σ mul, q := J.Y 1, pair_q := J.pair_Y 1
    neutral_q c t := (J.fits 1 c).exists.elim fun n a => by simpa [J.eq a, chart] using G.neutral_q a.2 t
    law_q c := (J.fits 1 c).exists.elim fun n a => by simpa [J.eq a, chart] using G.law_q a.2
    gate_q {γ c c'} h := ((J.fits γ c).and (J.fits 1 c')).exists.elim fun n ⟨a, b⟩ => (act ..).trans <| by
      rw [J.eq a, J.eq b]; simp [chart, gate_one, G.gate_q a.1 a.2 b.2 h] }, act⟩

theorem exists_apart (S : Set I) : ∃ σ : Aut L, ∀ {γ c}, (GateOn S γ.1 → ↑c.support ⊆ S → (σ • J.Y γ c).In (On (G.site '' S) ·)) ∧
    (GateOn Sᶜ γ.1 → ↑c.support ⊆ Sᶜ → (σ • J.Y γ c).In (On (G.site '' Sᶜ) ·)) := by
  classical
  choose τ _ h using fun n => G.exists_split ((J.T n).filter_subset (· ∈ S))
  obtain ⟨Λ, σ, fixed, t⟩ := J.exists_limit fun (_ : Unit) n => τ n * (J.Φ n)⁻¹
  refine ⟨σ (), fun {γ c} => ⟨fun g s => ?_, fun g s => ?_⟩⟩ <;>
    refine ((fixed γ c).aut (t ())).on (((J.fits γ c).filter_mono Λ.le_atTop).mono fun n f => ?_) <;> rw [J.eq f, mul_smul, inv_smul_smul]
  · have k := f.inter g s (A := {i ∈ J.T n | i ∈ S}) (by simp +contextual)
    rw [(h n).1 k]; exact fun t => On.mono (G.on_q k.1 k.2 t) (image_mono fun _ m => (Finset.mem_filter.1 m).2)
  · have k := f.inter g s (A := J.T n \ {i ∈ J.T n | i ∈ S}) (by simp +contextual)
    rw [(h n).2 k]; exact fun t => On.mono (G.on_q k.1 k.2 t) (image_mono fun _ => by simp +contextual)

end Glued

theorem exists_readings [HasCopies L] [Fact (1 < ℓ)] : ∃ R : Readings L ℓ I, ∀ T : Finset I, ∃ τ : Aut L,
    ∀ (γ : Gate I (Fin ℓ)) c, GateOn T γ.1 → c.support ⊆ T → τ • R.gate γ • R.q c = G.gate T γ • G.q T c := by
  classical
  obtain ⟨J⟩ := G.nonempty_glued
  obtain ⟨R, act⟩ := J.exists_charts
  refine ⟨⟨R, fun {_ _ k k' _ _} r r' => ?_, G.site, fun γ c => ?_, fun S => ?_⟩, fun A => ?_⟩
  · obtain ⟨γ, A, -, -, -, e⟩ := r.exists_chart r.finitary.choose_spec
    obtain ⟨δ, B, -, -, -, e'⟩ := r'.exists_chart r'.finitary.choose_spec
    obtain ⟨n, a, b⟩ := ((J.fits γ⁻¹ (ones A)).and (J.fits δ⁻¹ (ones B))).exists
    rw [R.flag_eq e, R.flag_eq e', act, act, J.eq a, J.eq b, Aut.d2_smul]
    simpa only [chart, condEntropy, restrict_eq_iff_eqOn, e, e'] using G.d2_le (γ := γ) (δ := δ) a.1.inv b.1.inv (support_ones A ▸ a.2) (support_ones B ▸ b.2)
  · obtain ⟨n, a⟩ := (J.fits γ c).exists
    rw [act, J.eq a]; exact fun t => Aut.on_smul (J.on n) (On.mono (G.on_q a.1 a.2 t) (image_subset_range ..))
  · obtain ⟨σ, h⟩ := J.exists_apart S
    refine ⟨σ, G.site '' S, ?_, ?_⟩ <;> rintro _ ⟨γ, c, g, s, rfl⟩ <;> rw [act]
    exacts [h.1 g s, fun t => On.mono (h.2 g s t) (image_compl_subset G.site.injective)]
  · obtain ⟨n, l⟩ := (J.top.eventually_ge_atTop A).exists
    obtain ⟨τ, -, h⟩ := G.exists_split l
    refine ⟨τ * (J.Φ n)⁻¹, fun γ c g s => ?_⟩
    rw [act, J.eq (n := n) ⟨g.mono (mod_cast l), s.trans l⟩, mul_smul, inv_smul_smul]; exact h.1 ⟨g, s⟩

end GaussianModel

theorem HasReadings.model [h : HasReadings L] (ℓ : ℕ) [Fact (1 < ℓ)] (I : Type) [Countable I] [Infinite I] : Nonempty (GaussianModel L ℓ I) :=
  have ⟨R, e⟩ := h.sited ℓ I
  ⟨{
    site := R.site, gate _ := R.gate, q _ := R.q
    gate_mul _ _ := map_mul ..
    on_q g s := R.on_flags ⟨_, _, g, mod_cast s, rfl⟩
    neutral_q _ := R.neutral_q _
    law_q _ := R.law_q _
    pair_q _ _ := R.pair_q ..
    gate_q _ _ _ := R.gate_q
    d2_le {_ A B γ δ} _ _ _ _ := by
      have := e ((Reads.digits A).gate γ) ((Reads.digits B).gate δ)
      rwa [R.flag_comp_eq_gate_inv_smul (.digits A), R.flag_comp_eq_gate_inv_smul (.digits B), R.flag_digits, R.flag_digits] at this
    product {S T} d := ⟨1, (Aut.on _).one_mem, fun {γ δ c c'} g k s t => by
      rw [one_smul, map_mul, mul_smul, R.q_add, Aut.smul_add, Aut.smul_add, (R.of_q (S := S) (c := c) (by grind)).fix k (mod_cast d.symm),
        (Charts.of_flags ⟨δ, c', k, mod_cast t, rfl⟩).fix g (mod_cast d)]⟩ }⟩

end GaussianFoundations.Motives
