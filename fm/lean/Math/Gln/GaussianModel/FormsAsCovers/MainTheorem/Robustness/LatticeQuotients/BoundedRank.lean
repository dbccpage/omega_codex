import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.UltralimitComparison.ChartGraph
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.FormalSheaves.Main
import Gln.GaussianModel.QuaternionForms.Length.Matrix.ChangeOfField

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Middle
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks Topology Submodule FormsAsCovers.Summit.Robustness.Bridge
open QuaternionForms (Gauge consts)
open Set (Icc Ioo)
open scoped ENNReal NNReal Pointwise

section
variable {R Λ : Type} [Sections R] [Ring Λ] {G : Gauge Λ} {k l : ℕ} {κ m : ℝ≥0} {A : Ambient R Λ} {Y : Space R}

variable (G) in
abbrev times (κ : ℝ≥0) : Gauge Λ := QuaternionForms.Mx.MatrixLaw.scaled G κ

@[simp] theorem times_apply {V : Type} [AddCommGroup V] [Module Λ V] (U W : Submodule Λ V) : times G κ U W = κ * G U W := rfl

theorem same_of_long {V : Type} [AddCommGroup V] [Module Λ V] {U W : Submodule Λ V} (near : G U W = 0) (fin : G W ⊥ ≠ ∞) (le : G W ⊥ ≤ G U ⊥) : Same G U W :=
  same_of_le near (ne_top_of_le_ne_top fin (by simpa [near] using G.triangle U W ⊥)) le

theorem thick_times {𝒢 Z} (h : A.IsThick G Y 𝒢 m Z) : A.IsThick (times G κ) Y 𝒢 (κ * m) Z :=
  ⟨⟨h.1.1, fun _ _ _ _ t mem => (mul_le_mul_right (h.1.le t mem) _).trans (mul_assoc ..).ge⟩, h.2⟩

theorem thick_mono {𝒢 𝒢' Z} (h : A.IsThick G Y 𝒢 m Z) (l : m ≤ κ) (sub : 𝒢 ⊆ 𝒢' := by simp) : A.IsThick G Y 𝒢' κ Z :=
  ⟨⟨h.1.1, fun _ _ _ _ t mem => (h.1.le t mem).trans (mul_le_mul' (mod_cast l) (Finset.sum_le_sum_of_subset sub))⟩, h.2⟩

theorem free_times (h : A.IsFree G Y m) : A.IsFree (times G κ) Y (κ * m) := ⟨(thick_times ⟨h.1, le_rfl⟩).1, fun t =>
  (mul_assoc (κ : ℝ≥0∞) m _).trans_le (mul_le_mul_right (h.len t) _)⟩

theorem len_times {K : Type} [OpField K] {d} {X : Blur.True.Polarised K Unit d} (P : Formal X.Lim k) (M t) : P.len M (times G κ) t = κ * P.len M G t := by
  obtain rfl | pos := eq_zero_or_pos κ
  · simp only [Formal.len, SubquotientModule₂.len, times_apply, Filter.limsup_eq]; obtain e | _ := (scaledLengthModels X).eq_or_neBot <;> simp [*, Set.Ici_def]
  simp only [Formal.len, SubquotientModule₂.len, times_apply, Filter.limsup_eq, ENNReal.toReal_mul, ENNReal.coe_toReal, mul_div_assoc]
  refine .trans (congrArg _ (Set.ext fun a => ?_)) (Real.sInf_smul_of_nonneg κ.coe_nonneg _)
  simp [Set.mem_smul_set_iff_inv_smul_mem₀ (NNReal.coe_pos.2 pos).ne', le_inv_mul_iff₀ (NNReal.coe_pos.2 pos)]
end

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [NeZero (2 * frank n - 2)] (c : Blur.ModuleRanks.Setup L n) {Λ : Type} [Ring Λ] {k l j : ℕ}

structure Range where
  m : ℝ≥0
  N : ℕ
  (𝓓 𝓑 : Finset ℚ)
  (T w τ : ℚ)
  δ : ℝ
  F : Set (Letter c.R)

variable {c} in
def Range.M (p : Range c) : ℝ≥0 := p.N * p.m + p.m

variable {c} (p : Range c) (K : ℝ≥0) (η₀ : ℝ) (𝓐 : Finset (Op (Sht (matrices L) n)))

structure Works (X : Scheme c.R k l) (μ : ScaledLengthModel c.M.X) (C : Chart c.R j) (A : Ambient c.R Λ) (G : Gauge Λ) : Prop where
  mimics : ∀ t ∈ Icc p.w p.τ, Mimics c X C A G μ.π p.T p.M (.ofReal p.δ / (j + 1)) t ∧ ∀ a ∈ p.𝓑, t + a ≤ p.τ → Matches c X C A G μ.π p.T p.M (.ofReal p.δ / (j + 1)) p.𝓓 a t
  keeps : ∀ a₀ ∈ 𝓐, ∀ a : c.R, ‖a - show c.R from c.Q.pair.fam a₀‖ ≤ η₀ → ∀ t ∈ Icc p.w p.τ, ∀ t' ∈ Icc p.w p.τ, Robustness.Keeps c X C A G μ.𝓡 μ.π (.ofReal p.δ / (j + 1)) η₀ a t t'
  lifts : ∀ Rel ≤ A.Γ, (∀ t a b, A.im (C.E a b) (Rel t) ≤ Rel t) → Lifts c X C A G μ.π (.ofReal p.δ / (j + 1)) p.𝓓 p.F Rel

structure ShortPresentation {l₀ : ℕ} (S : Scheme.Size k l l₀ p.𝓓) (ν : ℕ) (η : ℝ) extends Scheme c.R k l where
  slow : toScheme.IsSlow c p.T p.w p.w η
  size : toScheme.l' = l₀
  gens ⦃Λ : Type⦄ [Ring Λ] ⦃G : Gauge Λ⦄ ⦃A : Ambient c.R Λ⦄ ⦃m⦄ : 0 < m → A.IsFree G c.Y m → ν * G (toScheme.gens A) ⊥ * p.M ≤ K * p.M * m
  charts : ∀ᶠ μ in scaledLengthModels c.M.X, ∀ j : ℕ, (j + 1 : ℝ) * ScaledLengthModel.ν μ = ν → ∃ C : Chart c.R j, (C.e ∈ Ioo 0 p.w ∧ ∀ x ∈ p.F, 1 - p.w ≤ ‖C.den x‖ ∧ C.Commutes x) ∧
    ∀ ⦃Λ : Type⦄ [Ring Λ] ⦃G : Gauge Λ⦄ ⦃A⦄, Ambient.IsShort A G c.Y p.M → Works p η₀ 𝓐 toScheme μ C A G

variable {p η₀ 𝓐} {G : Gauge Λ} {A : Ambient c.R Λ} {X : Scheme c.R k l} {m κ : ℝ≥0}

variable (p) in
set_option maxHeartbeats 800000 in
theorem exists_plan (mT : p.T ∈ Icc 0 p.τ) (window : ↑p.𝓓 ⊆ Icc p.w p.τ) (pB : ∀ a ∈ p.𝓑, 0 ≤ a) (pw : 0 < p.w) (pδ : 0 < p.δ) (sub : p.F ⊆ (sections c.R).letters) (fin : p.F.Finite)
    (ends : ∀ x ∈ p.F, x.src ∈ p.𝓓 ∧ x.tgt ∈ p.𝓓) {v : ℕ} (pv : 0 < v) :
    ∃ K, ∃ η₀ > 0, ∀ 𝓐, ∃ (k l l' : ℕ) (S : Scheme.Size k l l' p.𝓓), ∃ ν > 0, v ∣ ν ∧ ∀ η > 0, Nonempty (ShortPresentation p K η₀ 𝓐 S ν η) := by
  obtain ⟨K, η₀, pη, h⟩ := presents (c := c) (fun _ m => (Thick.isThick c.generated c.mem m).1) p.M mT window pB pw pw pδ (Nat.cast_pos.2 pv)
  refine ⟨v * K / p.M, η₀, pη, fun 𝓐 => ?_⟩
  obtain ⟨k, l, l', N, pN, h⟩ := h 𝓐
  refine ⟨k, l, l', Classical.arbitrary _, N * v, by positivity, dvd_mul_left .., fun η pη => ?_⟩
  obtain ⟨X, slow, size, h⟩ := h η pη
  replace h := h _ sub fin ends
  refine ⟨X, slow, size, fun Λ _ G A m pos free => ?_, h.mono fun μ h j e => (h j (mod_cast e)).imp fun C => .imp_right fun h Λ _ G A free => ?_⟩
  · obtain zero | ne := eq_or_ne p.M 0; · simp [zero]
    obtain ⟨μ, _ | j, e, h⟩ := exists_comapScaledLengthModel (m := N * v) (by positivity) h
    · exact absurd e (by rw [Nat.cast_zero, zero_mul]; positivity)
    have := ((h j (mod_cast e)).choose_spec.2 (times G (p.M / m)) A ⟨_, (div_mul_cancel₀ _ pos.ne').le, free_times free⟩).1
    rw [← ENNReal.coe_mul, div_mul_cancel₀ _ ne, ← div_mul_cancel₀ p.M pos.ne', ENNReal.coe_mul, ENNReal.coe_mul]
    grw [← this, times_apply]; exact le_of_eq (by push_cast; ring)
  have := (h G A free).2
  exact ⟨this.1, this.2.1, this.2.2⟩

theorem gens_eq (h : A.IsFree G c.Y m) (mem : ∀ s ∈ X.few, s ∈ (sections c.R).sec (X.ω - X.e)) : G (X.gens A) ⊥ = m * c.Y.G (⨆ s : X.few, c.Y.im (shared s.1) X.e) ⊥ := by
  have := h.thick.le (Ω := Unit) (Gen := {(0, fun _ => 1)}) (Rel := .range fun s : X.few => (X.ω - X.e, fun _ => shared s.1)) X.ω
    (by rintro _ (rfl | ⟨s, rfl⟩) _; exacts [Graded.one_mem _, shared_mem (mem s s.2)])
  simp only [SubquotientModule₂.span, spanOf, iSup_singleton, iSup_range, Finset.sum_singleton, sub_zero, sub_sub_cancel, Pi.bot_apply, pi_univ_bot, sup_bot_eq] at this
  have key : G (A.Γ X.ω) (X.gens A) ≤ m * c.Y.G (c.Y.Γ X.ω) (⨆ s : X.few, c.Y.im (shared s.1) X.e) := by
    rw [Scheme.gens, iSup_subtype']
    refine le_trans (le_trans (le_of_eq ?_) (G.map_le (.proj ()) ..)) (this.trans (mul_le_mul_right (le_trans (le_of_eq ?_) (c.Y.G.map_le (.pi fun _ : Unit => .id) ..)) _)) <;>
      simp only [Space.times, Submodule.map_iSup, ← map_comp]
    · exact congrArg (G · _) ((Submodule.map_id _).symm.trans (congrArg (map · _) (map_one A.act).symm))
    · exact congrArg (fun f => c.Y.G (map f _) _) (LinearMap.ext fun _ => funext fun _ => one_smul c.R _)
  refine (Slow.len_gens ⟨_, le_rfl, h⟩ X mem).antisymm ((ENNReal.add_le_add_iff_left (G.ne_top_of_le (ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (c.Y.finite _)) (Ambient.IsShort.le ⟨_, le_rfl, h⟩ X.ω)) le_rfl (bot_le (a := X.gens A)))).1 ((add_le_add key le_rfl).trans ?_))
  have le : ⨆ s : X.few, c.Y.im (shared s.1) X.e ≤ c.Y.Γ X.ω := iSup_le fun s => map_le_iff_le_comap.2 ((Ambient.self c.Y).maps (shared_mem (mem s s.2)))
  rw [← mul_add, c.Y.G.add_of_le le bot_le]
  exact (h.len _).trans (G.triangle ..)

theorem act_eq (g : c.𝔾) (s : c.R) : c.act g s = (fun _ : ℕ => g) • s := by
  obtain ⟨s, rfl⟩ := UltraPower.mk_surjective Variety.late s; exact (UltraPower.map_mk ..).trans (Blur.True.termwise_mk ..).symm

theorem act_const (g : c.𝔾) (x : consts c.R) : c.act g x = x := by
  obtain ⟨s, e⟩ := UltraPower.mk_surjective Variety.late (value _ x)
  rw [Models.coe_eq, ← e, UltraPower.map_mk]; exact (UltraPower.map_mk ..).trans (congrArg _ (funext fun _ => c.M.acts.const ..))

abbrev along (μ : ScaledLengthModel c.M.X) (g : c.𝔾) : ScaledLengthModel c.M.X where
  ν := μ.ν
  τ := μ.τ
  𝓡 := μ.𝓡.comap (.id ℚ) (c.act g).toRingHom
  π a b s := μ.π a b (c.act g s)
  is := by simpa only [act_eq] using IsModel.smul (𝓡' := μ.𝓡.comap (.id ℚ) (c.act g).toRingHom) μ.is (fun _ => g) fun _ s m => act_eq g s ▸ m
  full x m := Set.mem_of_eq_of_mem (s := μ.𝓡.sec 0) (act_const g ⟨x, m⟩) (μ.full x m)

end FormsAsCovers.Summit.Robustness.Middle
