import Gln.GaussianModel.Foundations.Integers.Interpolation.CrossingRuleLimit
import Gln.GaussianModel.Foundations.Integers.Interpolation.OpenSets
import Gln.GaussianModel.Foundations.Curve.GenericPointExistence
import Gln.GaussianModel.Foundations.Curve.PurePlaces
import Gln.GaussianModel.Foundations.Galois.Quotient
import Gln.GaussianModel.Foundations.RiemannRoch.Regular

noncomputable section
namespace GaussianFoundations.Integers.Interpolation
open Filter Topology MeasureTheory Places Galois _root_.GaussianFoundations.Flow
variable {L L₁ L' : Lin} [World L] [World L₁] [World L'] {ι : Type} [Finite ι] {𝒰 : Ultrafilter ℕ} (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L₁)
  {P : ℕ → ℝ}

theorem exists_neutral {A : line → L.Sub ι} (h : SubspaceFamilyCondition A) (far : Tendsto P 𝒰 atTop) : ∃ Y, Neutral Y ∧ Λ.To (fun n => A (line.real (-P n))) Y := by
  have near ε (e : 0 < ε) : ∃ X Y, Λ.To X Y ∧ Neutral Y ∧ ∀ n, dist (X n) (A (line.real (-P n))) ≤ ε := by
    obtain ⟨C, h⟩ := h ε e
    choose X b d l using fun n => h (line.real (-P n))
    have t := (Real.tendsto_exp_neg_atTop_nhds_zero.comp far).const_mul C
    have k n : Bdl (X n) ∧ ht (X n) / 1 ≤ C * Real.exp (-P n) := ⟨b n, by simpa using l n⟩
    obtain ⟨Y, y⟩ := Λ.exists_lim (X := X) (.of_ht_le ((t.eventually_le_const (lt_add_one _)).mono fun n l => ⟨b n, (k n).2.trans l⟩))
    exact ⟨X, Y, y, neutral_iff_le.2 (mul_zero C ▸ y.ht_le_of_tendsto (.of_forall k) t), d⟩
  obtain ⟨Y, y⟩ := Λ.exists_lim (.of_near fun ε e => (near ε e).imp fun _ ⟨_, t, _, d⟩ => ⟨t.tame, .of_forall d⟩)
  refine ⟨Y, (closed_neutral ι).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_), y⟩
  obtain ⟨X, B, t, n, d⟩ := near _ (half_pos e)
  exact ⟨B, n, dist_comm B Y ▸ (le_of_tendsto' (t.tendsto_dist y) d).trans_lt (half_lt_self e)⟩

theorem exists_emb {F : SubField L} (ρ : Acts .line F) (h : ∀ (ι : Type) [Finite ι] (B : L.Sub ι), F B → SubspaceFamilyCondition fun u => ρ u B) (far : Tendsto P 𝒰 atTop) :
    ∃ ψ : PartialFieldEmb F L₁, ∀ {ι : Type} [Finite ι] {B : L.Sub ι}, F B → Neutral (ψ B) ∧ Λ.To (fun n => ρ (line.real (-P n)) B) (ψ B) := by
  let ψ {ι : Type} [Finite ι] (B : L.Sub ι) := Λ.lim fun n => ρ (line.real (-P n)) B
  have k {ι : Type} [Finite ι] {B : L.Sub ι} (m : F B) : Neutral (ψ B) ∧ Λ.To (fun n => ρ (line.real (-P n)) B) (ψ B) := by
    obtain ⟨Y, y⟩ := exists_neutral Λ (h ι B m) far
    simpa only [ψ, y.2.lim_eq] using y
  exact ⟨⟨⟨⟨ψ, fun m m' => (((k m).2.inf (k m').2).congr (by simp [m, m'])).lim_eq, fun f _ m => (((k m).2.map f).congr (by simp [m])).lim_eq,
    fun f _ m => (((k m).2.comap f).congr (by simp [m])).lim_eq⟩, fun m => by simpa [m, eq_comm] using (k m).2.tendsto_rk⟩,
    fun g _ m => ((Λ.to_perm g (k m).2).congr (.of_forall fun n => (PartialFieldEmb.map_perm _ g m).symm)).lim_eq⟩, k⟩

variable [Sheaves L'] [Places L']

theorem rk_val_inf {F : SubField L} (σ τ : PartialFieldEmb F L') (v : L'.Place) {X Y : L.Sub Unit} (x : F X) (y : F Y) {g} (i : Indep X (perm g Y)) :
    rk (val v (σ (X ⊓ perm g Y)) ⊓ val v (τ (X ⊓ perm g Y))) = rk (val v (σ X) ⊓ val v (τ X)) * rk (val v (σ Y) ⊓ val v (τ Y)) := by
  obtain ⟨S, i⟩ := i
  have on (σ : PartialFieldEmb F L') := i.imp (σ.on x) (σ.on (F.perm_mem g y))
  have e (σ : PartialFieldEmb F L') : val v (σ (X ⊓ perm g Y)) = val v (σ X) ⊓ val v (σ (perm g Y)) := by simpa [x, y] using val_inf_pow v ⟨S, on σ⟩
  rw [e, e, inf_inf_inf_comm, Indep.rk_inf ⟨S, (On _).inf (on_val v (on σ).1) (on_val v (on τ).1), (On _).inf (on_val v (on σ).2) (on_val v (on τ).2)⟩]
  simp only [PartialFieldEmb.map_perm _ g y, val_perm, ← Hom.map_inf, Emb.rk_eq]

variable {Θ : Theta L} (F : Above Θ .line)

def given (φ : Ext L L') (ψ : PartialFieldEmb F.field L') : Set L'.Place :=
  interior {v | ∃ σ, ∀ B : L.Sub Unit, F.field B → val v (φ B) = val v (ψ (F.act σ B))}

structure IsLow (φ : Ext L L') (C : Constants L') (ψ : PartialFieldEmb F.field L') : Prop where
  const {ι : Type} [Finite ι] {B : L.Sub ι} : F.field B → C (ψ B)
  fix {ι : Type} [Finite ι] {B : L.Sub ι} : Neutral B → ψ B = φ B
  nonempty : (given F φ ψ).Nonempty

variable {F} in
theorem pure_of_given {φ : Ext L L'} {ψ v} (h : v ∈ given F φ ψ) : ∃ σ, (∀ t, val v (φ (Θ.A t)) = val v (ψ (Θ.A (t + line.pos σ)))) ∧
    ∀ B : L.Sub Unit, F.field B → val v (φ B) = val v (ψ (F.act σ B)) :=
  (interior_subset h).imp fun σ e => ⟨fun t => F.act_theta σ t ▸ e _ (F.le (Θ.mem t)), e⟩

variable [Sheaves L] [Places L] {θ : Classes Θ.primes .line} (code : ∀ (ι : Type) [Finite ι] (B : L.Sub ι), F.field B → θ.IsCode fun u => F.act u B)
  (j : Ext L L₁) (φ : Ext L₁ L') (diag : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), Λ.To (fun _ => X) (j X))
include code diag

theorem exists_low {C : Constants L'} (const : ∀ (ι : Type) [Finite ι] (X : L₁.Sub ι), Neutral X → C (φ X)) (far : Tendsto P 𝒰 atTop) :
    ∃ ψ : PartialFieldEmb F.field L₁, IsLow F (φ.comp j) C (φ.toFieldEmbedding.compPartialFieldEmb ψ) ∧ ∀ t, Λ.To (fun n => Θ.A (t + -P n)) (ψ (Θ.A t)) := by
  obtain ⟨ψ, k⟩ := exists_emb Λ F.act (fun ι _ B m => (code ι B m).cheap) far
  refine ⟨ψ, ⟨fun m => const _ _ (k m).1, fun n => congrArg (φ ·) ((k (F.act.constants_le n)).2.unique (by simpa [n] using diag _)), ?_⟩,
    fun t => by simpa [F.act_theta] using (k (F.le (Θ.mem t))).2⟩
  obtain ⟨V, -, hV⟩ := exists_div_le Λ (D := Θ.primes) (ℓ := θ.length) (P := P) (fun _ => sum_primes_nonneg _ _) fun _ => le_rfl
  obtain ⟨c, pos, heavy⟩ : ∃ c > 0, ∀ᶠ P in atTop, c ≤ (window Θ.primes θ.length P).real θ.given :=
    have ⟨c, p, h⟩ := θ.heavy
    ⟨c.toReal, ENNReal.toReal_pos p.ne' (ne_top_of_le_ne_top (measure_ne_top _ _) h.exists.choose_spec), h.mono fun _ => ENNReal.toReal_mono (measure_ne_top _ _)⟩
  let q (B : L.Sub Unit) (v : L'.Place) (σ : line) := rk (val v (φ (j B)) ⊓ val v (φ (ψ (F.act σ B)))) / rk B
  let Q : Submonoid (L'.Place → line → ℝ) := ⟨⟨q '' {B | F.field B ∧ 0 < rk B}, by
    rintro _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩
    obtain ⟨g, i⟩ := exists_indep X Y
    refine ⟨X ⊓ perm g Y, ⟨F.field.inf x.1 (F.field.perm_mem g y.1), by simpa [i.rk_inf] using mul_pos x.2 y.2⟩, funext₂ fun v σ => ?_⟩
    simp only [q, Pi.mul_apply, div_mul_div_comm, i.rk_inf, Emb.rk_eq]
    exact congrArg (· / _) (rk_val_inf ((φ.comp j).toFieldEmbedding.toPartialFieldEmb _) ((φ.toFieldEmbedding.compPartialFieldEmb ψ).comp (F.act σ) fun _ _ _ => F.act.mem σ) v x.1 y.1 i)⟩,
    ⊤, by simp, by ext; simp [q]⟩
  refine Set.Nonempty.mono (interior_mono (s := {v | ∃ σ, ∀ q ∈ Q, q v σ = 1}) fun v ⟨σ, h⟩ => ⟨σ, fun B m => ?_⟩)
    (nonempty_interior_eq_one (isCompact_closedBall (1 : line) |θ.length|) ⟨1, by simp⟩ (φ.div V) pos Q ?_ ?_ ?_)
  rotate_left
  · rintro _ ⟨B, ⟨m, p⟩, rfl⟩
    have := continuous_dist_val₂ (X := fun _ => φ (j B)) continuous_fst continuous_const
      ((φ.continuous.comp (ψ.continuous (fun σ => F.act.mem σ m) (F.act.continuous m))).comp continuous_snd)
    refine (((continuous_const (y := rk B)).sub (this.div_const 2)).congr fun x => ?_).div_const _
    simp [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, m]
  · rintro _ ⟨B, ⟨m, p⟩, rfl⟩ v σ
    exact ⟨div_nonneg (rk_nonneg _) p.le, (div_le_one p).2 ((rk_mono inf_le_left).trans (by simp))⟩
  · rintro _ ⟨B, ⟨m, p⟩, rfl⟩ f cont b l
    have := mean_le (code _ B m) (fun z => (F.act z).rk_eq m) p heavy Λ φ far (Y := fun σ => ψ (F.act σ B)) (X := j B) hV (by simpa [m] using diag B)
      (fun σ => by simpa [m] using (k (F.act.mem σ m)).2) (f := fun v => rk B * f v) (by fun_prop)
      (fun v => by rw [abs_mul, abs_of_pos p]; exact (mul_le_of_le_one_right p.le (b v)).trans (rk_le_one B)) fun v σ i => (div_le_iff₀' p).1 (l v σ i)
    simpa only [mul_left_comm _ (rk B), integral_const_mul, mul_le_mul_iff_right₀ p] using this
  obtain z | p := (rk_nonneg B).eq_or_lt'
  · simp [rk_eq_zero.1 z]
  have e := (div_eq_one_iff_eq p.ne').1 (h _ ⟨B, ⟨m, p⟩, rfl⟩)
  exact (eq_of_le_of_rk_le inf_le_left (e.ge.trans' (by simp))).symm.trans (eq_of_le_of_rk_le inf_le_right (e.ge.trans' (by simp [m])))

theorem frequently_low (c : Curve L' .line) (theta : ∀ z, c.A z = φ (j (Θ.A (line.pos z))))
    (const : ∀ (ι : Type) [Finite ι] (X : L₁.Sub ι), Neutral X → c.C (φ X)) :
    ∃ᶠ y : c.Point in c.generic, ∃ ψ s, IsLow F (φ.comp j) c.C ψ ∧ ∀ z, y (c.A z) = ψ (Θ.A (line.pos (z * s))) := by
  have far {t : ℝ} (p : 0 < t) : Tendsto (fun n : ℕ => n * t) 𝒰 atTop := (tendsto_natCast_atTop_atTop.atTop_mul_const p).mono_left Λ.le_atTop
  choose ψ low lim using fun i : ℝ => exists_low Λ F code j φ @diag const (far i.exp_pos)
  let O i := given F (φ.comp j) (φ.toFieldEmbedding.compPartialFieldEmb (ψ i))
  have disjoint : Pairwise (Function.onFun Disjoint O) := (pairwise_disjoint_on O).2 fun i k l => Set.disjoint_left.2 fun v h h' => by
    obtain ⟨σ, e, -⟩ := pure_of_given h
    obtain ⟨τ, e', -⟩ := pure_of_given h'
    obtain ⟨Y, n, y⟩ := exists_neutral Λ (code _ _ (F.le (Θ.mem (line.pos τ - line.pos σ)))).cheap (far (sub_pos.2 (Real.exp_lt_exp.2 l)))
    refine (c.gap_pos.trans_le (c.gap_le 1 (const _ _ n))).ne' ?_
    rw [theta, φ.dist_eq, ← dist_eq_zero.2 ((e 0).symm.trans (e' 0)),
      c.dist_val_const v ((low i).const (F.le (Θ.mem _))) ((low k).const (F.le (Θ.mem _)))]
    refine (tendsto_nhds_unique ((diag _).tendsto_dist y) (((lim i _).tendsto_dist (lim k _)).congr fun n => ?_)).trans (φ.dist_eq ..).symm
    rw [← (F.act (line.real (n * i.exp - line.pos σ))).dist_eq (F.le (Θ.mem _)) (F.le (Θ.mem _))]
    simp only [F.act_theta, line.pos_real, line.pos_one]; ring_nf
  refine c.frequently (p := fun Y => ∃ ψ s, IsLow F (φ.comp j) c.C ψ ∧ ∀ z, Y z = ψ (Θ.A (line.pos (z * s)))) fun D G hD cD cG => ?_
  have := cG.to_subtype
  have keeps n (g : Fin n → G) K (m : D K) : ∀ᶠ i in cocountable, ∀ z : Fin n → line, ∀ v ∈ O i,
      rk (val v (.pi fun k => perm (g k) (c.A (z k))) ⊓ val v K) = rk ((Lin.Sub.pi fun k => perm (g k) (c.A (z k))) ⊓ K) := by
    refine eventually_closed (.of_forall fun i => ?_) fun z =>
      eventually_rk_val (fun _ => isOpen_interior) disjoint (Bdl.pi fun k => Invariant.bdl_perm _ (c.bdl _)) (c.finiteHeight_of_const (hD m))
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun v _ => isClosed_eq (by fun_prop) (by fun_prop)
  obtain ⟨i, generic⟩ := (eventually_countable_forall.2 fun n => eventually_countable_forall.2 fun g =>
    (eventually_countable_ball (cD (Fin n × Unit))).2 (keeps n g)).exists
  obtain ⟨v, m⟩ := (low i).nonempty
  obtain ⟨s, e, -⟩ := pure_of_given m
  have k t := (low i).const (F.le (Θ.mem t))
  refine ⟨_, ⟨fun z => k _, fun n g z K hg hK => ?_⟩, ⟨v, 1, fun z => by simpa [theta] using e _⟩, _, s, low i, fun _ => rfl⟩
  rw [← generic n (fun k => ⟨g k, hg k⟩) K hK z v m, ← (val v).rk_eq,
    val_inf v (c.C.neutral (c.C.pi fun _ => c.C.perm _ (k _))) (c.C.neutral (hD hK))]
  simp only [Lax.map_pi, val_perm, line.pos_mul, ← e, theta, Ext.comp_apply]

end GaussianFoundations.Integers.Interpolation
