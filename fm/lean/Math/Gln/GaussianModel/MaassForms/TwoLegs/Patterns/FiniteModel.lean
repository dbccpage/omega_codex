import Gln.GaussianModel.MaassForms.TwoLegs.Patterns.GaussianModelDigits
import Gln.GaussianModel.Foundations.Sites.PermutationStableClasses

noncomputable section
namespace Maass.Legs.Patterns
open GaussianFoundations GaussianFoundations.Flag GaussianFoundations.Motives GaussianFoundations.Motives.Readings.Values Filter Topology Finset
open scoped Classical
variable {L L' : Lin} [World L] [World L'] {ε : ℝ}

variable (L) in
structure Model (Ω G H : Type) (j : ℕ) (c ε δ : ℝ) where
  Y : (Ω → G) → L.Sub Unit
  neutral (q) : Neutral (Y q)
  rk_eq (q) : rk (Y q) = 1 / 2
  indep {q : Ω → Fin j → G} {K : Lin} [Ranked K] (e : Emb L K) (X) : Uniform q → ∑ i, rk (X ⊓ e (Y (q · i))) ≤ j * (rk X / 2 + ε)
  factor {Q : Ω → H} : Uniform Q → ∃ Z, Neutral Z ∧ ∀ ψ : H → G, Uniform ψ → rk Z / 2 + c ≤ rk (Z ⊓ Y fun x => ψ (Q x))
  rare {q q' : Ω → G} : Uniform q → Uniform q' → pr (fun x => q x ≠ q' x) ≤ δ → dist (Y q) (Y q') ≤ ε

variable (L) in
def HasModels : Prop := ∃ c > 0, ∀ ε ∈ Set.Ioc 0 c, ∃ j > 0, ∃ δ > 0, ∀ᶠ n in atTop, ∀ (Ω G H : Type) [Power 2 Ω],
  Nat.card G = 2 ^ n → Nat.card H = 2 ^ (4 * n) → Nonempty (Model L Ω G H j c ε δ)

theorem HasModels.map (h : HasModels L) (φ : Emb L L') (n : ∀ X : L.Sub Unit, Neutral X → Neutral (φ X)) : HasModels L' := by
  refine h.imp fun c h => ⟨h.1, fun ε p => ?_⟩
  obtain ⟨j, p, δ, q, h⟩ := h.2 ε p
  refine ⟨j, p, δ, q, h.mono fun _ h Ω G H _ a b => ?_⟩
  exact (h Ω G H a b).map fun M => ⟨fun q => φ (M.Y q), fun _ => n _ (M.neutral _), by simp [M.rk_eq], fun e => M.indep (e.comp φ),
    fun u => let ⟨Z, z, h⟩ := M.factor u; ⟨φ Z, n Z z, by simpa only [← φ.map_inf, φ.rk_eq]⟩, by simpa only [φ.dist_eq] using @M.rare⟩

theorem rk_inf_le {K : Lin} [Ranked K] (X Y Z : K.Sub Unit) : rk (X ⊓ Y) ≤ rk (X ⊓ Z) + dist Y Z := by
  linarith [(abs_le.1 ((abs_rk_sub_le _ _).trans (dist_inf_inf X Y X Z))).2, dist_self X]

theorem uniform_eval {α G : Type} [Finite α] [Finite G] [Nonempty G] (i : α) : Uniform fun x : α → G => x i :=
  (Uniform.equiv (.funUnique Unit G)).comp (.restrict (Function.injective_of_subsingleton fun _ => i))

theorem exists_half (X : L.Sub Unit) : ∃ Y, Neutral Y ∧ rk Y = 1 / 2 ∧ (Neutral X → dist X Y = dist (rk X) (1 / 2)) := by
  have a : (Neutral : Class L).Ample := ⟨⟨closed_neutral, fun g _ => (neutral_perm g).2⟩, World.exists_packing⟩
  obtain ⟨S, c, o⟩ := exists_on X
  by_cases n : Neutral X; swap
  · exact (a.exists_rk c (t := 1 / 2) (by simp) (by norm_num)).imp fun _ h => ⟨h.1, h.2.2, n.elim⟩
  rcases le_total (1 / 2) (rk X) with l | l
  · obtain ⟨Q, q, f, r⟩ := a.exists_rk c (t := 1 / 2 / rk X) (by positivity) (div_le_one_of_le₀ l (rk_nonneg _))
    have e : rk (X ⊓ Q) = 1 / 2 := by rw [(On.indep_compl o f).rk_inf, r]; field_simp
    exact ⟨_, Neutral.inf n q, e, fun _ => by rw [dist_comm, dist_of_le inf_le_left, e, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 l)]⟩
  · have p : 0 < 1 - rk X := by linarith
    obtain ⟨Q, q, f, r⟩ := a.exists_rk c (t := (1 / 2 - rk X) / (1 - rk X)) (div_nonneg (sub_nonneg.2 l) p.le) (div_le_one_of_le₀ (by linarith) p.le)
    have e : rk (X ⊔ Q) = 1 / 2 := by rw [(On.indep_compl o f).rk_sup, r]; field_simp; ring
    exact ⟨_, Neutral.sup n q, e, fun _ => by rw [dist_of_le le_sup_left, e, dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 l)]⟩

variable (L) in
theorem eventually_sum_le (p : 0 < ε) (l : ε ≤ 1 / 2) : ∀ᶠ j : ℕ in atTop, ∀ B : ℕ → L.Sub Unit, Pairwise (fun a b => GaussianFoundations.Indep (B a) (B b)) →
    (∀ a, rk (B a) ≤ 1 / 2 + ε) → ∀ (τ : Aut L) {K : Lin} [Ranked K] (e : Emb L K) X,
      ∑ i ∈ range j, rk (X ⊓ e (τ • B i)) ≤ j * (rk X / 2 + 3 * ε) := by
  filter_upwards [eventually_sum_min_binTail p] with j h B i r τ K _ e X
  have s := sum_sorted_le (X := B) (j := j) (fun _ => True) (fun Y => -rk (X ⊓ e (τ • Y))) (by simp) (by simp) (fun {a b} _ _ => by
    have := rk_sup_add_inf (X ⊓ e (τ • a)) (X ⊓ e (τ • b))
    rw [← inf_inf_distrib_left] at this
    simp; linarith [rk_mono (le_inf_sup (a := X) (b := e (τ • a)) (c := e (τ • b)))]) (by simp)
  simp only [sum_neg_distrib, neg_le_neg_iff] at s
  refine s.trans ((sum_le_sum fun k _ => le_min (rk_mono inf_le_left) ((rk_mono inf_le_right).trans ?_)).trans
    ((h (1 / 2 + ε) _ 1 (by positivity) (by linarith) (rk_nonneg X) zero_le_one).trans ?_))
  · simpa [sorted_eq_atLeast (i.set_pairwise _)] using rk_atLeast_le (s := range j) (i.set_pairwise _) (by linarith) (fun a _ => r a) (k + 1)
  · have : rk X ≤ 1 := by simpa using rk_mono (le_top (a := X))
    gcongr _ * ?_; nlinarith

variable {I A : Type} [Fintype A] [Nontrivial A] [MeasurableSpace A] [MeasurableSingletonClass A] [Infinite I] (V : Gaussian L I A)

theorem Gaussian.exists_indep {G : Type} {j n : ℕ} (c : Nat.card G = Fintype.card A ^ n) {q : (I → A) → Fin j → G} (s : Samples q) :
    ∃ (τ : Aut L) (T : ℕ → Finset I), (∀ i, #(T i) = n) ∧ Pairwise (fun a b => Disjoint (T a) (T b)) ∧ ∀ i, V.flag (q · i) = τ • V.value (T i) := by
  have : Finite G := Nat.finite_of_card_ne_zero (by simp [c])
  obtain ⟨e⟩ := (Finite.card_eq (α := Fin n → A) (β := G)).1 (by simp [c])
  obtain ⟨f⟩ : Nonempty (ℕ × Fin n ↪ I) := ⟨(Encodable.encode' _).trans (Infinite.natEmbedding I)⟩
  let g : Fin j × Fin n ↪ I := (Fin.valEmbedding.prodMap (.refl _)).trans f
  obtain ⟨γ, h⟩ := s.exists_gate_comp_eq_of_samples (π' := fun x (i : Fin j) => e fun b => x (f (i, b)))
    (.of_reads (.of_digits (T := univ.map g) fun x y => by simp [funext_iff, Set.EqOn, g]; grind) (by simp [Nat.card_fun, c, ← pow_mul, mul_comm]))
  refine ⟨V.gate γ, fun i => univ.map ((Function.Embedding.sectR i _).trans f), by simp, fun a b n => by simp [disjoint_left, n.symm], fun i => ?_⟩
  rw [← V.gate_smul_flag_comp γ, V.flag_eq (γ := 1) (T := univ.map ((Function.Embedding.sectR i.1 _).trans f)) (by simp [h, funext_iff, Set.EqOn])]; simp

include V in
theorem Gaussian.hasModels (two : Fintype.card A = 2) : HasModels L := by
  obtain ⟨c, pc, gain⟩ := V.exists_gain
  refine ⟨min (c / 2) 1, by positivity, fun ε ⟨_, l⟩ => ?_⟩
  obtain ⟨ε, p, rfl⟩ : ∃ η > 0, ε = 4 * η := ⟨ε / 4, by positivity, by ring⟩
  obtain ⟨l, l'⟩ := le_min_iff.1 l
  obtain ⟨j, sum, pj⟩ := ((eventually_sum_le L p (by linarith)).and (eventually_gt_atTop 0)).exists
  obtain ⟨η, pη, near⟩ := V.exists_near p
  obtain ⟨δ, pδ, C, rare⟩ := V.usually (half_pos pη)
  refine ⟨j, pj, δ, pδ, ?_⟩
  filter_upwards [eventually_comap.1 gain, eventually_comap.1 near, eventually_comap.1 (Metric.tendsto_nhds.1 V.half ε p), eventually_gt_atTop 0,
    ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (half_pos pη)).eventually_ge_atTop C]
    with n gain near half pn (big : C ≤ η / 2 * √n) Ω G H ⟨w, cΩ⟩ cG cH
  rw [← two] at cΩ cG cH
  obtain ⟨π, s, -⟩ := exists_samples (I := I) cΩ ∅
  choose f neutral r d using exists_half (L := L)
  have chart {q : Ω → G} (u : Uniform q) : ∃ (τ : Aut L) (T : _), #T = n ∧ (V.flag fun x => q (π x)) = τ • V.value T :=
    let ⟨γ, T, _, _, c, e⟩ := ((s.comp u).reads cG).exists_chart (s.comp u).finitary.choose_spec
    ⟨_, T, c, V.flag_eq e⟩
  have close {q : Ω → G} (u : Uniform q) : dist (V.flag (fun x => q (π x)) 0) (f (V.flag (fun x => q (π x)) 0)) ≤ ε := by
    obtain ⟨τ, T, c, e⟩ := chart u
    rw [e, d _ ((in_neutral_aut ..).2 (V.neutral T) 0)]; simpa using (half T c).le
  refine ⟨fun q => f (V.flag (fun x => q (π x)) 0), fun _ => neutral _, fun _ => r _, fun {q K _} e X u => ?_, fun {Q} u => ?_, fun {q q'} u u' h => ?_⟩
  · obtain ⟨τ, T, c, dj, h⟩ := V.exists_indep cG (s.comp u)
    have : Finite G := Nat.finite_of_card_ne_zero (by simp [cG])
    have : Nonempty G := Nat.card_pos_iff.1 (by simp [cG, two]) |>.1
    have k := sum (fun i => V.value (T i) 0) (fun a b n => V.indep (dj n) 0 0) (fun a => by linarith [(abs_lt.1 (half _ (c a))).2]) τ e X
    refine (sum_le_sum (g := fun i : Fin j => rk (X ⊓ e (τ • V.value (T i) 0)) + ε) fun i _ => (rk_inf_le _ _ (e (τ • V.value (T i) 0))).trans
      (add_le_add le_rfl ?_)).trans ?_
    · rw [e.dist_eq, dist_comm, ← Aut.smul_apply, ← h]
      have v := close ((uniform_eval (G := G) i).comp u)
      with_reducible exact v
    · rw [sum_range] at k; simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; linarith
  · have R := (s.comp u).reads cH
    refine ⟨V.flag (fun x => Q (π x)) 0, ?_, fun ψ v => ?_⟩
    · obtain ⟨γ, T, -, -, -, e⟩ := R.exists_chart R.finitary.choose_spec
      exact V.flag_eq e ▸ (in_neutral_aut ..).2 (V.neutral T) 0
    obtain ⟨γ, S, T, sub, cS, cT, e⟩ := ((s.comp (v.comp u)).reads cG).exists_nested R fun _ _ => congrArg ψ
    have g := gain ⟨S, T \ S, disjoint_sdiff, by rw [card_sdiff_of_subset sub]; lia⟩ cS
    have k := (rk_inf_le (V.flag (fun x => Q (π x)) 0) _ _).trans (add_le_add le_rfl (close (v.comp u)))
    simp only [V.flag_eq fun x y => (e x y).1, V.flag_eq fun x y => (e x y).2, Aut.smul_apply, ← Aut.smul_inf, Aut.rk_smul, union_sdiff_of_subset sub] at g k ⊢
    linarith [min_le_left (c / 2) 1]
  · have k := rare ((s.comp u).reads cG) ((s.comp u').reads cG) (s.finitary.map fun x => q x ≠ q' x) ((s.pr _).trans_le h) (by grind)
    have : dist (V.flag (fun x => q (π x)) 0) (V.flag (fun x => q' (π x)) 0) ≤ ε := by
      obtain ⟨τ, T, rfl, e⟩ := chart u
      obtain ⟨z, e'⟩ := MulAction.surjective τ (V.flag fun x => q' (π x))
      simp [e, ← e'] at k
      simpa only [e, ← e', Aut.smul_apply, dist_eq_rk, ← Aut.smul_inf, ← Aut.smul_sup, Aut.rk_smul] using
        near T rfl z ((div_le_iff₀ (by positivity)).2 (by linarith))
    grw [dist_triangle4 _ (V.flag (fun x => q (π x)) 0) (V.flag (fun x => q' (π x)) 0), dist_comm, close u, close u', this]; linarith

theorem hasModels_of_chargedBits (B : Statement.BitPermutationGraphs L) : HasModels L := (nonempty_gaussian_of_chargedBits B).some.hasModels rfl
theorem hasModels_of_hasReadings [HasReadings L] : HasModels L := nonempty_gaussian_of_hasReadings.some.hasModels rfl

end Maass.Legs.Patterns
