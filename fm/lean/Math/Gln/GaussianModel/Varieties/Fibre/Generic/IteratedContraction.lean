import Mathlib

namespace GaussianVarieties.Fibre.Generic
open Filter Topology Finsupp Module

variable {τ V B : Type} [AddCommGroup V] [Module ℝ V] [CommRing B] [Algebra ℝ B] {𝒜 : Type} [Ring 𝒜] [Algebra ℝ 𝒜] {a l l' : ℕ} {J : ℕ → 𝒜} {S T U : 𝒜}

noncomputable abbrev words (J : ℕ → 𝒜) : (List ℕ →₀ ℝ) →ₗ[ℝ] 𝒜 := linearCombination ℝ fun w => (w.map J).prod

variable (a l J) in
def means : AffineSubspace ℝ 𝒜 := affineSpan ℝ ((fun w => (w.map J).prod) '' {w : List ℕ | l ≤ w.length ∧ ∀ d ∈ w, a ≤ d})

theorem mem_means : T ∈ means a l J ↔ ∃ D ∈ supported ℝ ℝ {w : List ℕ | l ≤ w.length ∧ ∀ d ∈ w, a ≤ d}, linearCombination ℝ 1 D = (1 : ℝ) ∧ words J D = T := by
  refine ⟨fun h => ?_, fun ⟨D, m, s, e⟩ => ?_⟩
  · induction h using affineSpan_induction' with
    | mem _ h => obtain ⟨w, m, rfl⟩ := h; exact ⟨single w 1, single_mem_supported ℝ 1 m, by simp⟩
    | smul_vsub_vadd c _ _ _ _ _ _ x y z =>
      obtain ⟨⟨X, a, p, rfl⟩, ⟨Y, b, q, rfl⟩, Z, d, r, rfl⟩ := And.intro x (And.intro y z)
      exact ⟨c • (X - Y) + Z, add_mem (Submodule.smul_mem _ _ (sub_mem a b)) d, by simp [p, q, r]⟩
  replace s : ∑ w ∈ D.support, D w = 1 := by simpa [linearCombination_apply, Finsupp.sum] using s
  rw [← e, linearCombination_apply, Finsupp.sum, ← Finset.affineCombination_eq_linear_combination _ _ _ s]
  exact affineCombination_mem_affineSpan_image s (fun w h n => (n (m h)).elim) _

theorem one_mem_means : 1 ∈ means a 0 J := subset_affineSpan _ _ ⟨[], by simp⟩
theorem letter_mem_means {d} (h : a ≤ d) : J d ∈ means a 0 J := subset_affineSpan _ _ ⟨[d], by simpa⟩

theorem mul_mem_means (s : S ∈ means a l J) (t : T ∈ means a 0 J) : S * T ∈ means a l J := by
  induction s using affineSpan_induction' with
  | smul_vsub_vadd c _ _ _ _ _ _ x y z => simpa [add_mul, sub_mul] using AffineSubspace.smul_vsub_vadd_mem _ c x y z
  | mem _ s => induction t using affineSpan_induction' with
    | smul_vsub_vadd c _ _ _ _ _ _ x y z => simpa [mul_add, mul_sub] using AffineSubspace.smul_vsub_vadd_mem _ c x y z
    | mem _ t => obtain ⟨⟨v, s, rfl⟩, w, t, rfl⟩ := And.intro s t; exact subset_affineSpan _ _ ⟨v ++ w, by grind, by simp⟩

theorem sub_add_mem_means (s : S ∈ means a l J) (t : T ∈ means a l J) (u : U ∈ means a l J) : S - T + U ∈ means a l J := by
  simpa using AffineSubspace.smul_vsub_vadd_mem _ 1 s t u

variable (τ V B) in
structure JetLinearisation where
  a : ℕ
  space : τ → Submodule ℝ V
  form : τ → V →ₗ[ℝ] Dual ℝ B
  J : ℕ → τ → End ℝ V
  unit : ℕ → B
  unipotent (d) : IsNilpotent (unit d - 1)
  acts {d t G} : a ≤ d → G ∈ space t → J d t G ∈ space t ∧ ∀ y, form t (J d t G) y = form t G (unit d * y)

namespace JetLinearisation
variable (j : JetLinearisation τ V B) {S T : (τ → End ℝ V) × B}

def letter (d : ℕ) : (τ → End ℝ V) × B := (j.J d, j.unit d)

theorem words_apply (D t) : words (j.J · t) D = (words j.letter D).1 t := by
  have (w : List ℕ) : (w.map j.letter).prod.1 t = (w.map (j.J · t)).prod := by induction w <;> simp_all [letter]
  simp [linearCombination_apply, Finsupp.sum, Prod.fst_sum, this]

theorem of_mean (h : T ∈ means j.a l j.letter) : IsNilpotent (T.2 - 1) ∧ ∀ t, ∀ G ∈ j.space t, T.1 t G ∈ j.space t ∧ ∀ y, j.form t (T.1 t G) y = j.form t G (T.2 * y) := by
  induction h using affineSpan_induction' with
  | smul_vsub_vadd c _ _ _ _ _ _ x y z =>
    refine ⟨?_, fun t G m => ⟨add_mem (Submodule.smul_mem _ c (sub_mem (x.2 t G m).1 (y.2 t G m).1)) (z.2 t G m).1, by simp [x.2 t G m, y.2 t G m, z.2 t G m, add_mul, sub_mul]⟩⟩
    simpa [add_sub] using (Commute.all ..).isNilpotent_add (((Commute.all ..).isNilpotent_sub x.1 y.1).smul c) z.1
  | mem _ h =>
    obtain ⟨w, ⟨-, h⟩, rfl⟩ := h
    induction w with
    | nil => simp
    | cons d w ih =>
      rw [List.forall_mem_cons] at h
      obtain ⟨n, k⟩ := ih h.2
      exact ⟨by simpa [letter, mul_sub] using (Commute.all ..).isNilpotent_add ((Commute.all (j.unit d) _).isNilpotent_mul_left n) (j.unipotent d),
        fun t G m => (j.acts h.1 (k t G m).1).imp_right fun e y => (e y).trans (((k t G m).2 _).trans (congrArg _ ((mul_left_comm ..).trans (mul_assoc ..).symm)))⟩

theorem exists_inverse (h : T ∈ means j.a 0 j.letter) : ∃ S ∈ means j.a 0 j.letter, S.2 * T.2 = 1 := by
  obtain ⟨n, z⟩ := (j.of_mean h).1.neg
  suffices ∀ n : ℕ, ∃ S ∈ means j.a 0 j.letter, S.2 * T.2 = 1 - (-(T.2 - 1)) ^ (n + 1) by simpa only [pow_succ, z, zero_mul, sub_zero] using this n
  exact Nat.rec ⟨1, one_mem_means, by simp⟩ fun n ⟨S, m, e⟩ =>
    ⟨_, sub_add_mem_means m (mul_mem_means m h) one_mem_means, show (S.2 - S.2 * T.2 + 1) * _ = _ by rw [Nat.succ_eq_add_one]; linear_combination (1 - T.2) * e⟩

variable [FiniteDimensional ℝ B]

noncomputable def size (t : τ) (G : V) : ℝ := ∑ i, |j.form t G (finBasis ℝ B i)|

theorem size_nonneg (t G) : 0 ≤ j.size t G := by unfold size; positivity

theorem abs_le (ℓ : Dual ℝ B) (y) : |ℓ y| ≤ ‖(finBasis ℝ B).equivFun y‖ * ∑ i, |ℓ (finBasis ℝ B i)| := by
  conv_lhs => rw [← (finBasis ℝ B).sum_equivFun y]
  grw [map_sum, Finset.abs_sum_le_sum_abs, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by grw [map_smul, smul_eq_mul, abs_mul, ← norm_le_pi_norm _ i]; rfl

theorem exists_form_le (y : B) : ∃ C ≥ 0, ∀ t G, |j.form t G y| ≤ C * j.size t G := ⟨_, norm_nonneg _, fun _ _ => abs_le _ y⟩

theorem exists_sum_le {ι : Type} (s : Finset ι) (y : ι → B) : ∃ C ≥ 0, ∀ t G, ∑ i ∈ s, |j.form t G (y i)| ≤ C * j.size t G := by
  choose C p h using fun i => j.exists_form_le (y i)
  exact ⟨∑ i ∈ s, C i, Finset.sum_nonneg fun i _ => p i, fun t G => (Finset.sum_le_sum fun i _ => h i t G).trans (Finset.sum_mul ..).ge⟩

variable (f : Filter τ) (p : τ → Seminorm ℝ V)

def Contracts (T : τ → End ℝ V) : Prop := ∃ K ≥ 0, ∀ ε > 0, ∀ᶠ t in f, ∀ G ∈ j.space t, p t (T t G) ≤ K * j.size t G + ε * p t G

variable {j f p}

theorem Contracts.add {S T} : j.Contracts f p S → j.Contracts f p T → j.Contracts f p (S + T) := fun ⟨K, _, a⟩ ⟨L, _, b⟩ =>
  ⟨K + L, by positivity, fun ε o => ((a _ (half_pos o)).and (b _ (half_pos o))).mono fun t h G m => (map_add_le_add (p t) ..).trans (by linarith [h.1 G m, h.2 G m])⟩

theorem Contracts.neg {T} (h : j.Contracts f p T) : j.Contracts f p (-T) := by simpa [Contracts] using h

theorem Contracts.mul {S} (m : T ∈ means j.a l j.letter) : j.Contracts f p S → j.Contracts f p T.1 → j.Contracts f p (S * T.1) := fun ⟨K, _, a⟩ ⟨L, _, b⟩ => by
  obtain ⟨C, _, c⟩ := j.exists_sum_le .univ (T.2 * finBasis ℝ B ·)
  refine ⟨K * C + L, by positivity, fun ε o => ((a 1 one_pos).and (b ε o)).mono fun t h G g => ?_⟩
  obtain ⟨m, e⟩ := (j.of_mean m).2 t G g
  refine (h.1 _ m).trans ?_
  simp only [size.eq_1 j t (T.1 t G), e]
  grw [c, h.2 G g]; linarith

theorem Contracts.iterate (h : j.Contracts f p T.1) (m : T ∈ means j.a 0 j.letter) :
    ∃ K ≥ 0, ∀ᶠ t in f, ∀ G ∈ j.space t, ∀ η > 0, ∃ S ∈ means j.a 0 j.letter, S.2 = 1 ∧ p t (S.1 t G) ≤ K * j.size t G + η := by
  obtain ⟨n, z⟩ := (j.of_mean m).1.neg
  have : ∀ n : ℕ, ∃ S ∈ means j.a 0 j.letter, S.2 = 1 - (-(T.2 - 1)) ^ (n + 1) ∧ j.Contracts f p S.1 := Nat.rec ⟨T, m, by simp, h⟩ fun n ⟨S, s, e, c⟩ =>
    ⟨_, sub_add_mem_means s (mul_mem_means s m) m, show S.2 - S.2 * T.2 + T.2 = _ by rw [Nat.succ_eq_add_one]; linear_combination (1 - T.2) * e, sub_eq_add_neg S _ ▸ (c.add (c.mul m h).neg).add h⟩
  obtain ⟨S, s, e, K, k, c⟩ := this n
  rw [pow_succ, z, zero_mul, sub_zero] at e
  refine ⟨2 * K, by positivity, (c 2⁻¹ (by simp)).mono fun t c G g η o => ?_⟩
  have : ∀ n : ℕ, ∃ U ∈ means j.a 0 j.letter, U.2 = 1 ∧ p t (U.1 t G) ≤ 2 * K * j.size t G + 2⁻¹ ^ n * p t G :=
    Nat.rec ⟨1, one_mem_means, rfl, by have := j.size_nonneg t G; simp; positivity⟩ fun n ⟨U, u, v, l⟩ => ⟨S * U, mul_mem_means s u, by simp [e, v], by
      obtain ⟨m, e⟩ := (j.of_mean u).2 t G g
      refine (c _ m).trans ?_
      rw [show j.size t (U.1 t G) = j.size t G by simp [size, e, v], pow_succ]; linarith⟩
  obtain ⟨n, l⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by simp) (by norm_num)).mul_const (p t G)).eventually_le_const ((zero_mul _).trans_lt o)).exists
  exact (this n).imp fun U h => ⟨h.1, h.2.1, by linarith [h.2.2]⟩

variable (j) in
theorem exists_expansion (Ω : ℕ → End ℝ V) {o : V} {θ : ℝ} {b : ℕ → B} (rel : ∀ d ≥ j.a, ∀ t, ∀ G ∈ j.space t, Ω d G = θ • j.J d t G + j.form t G (b d) • o)
    {D : List ℕ →₀ ℝ} (m : D ∈ supported ℝ ℝ {w | w.length = l ∧ ∀ d ∈ w, j.a ≤ d}) : ∃ (ι : Type) (_ : Fintype ι) (v : ι → List ℕ) (y : ι → B), (∀ i, ∀ d ∈ v i, j.a ≤ d) ∧
      ∀ t, ∀ G ∈ j.space t, words Ω D G = θ ^ l • (words j.letter D).1 t G + ∑ i, j.form t G (y i) • ((v i).map Ω).prod o := by
  rw [supported_eq_span_single] at m
  induction m using Submodule.span_induction with
  | zero => exact ⟨Empty, inferInstance, nofun, nofun, by simp⟩
  | smul c _ _ h => obtain ⟨ι, _, v, y, a, h⟩ := h; exact ⟨ι, ‹_›, v, c • y, a, fun t G m => by simp [h t G m, Finset.smul_sum, mul_smul, smul_comm c (θ ^ l)]⟩
  | add _ _ _ _ h k =>
    obtain ⟨⟨ι, _, v, y, a, h⟩, κ, _, w, z, b, k⟩ := And.intro h k
    exact ⟨ι ⊕ κ, inferInstance, Sum.elim v w, Sum.elim y z, Sum.rec a b, fun t G m => by simp [h t G m, k t G m, add_add_add_comm]⟩
  | mem _ m =>
    obtain ⟨w, ⟨rfl, m⟩, rfl⟩ := m
    simp only [linearCombination_single, one_smul]
    induction w with
    | nil => exact ⟨Empty, inferInstance, nofun, nofun, by simp⟩
    | cons d w ih =>
      rw [List.forall_mem_cons] at m
      obtain ⟨ι, _, v, y, a, h⟩ := ih m.2
      refine ⟨Option ι, inferInstance, (·.elim [] (d :: v ·)), (·.elim (θ ^ w.length • ((w.map j.letter).prod.2 * b d)) y), Option.rec (by simp) fun i => List.forall_mem_cons.2 ⟨m.1, a i⟩,
        fun t G g => ?_⟩
      obtain ⟨k, e⟩ := (j.of_mean (subset_affineSpan _ _ ⟨w, ⟨le_rfl, m.2⟩, rfl⟩)).2 t G g
      simp [h t G g, rel d m.1 t _ k, e, pow_succ, mul_smul, add_assoc]; rfl

theorem Contracts.exists_mean (h : j.Contracts f p T.1) (m : T ∈ means j.a 0 j.letter) (s : S ∈ means j.a 0 j.letter) {ι : Type} [Fintype ι] (y : ι → B) :
    ∃ K ≥ 0, ∀ᶠ t in f, ∀ G ∈ j.space t, ∀ η > 0, ∃ U ∈ means j.a 0 j.letter, U.2 * S.2 = 1 ∧ p t (U.1 t G) ≤ K * j.size t G + η ∧
      ∑ i, |j.form t (U.1 t G) (y i)| ≤ K * j.size t G := by
  obtain ⟨⟨K, _, h⟩, I, i, e⟩ := And.intro (h.iterate m) (j.exists_inverse s)
  obtain ⟨⟨C, _, c⟩, D, _, d⟩ := And.intro (j.exists_sum_le .univ (I.2 * finBasis ℝ B ·)) (j.exists_sum_le .univ (I.2 * y ·))
  refine ⟨max (K * C) D, by positivity, h.mono fun t h G g η o => ?_⟩
  obtain ⟨g', k⟩ := (j.of_mean i).2 t G g
  obtain ⟨U, u, one, l⟩ := h _ g' η o
  have := j.size_nonneg t G
  refine ⟨U * I, mul_mem_means u i, by simp [one, e], l.trans ?_, ?_⟩
  · simp only [size.eq_1 j t (I.1 t G), k]; grw [c, ← le_max_left, mul_assoc]
  · simp only [((j.of_mean (mul_mem_means u i)).2 t G g).2, Prod.snd_mul, one, one_mul]; grw [d, ← le_max_right]

end JetLinearisation
end GaussianVarieties.Fibre.Generic
