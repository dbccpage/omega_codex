import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.NearlyAdditiveFunctions
import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.LargerCoefficients

noncomputable section

namespace SteinbergForms.Lifting.Nets
open CategoryTheory Limits RamanujanBound Finset Degrees Topology
open Filter (Tendsto)

variable {ι κ : Type} [Fintype κ] [DecidableEq κ] {n W : ℕ} {A : Nets κ n} {S : ι → A.Parts} {ν : Sides ι κ} {C D : LenCat ℚ}

variable (S) in
def Copies (F : A.Mod C → ℝ) : Prop := ∀ {M N : A.Mod C} (p : ℕ), Tors S N → (M ≅ ⨁ fun _ : Fin p => N) → F M = p * F N

omit [Fintype κ] in
theorem Tors.sum {N : A.Mod C} (t : Tors S N) (p : ℕ) : Tors S (⨁ fun _ : Fin p => N) :=
  (Tors S).prop_of_iso ((Tors S).ι.mapBiproduct fun _ : Fin p => ⟨N, t⟩) (⨁ fun _ : Fin p => (⟨N, t⟩ : (Tors S).FullSubcategory)).2

theorem Valid.near {F G : A.Mod C → ℝ} (h : Valid S ν W F) (a : ∀ {N}, Tors S N → |G N| ≤ W * A.size W N)
    (b : ∀ {N}, Tors S N → |F N - G N| ≤ 3 * (W * A.defect W N)) : Valid S ν (7 * W) G ∧ (Long S W F → Long S (7 * W) G) := by
  have m (N : A.Mod C) : 0 ≤ W * A.defect W N ∧ 7 * (W * A.defect W N) ≤ (7 * W : ℕ) * A.defect (7 * W) N :=
    ⟨mul_nonneg W.cast_nonneg (defect_nonneg ..), by grw [← show A.defect W N ≤ A.defect (7 * W) N from A.defect_mono N (by omega)]; simp [mul_assoc]⟩
  refine ⟨⟨⟨fun t => (a t).trans (size_le (by omega) _), fun {M N P} t e => ?_⟩, fun {N _} t k => ?_⟩, fun l k N P t e => ?_⟩
  · have := And.intro (h.ext t e) (And.intro (b t) (And.intro (b (t.ext e).1) (b (t.ext e).2)))
    obtain ⟨_, _, e⟩ := e
    simp only [_root_.abs_le] at this ⊢
    constructor <;> linarith [m M, m P, mul_le_mul_of_nonneg_left (A.defect_short W e).2.1 W.cast_nonneg]
  · grw [abs_sub_le _ (F N), abs_sub_comm, b t, h.side t k]; linarith [m N]
  · have p := (abs_sum_le_sum_abs _ (range k)).trans (sum_le_sum fun j l => b ((t.chain e j (mem_range.1 l).le).ext (e j (mem_range.1 l))).1)
    have q := sum_le_sum (s := range k) fun j _ => (m (P j)).2
    have := And.intro (l k N P t e) (And.intro (b t) (b (t.chain e k le_rfl)))
    simp only [_root_.abs_le, sum_sub_distrib, ← mul_sum] at this p q ⊢
    constructor <;> linarith [m (N k), mul_le_mul_of_nonneg_left (defect_chain e W) W.cast_nonneg]

section
variable (F : ∀ x : Stage, A.Mod x.cat → ℝ) (𝒰 : Ultrafilter Stage)

def limitFunctional (N : A.Mod C) : ℝ := Filter.limUnder 𝒰 fun x => F x (N.map (x.emb C))

variable {F 𝒰} (h : ∀ x, Valid S ν W (F x)) (u : 𝒰 ≤ Stage.late)
include h u

theorem tendsto_limitFunctional {N : A.Mod C} (t : Tors S N) : Tendsto (fun x => F x (N.map (x.emb C))) 𝒰 (𝓝 (limitFunctional F 𝒰 N)) := by
  have : ∀ᶠ x in 𝒰, |F x (N.map (x.emb C))| ≤ W * A.size W N := u <| (Stage.has C).mono fun x _ => by simpa [size_map] using (h x).abs_le (t.map (x.emb C))
  obtain ⟨x, -, h⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒰.map fun x => F x (N.map (x.emb C))) (this.mono fun _ => _root_.abs_le.1)
  exact tendsto_nhds_limUnder ⟨x, h⟩

theorem valid_limitFunctional : Valid S ν W (limitFunctional (C := C) F 𝒰) where
  abs_le t := le_of_tendsto (tendsto_limitFunctional h u t).abs <| u <| (Stage.has C).mono fun x _ => by simpa [size_map] using (h x).abs_le (t.map (x.emb C))
  ext t e := le_of_tendsto (((tendsto_limitFunctional h u t).sub (tendsto_limitFunctional h u (t.ext e).1)).sub (tendsto_limitFunctional h u (t.ext e).2)).abs <| u <|
    (Stage.has C).mono fun x _ => by simpa [defect_map] using (h x).ext (t.map _) (e.map (x.emb C))
  side t k := le_of_tendsto ((tendsto_limitFunctional h u t).sub_const _).abs <| u <| (Stage.has C).mono fun x _ => by
    simpa [defect_map, len_obj (x.emb C)] using (h x).side (t.map _) fun i => kills_map (k i) (x.emb C)

theorem long_limitFunctional (l : ∀ x, Long S W (F x)) : Long S W (limitFunctional (C := C) F 𝒰) := fun k N P t e =>
  le_of_tendsto (((tendsto_limitFunctional h u t).sub (tendsto_limitFunctional h u (t.chain e k le_rfl))).sub (tendsto_finsetSum _ fun j l =>
    tendsto_limitFunctional h u ((t.chain e j (mem_range.1 l).le).ext (e j (mem_range.1 l))).1)).abs <| u <| (Stage.has C).mono fun x _ => by
      simpa [defect_map] using l x k (fun j => (N j).map _) (fun j => (P j).map _) (t.map _) fun j l => (e j l).map (x.emb C)

theorem abs_limitFunctional_sub_mul_le (k : ∀ x, Copies S (F x)) {M : A.Mod C} {N : A.Mod D} {c : ℝ} (t : Tors S N) (e : M.ranks = c • N.ranks) :
    |c * limitFunctional F 𝒰 N| ≤ W * A.size W M ∧ |limitFunctional F 𝒰 M - c * limitFunctional F 𝒰 N| ≤ 3 * (W * A.defect W M) := by
  have s := t.of_ranks e
  have b : |c * limitFunctional F 𝒰 N| ≤ W * A.size W M := by
    grw [abs_mul, (valid_limitFunctional h u).abs_le t, ← abs_of_nonneg (A.size_nonneg W M), size_of_ranks e, abs_mul, abs_of_nonneg (A.size_nonneg W N), mul_left_comm]
  refine ⟨b, ?_⟩
  obtain z | z := le_or_gt c 0
  · grw [abs_sub, b, (valid_limitFunctional h u).abs_le s, size_of_ranks e, mul_nonpos_of_nonpos_of_nonneg z (size_nonneg ..), ← defect_nonneg]; simp
  suffices ∀ q : ℕ, 0 < q → q * (|limitFunctional F 𝒰 M - c * limitFunctional F 𝒰 N| - 3 * (W * A.defect W M)) ≤ W * A.size W N + |limitFunctional F 𝒰 N| by
    by_contra! l
    obtain ⟨q, a, b⟩ := ((Filter.eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 l)).eventually_gt_atTop
      (W * A.size W N + |limitFunctional F 𝒰 N|))).exists
    exact b.not_ge (this q a)
  intro q o
  have qc : 0 < q * c := by positivity
  obtain ⟨p, a, b⟩ : ∃ p : ℕ, p ≤ q * c ∧ q * c < p + 1 := ⟨_, Nat.floor_le qc.le, Nat.lt_floor_add_one _⟩
  have : |q * limitFunctional F 𝒰 M - p * limitFunctional F 𝒰 N| ≤ W * (3 * (q * A.defect W M) + A.size W N) := by
    refine le_of_tendsto (((tendsto_limitFunctional h u s).const_mul _).sub ((tendsto_limitFunctional h u t).const_mul _)).abs (u ?_)
    filter_upwards [Stage.has C, Stage.has D, Stage.mono (M := ⨁ fun _ : Fin p => N) (N := ⨁ fun _ : Fin q => M)
      (by simp [Mod.ranks_sum, e, smul_smul, qc.ne']) ((div_le_one qc).2 a)] with x _ _ ⟨v, _⟩
    have r := Mod.isShort_cokernel v
    have w := (s.sum q).map (x.emb C)
    have f := (abs_add_le ..).trans (add_le_add ((h x).ext w r.ext) ((h x).abs_le (w.ext r.ext).2))
    rw [sub_add_cancel, k x q (s.map _) ((Mod.mapFunctor _ (x.emb C)).mapBiproduct fun _ => M),
      k x p (t.map _) ((Mod.mapFunctor _ (x.emb D)).mapBiproduct fun _ => N), ← mul_add] at f
    refine f.trans (mul_le_mul_of_nonneg_left ?_ W.cast_nonneg)
    have := And.intro (A.defect_short W r).2.2 (A.size_short W r)
    simp only [defect_map, size_map, defect_of_ranks (Mod.ranks_sum ..), size_of_ranks (Mod.ranks_sum ..), defect_of_ranks e, size_of_ranks e,
      Fintype.card_fin] at this ⊢
    linarith [mul_le_mul_of_nonneg_right a (A.defect_nonneg W N), mul_le_mul_of_nonneg_right b.le (A.size_nonneg W N)]
  have l := (abs_add_le ..).trans (add_le_add this ((abs_mul (p - q * c) (limitFunctional F 𝒰 N)).trans_le
    (mul_le_of_le_one_left (abs_nonneg _) (_root_.abs_le.2 (by constructor <;> linarith)))))
  rw [show _ + _ = q * (limitFunctional F 𝒰 M - c * limitFunctional F 𝒰 N) by ring, abs_mul, Nat.abs_cast] at l
  linarith

theorem exists_functional (k : ∀ x, Copies S (F x)) : ∃ G : Functional S ν (7 * W), ((∀ x, Long S W (F x)) → G.IsLong) ∧
    ∀ {C : LenCat ℚ} {N : A.Mod C}, Tors S N → |limitFunctional F 𝒰 N - G N.ranks| ≤ 3 * (W * A.defect W N) := by
  have (L : Submodule ℝ (A.degrees.Block → ℝ)) : ∃ φ : (A.degrees.Block → ℝ) →ₗ[ℝ] ℝ, (∃ (C : LenCat ℚ) (N : A.Mod C), Tors S N ∧ ℝ ∙ N.ranks = L) →
      ∃ (C : LenCat ℚ) (N : A.Mod C), Tors S N ∧ ℝ ∙ N.ranks = L ∧ φ N.ranks = limitFunctional F 𝒰 N := by
    by_cases p : ∃ (C : LenCat ℚ) (N : A.Mod C), Tors S N ∧ ℝ ∙ N.ranks = L
    swap; · exact ⟨0, (p · |>.elim)⟩
    obtain ⟨C, N, t, e⟩ := p
    by_cases z : N.ranks = (0 : ℝ) • N.ranks
    · exact ⟨0, fun _ => ⟨C, N, t, e, .symm (by simpa [size_of_ranks z W |>.trans (zero_mul _)] using (valid_limitFunctional h u).abs_le t)⟩⟩
    obtain ⟨m, z⟩ := Function.ne_iff.1 z
    exact ⟨(limitFunctional F 𝒰 N / N.ranks m) • .proj m, fun _ => ⟨C, N, t, e, div_mul_cancel₀ _ (by simpa using z)⟩⟩
  choose φ p using this
  have z {C : LenCat ℚ} {M : A.Mod C} (t : Tors S M) :
      |φ (ℝ ∙ M.ranks) M.ranks| ≤ W * A.size W M ∧ |limitFunctional F 𝒰 M - φ (ℝ ∙ M.ranks) M.ranks| ≤ 3 * (W * A.defect W M) := by
    obtain ⟨D, N, t, e, f⟩ := p _ ⟨C, M, t, rfl⟩
    obtain ⟨c, e⟩ := Submodule.mem_span_singleton.1 (e.ge (Submodule.mem_span_singleton_self _))
    rw [← congrArg (φ (ℝ ∙ M.ranks)) e, map_smul, f]; exact abs_limitFunctional_sub_mul_le h u k t e.symm
  have v (C) := (valid_limitFunctional (C := C) h u).near (fun t => (z t).1) fun t => (z t).2
  refine ⟨⟨fun ρ => φ (ℝ ∙ ρ) ρ, fun c ρ => ?_, fun C => (v C).1⟩, fun l C => (v C).2 (long_limitFunctional h u l), fun t => (z t).2⟩
  obtain rfl | e := eq_or_ne c 0; · simp
  rw [Submodule.span_singleton_smul_eq e.isUnit, map_smul]; rfl

end

variable (ι κ n W) in
theorem Long.near : ∃ V : ℕ, ∀ {A : Nets κ n} {S : ι → A.Parts} {C : LenCat ℚ} {F : A.Mod C → ℝ}, Adds S W F → Long S W F → ∀ {k} {N P : ℕ → A.Mod C}
    {u : ∀ j, P j ⟶ N j} {v : ∀ j, N j ⟶ N (j + 1)}, (∀ j, Tors S (N j)) → (∀ j, Tors S (P j)) → (∀ j < k, u j ≫ v j = 0) →
      |F (N 0) - F (N k) - ∑ j ∈ range k, F (P j)| ≤ (W + 1) * (V *
        (A.defect V (N k) + ∑ j ∈ range k, A.defect V (P j) + ∑ a ∈ window κ V, ∑ j ∈ range k, shortError ((u j).app a) ((v j).app a))) := by
  refine (Adds.cospan.{0, 0} ι κ n W).imp fun V near A S C F f l k N P u v t s z => ?_
  let I : ∀ j : ℕ, (X : A.Mod C) × (X ⟶ N j) := Nat.rec ⟨_, 𝟙 _⟩ fun j X => ⟨_, image.ι (X.2 ≫ v j)⟩
  have (j : ℕ) : Mono (I j).2 := by cases j; exacts [inferInstanceAs (Mono (𝟙 _)), inferInstanceAs (Mono (image.ι _))]
  have (j : ℕ) : ∃ q : (I j).1 ⟶ (I (j + 1)).1, Epi q ∧ q ≫ (I _).2 = (I j).2 ≫ v j := ⟨_, inferInstanceAs (Epi (factorThruImage _)), image.fac _⟩
  have o : (I 0).1 = N 0 := rfl
  clear_value I
  choose q _ e using this
  let E (j a) := len ((N j).obj a) - len ((I j).1.obj a)
  have tI (j) := (t j).sub (I j).2
  have a := l k (fun j => (I j).1) (fun j => kernel (q j)) (tI 0) fun j _ => (Mod.isShort_kernel _).ext
  have b := near f (I k).2 (𝟙 _) (tI k) (t k) (t k)
  have c (j) (m : j ∈ range k) : |F (kernel (q j)) - F (P j)| + A.defect W (kernel (q j)) ≤
      V * (A.defect V (P j) + ∑ a ∈ window κ V, (shortError ((u j).app a) ((v j).app a) + (E j a - E (j + 1) a))) := by
    refine (near f (kernel.lift (v j) (kernel.ι (q j) ≫ (I j).2) (by simp [← e])) (kernel.lift _ _ (z j (mem_range.1 m))) ((tI j).sub (kernel.ι _))
      (s j) ((t j).sub (kernel.ι _))).trans_eq ?_
    congr 3; ext a
    rw [isoError_eq, isoError_eq, rank_of_mono, ← rank_comp_mono _ ((kernel.ι (v j)).app a), ← Mod.comp_app, kernel.lift_ι]
    simp only [Mod.len_kernel, rank_of_epi ((q j).app a), shortError, E]; ring
  have d := add_le_add b (sum_le_sum c)
  rw [← mul_sum, ← mul_add] at d
  refine .trans ?_ (mul_le_mul_of_nonneg_left (d.trans_eq (congrArg _ ?_)) (by positivity))
  · have x := abs_sum_le_sum_abs (fun j => F (kernel (q j)) - F (P j)) (range k)
    have y := sum_nonneg (s := range k) fun j _ => A.defect_nonneg W (kernel (q j))
    have w := mul_nonneg W.cast_nonneg (add_nonneg (abs_nonneg (F (I k).1 - F (N k))) ((abs_nonneg _).trans x))
    simp only [_root_.abs_le, sum_sub_distrib, sum_add_distrib, o] at a x ⊢
    constructor <;> linarith [A.defect_nonneg W (I k).1, le_abs_self (F (I k).1 - F (N k)), neg_abs_le (F (I k).1 - F (N k))]
  · rw [sum_add_distrib (s := range k), sum_comm]
    simp only [sum_add_distrib, fun a => sum_range_sub' (E · a) k]
    simp only [isoError_eq, rank_of_mono, sum_add_distrib, sum_sub_distrib, E, o, ← mul_sum]; ring

end SteinbergForms.Lifting.Nets
