import Gln.GaussianModel.SteinbergForms.Canonical.Separation.IndependentCopies

noncomputable section
namespace SteinbergForms.Canonical.FunctionFieldWithConstants
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub PairedFactors Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P ι : Type} [Finite ι] {𝓐 : FunctionFieldWithConstants K P} {l l' m m' : Filter P} {θ a b : ℝ} {I : P → K.Mod Unit} {t : P → ℝ}

variable (𝓐) in
def Parts (l m : Filter P) : Prop := ∃ U ∈ l, ∃ V ∈ m, ∀ θ, ∀ η > 0, ∃ f, 𝓐.IsLaw f ∧ (∀ y ∈ U, 1 - f y 0 ≤ η) ∧ ∀ y ∈ V, f y θ ≤ η

namespace Parts

theorem mono (h : 𝓐.Parts l m) (a : l' ≤ l) (b : m' ≤ m) : 𝓐.Parts l' m' := have ⟨U, u, V, v, h⟩ := h; ⟨U, a u, V, b v, h⟩

theorem bot_left : 𝓐.Parts ⊥ m := ⟨∅, trivial, _, univ_mem, fun _ _ p => ⟨_, ⟨_, .const ⊥, fun _ => bot_le, rfl⟩, by simp [p.le]⟩⟩

theorem bot_right : 𝓐.Parts l ⊥ := ⟨_, univ_mem, ∅, trivial, fun _ _ p => ⟨_, ⟨_, .const _, fun _ => le_rfl, rfl⟩, by simp [p.le]⟩⟩

theorem sup_right : 𝓐.Parts l m → 𝓐.Parts l m' → 𝓐.Parts l (m ⊔ m') := fun ⟨U, u, V, v, h⟩ ⟨U', u', V', v', k⟩ => by
  refine ⟨_, inter_mem u u', _, union_mem_sup v v', fun θ η p => ?_⟩
  obtain ⟨f, i, a, b⟩ := h θ _ (half_pos p)
  obtain ⟨g, j, c, d⟩ := k θ _ (half_pos p)
  refine ⟨_, (i.join j).1, fun y m => by nlinarith [a y m.1, c y m.2, i.le_one y 0, j.le_one y 0], ?_⟩
  rintro y (m | m); exacts [by nlinarith [b y m, i.nonneg y θ, j.le_one y θ], by nlinarith [d y m, j.nonneg y θ, i.le_one y θ]]

theorem sup_left : 𝓐.Parts l m → 𝓐.Parts l' m → 𝓐.Parts (l ⊔ l') m := fun ⟨U, u, V, v, h⟩ ⟨U', u', V', v', k⟩ => by
  refine ⟨_, union_mem_sup u u', _, inter_mem v v', fun θ η p => ?_⟩
  obtain ⟨f, i, a, b⟩ := h θ _ (half_pos p)
  obtain ⟨g, j, c, d⟩ := k θ _ (half_pos p)
  refine ⟨_, (i.join j).2.1, ?_, fun y m => by nlinarith [b y m.1, d y m.2, i.nonneg y θ, j.nonneg y θ]⟩
  rintro y (m | m); exacts [by nlinarith [a y m, i.le_one y 0, j.nonneg y 0], by nlinarith [c y m, j.le_one y 0, i.nonneg y 0]]

theorem of_lt (i : 𝓐.Lat I) (u : ∀ y, I y ≤ ball 0) {F G : ℝ → ℝ} (f : ∀ s ≥ 0, Tendsto (fun y => dep s (I y) ⊥) l (𝓝 (F s)))
    (g : ∀ s ≥ 0, Tendsto (fun y => dep s (I y) ⊥) m (𝓝 (G s))) [m.NeBot] (p : 0 < θ) (lt : G θ < F θ) : 𝓐.Parts l m := by
  obtain rfl | _ := l.eq_or_neBot
  · exact bot_left
  obtain ⟨N, small, n⟩ := (((tendsto_const_div_atTop_nhds_zero_nat θ).eventually_lt_const (half_pos (sub_pos.2 lt))).and (eventually_gt_atTop 0)).exists
  obtain ⟨h, z, rfl⟩ : ∃ h > 0, N * h = θ := ⟨θ / N, by positivity, by field_simp⟩
  rw [mul_div_cancel_left₀ _ (by positivity)] at small
  obtain ⟨s, s₀, lt⟩ : ∃ s ≥ 0, G (s + h + h + h) - G (s + h + h) < F (s + h) - F s := by
    by_contra! c
    have (k : ℕ) : F (k * h) ≤ G (k * h + h + h) := by
      induction k with
      | zero => exact (le_of_tendsto' (f _ (by simp)) fun y => by simp [dep_eq, u, len_of_le]).trans (ge_of_tendsto' (g _ (by positivity)) fun _ => dep_nonneg ..)
      | succ k i => rw [Nat.cast_succ, add_one_mul]; linarith [c (k * h) (by positivity)]
    have k := le_of_tendsto' (b := 2 * h) ((g (N * h + h + h) (by positivity)).sub (g _ p.le)) fun y =>
      (dep_sub_dep (u y) (by linarith)).2.trans (by nlinarith [rk_le_one (lead (N * h + h + h) (I y))])
    linarith [this N]
  obtain ⟨a, x, lt⟩ := exists_between lt
  obtain ⟨b, lt, y⟩ := exists_between lt
  have U : ∀ᶠ y in l, b / h ≤ rk (lead (s + h) (I y)) := (((f (s + h) (by positivity)).sub (f s s₀)).eventually_const_le y).mono fun y k =>
    (div_le_iff₀ z).2 (by linarith [(dep_sub_dep (u y) (le_add_of_nonneg_right (a := s) z.le)).2])
  have V : ∀ᶠ y in m, rk (lead (s + h + h) (I y)) ≤ a / h := (((g _ (by positivity)).sub (g _ (by positivity))).eventually_le_const x).mono fun y k =>
    (le_div_iff₀ z).2 (by linarith [(dep_sub_dep (u y) (le_add_of_nonneg_right (a := s + h + h) z.le)).1])
  refine ⟨_, U, _, V, fun θ η e => ?_⟩
  replace lt := div_lt_div_of_pos_right lt z
  obtain ⟨κ, q, k⟩ := IsLaw.deepen (𝓐 := 𝓐) z θ e
  obtain ⟨f, j, c⟩ := IsLaw.threshold ⟨I, i, u, rfl⟩ lt ⟨V.exists.elim fun _ k => ((rk_nonneg _).trans k).trans_lt lt, U.exists.elim fun _ k => k.trans (rk_le_one _)⟩ q
  exact (k f (s + h) j).imp fun _ d => ⟨d.1, fun y m => (d.2 y).1 ((c ..).1 m), fun y m => (d.2 y).2 ((c ..).2 m)⟩

theorem compact {Q : Type} [TopologicalSpace Q] {pos : P → Q} {C D : Set Q} (c : IsCompact C) (d : IsCompact D)
    (h : ∀ p ∈ C, ∀ q ∈ D, 𝓐.Parts (l ⊓ .comap pos (𝓝 p)) (l ⊓ .comap pos (𝓝 q))) : 𝓐.Parts (l ⊓ 𝓟 (pos ⁻¹' C)) (l ⊓ 𝓟 (pos ⁻¹' D)) := by
  have key {U q} (h : U ∈ l ⊓ .comap pos (𝓝 q)) : ∃ A ∈ 𝓝 q, U ∈ l ⊓ 𝓟 (pos ⁻¹' A) := by
    obtain ⟨_, a, _, ⟨A, b, s⟩, rfl⟩ := h
    exact ⟨A, b, inter_mem_inf a s⟩
  have union (A B : Set Q) : l ⊓ 𝓟 (pos ⁻¹' (A ∪ B)) = l ⊓ 𝓟 (pos ⁻¹' A) ⊔ l ⊓ 𝓟 (pos ⁻¹' B) := by simp [← inf_sup_left]
  refine c.induction_on (by simpa using bot_left) (fun _ _ s h => h.mono (by gcongr) le_rfl) (fun _ _ a b => union .. ▸ a.sup_left b) fun p m => ?_
  obtain ⟨U, u, h⟩ : 𝓐.Parts (l ⊓ .comap pos (𝓝 p)) (l ⊓ 𝓟 (pos ⁻¹' D)) := by
    refine d.induction_on (by simpa using bot_right) (fun _ _ s h => h.mono le_rfl (by gcongr)) (fun _ _ a b => union .. ▸ a.sup_right b) fun q k => ?_
    obtain ⟨U, u, V, v, h⟩ := h p m q k
    exact (key v).imp fun _ k => ⟨nhdsWithin_le_nhds k.1, U, u, V, k.2, h⟩
  exact (key u).imp fun _ k => ⟨nhdsWithin_le_nhds k.1, U, k.2, h⟩

end Parts

variable (𝓐) in
def valuedTestFunctions : Set (P → ℝ) := {t | ∃ (ι : Type) (_ : Finite ι) (A : P → K.Sub ι), 𝓐.Mem A ∧ ∃ θ > 0, ∃ M ≤ ball 0, ∃ Z ≤ ball 0, t = fun y => dep θ M (Z ⊔ sub (A y))}

theorem parts_of_lt (h : t ∈ 𝓐.valuedTestFunctions) (f : ∀ t ∈ 𝓐.valuedTestFunctions, ∃ c, Tendsto t l (𝓝 c)) (g : ∀ t ∈ 𝓐.valuedTestFunctions, ∃ c, Tendsto t m (𝓝 c)) [l.NeBot] [m.NeBot]
    (x : Tendsto t l (𝓝 a)) (y : Tendsto t m (𝓝 b)) (lt : a < b) : 𝓐.Parts l m := by
  obtain ⟨ι, _, A, mem, θ, p, M, i, Z, j, rfl⟩ := h
  obtain ⟨S, s, o⟩ := ((Lat.const Z).sup mem.lat).exists_lies
  obtain ⟨T, t, u⟩ := (Lat.const (𝓐 := 𝓐) M).exists_lies
  obtain ⟨Q, -, q, r, -⟩ := exists_hall_matrix_len (K := K) (r := (Nat.card ι + 1)⁻¹) Unit (s.union t) (by simp [inv_le_one_iff₀]) one_pos
  have v := u (nonempty_of_neBot l).some
  obtain ⟨φ, -, -, -, -, -, e⟩ := Canonical.exists_basis Unit (M := M ⊓ (sub Q).pow ι) (inf_le_left.trans i).within (by
    grw [span_le_iff.2 (inf_le_right.trans (le_of_eq (b := sub (Q.pow ι)) (by simp))), rk_pow, r]; simp; field_simp; simp) Set.countable_empty (by simp)
  have b : φ.act (ball 0) ≤ ball 0 := e.trans_le (inf_le_left.trans i)
  let τ (s y) := dep θ (φ.act (ball 0)) (φ.act (ball s) ⊔ Z ⊔ sub (A y))
  have test (s) (z : 0 ≤ s) : τ s ∈ 𝓐.valuedTestFunctions := ⟨ι, ‹_›, A, mem, θ, p, _, b, _, sup_le ((act_mono _ (ball_le_ball z)).trans b) j, rfl⟩
  have key (s) (z : 0 ≤ s) (y) : s - τ s y = dep s (φ.submodulePreimage (ball θ ⊔ (Z ⊔ sub (A y))) ⊓ ball 0) ⊥ := by
    rw [sub_eq_iff_eq_add']; refine (dep_add_dep inf_le_right z).symm.trans (congrArg (· + _) ?_)
    simp only [τ]
    rw [dep_eq le_rfl, dep_eq b, len_image _ _ _ (torsion b le_sup_left), ← sup_inf_assoc_of_le _ (ball_le_ball z), inf_comm, len_self_inf, sup_assoc, sup_left_comm _ (φ.act _)]
    generalize ball θ ⊔ (Z ⊔ sub (A y)) = N
    congr 1; refine le_antisymm (sup_le (act_le_iff.1 le_sup_left) (preact_mono _ le_sup_right)) fun x m => ?_
    obtain ⟨_, n, c, m, e⟩ := Lin.Sub.mem_sup.1 ((mem_preact _).1 m)
    obtain ⟨a, k, rfl⟩ := (mem_act _).1 n
    exact Lin.Sub.mem_sup.2 ⟨a, k, x - a, by rwa [mem_preact, map_sub, ← e, add_sub_cancel_left], by simp⟩
  have last (y) : rk Q * dep θ M (Z ⊔ sub (A y)) = τ θ y := by
    rw [← dep_inf_pow q (by sites) (by have := o y; sites), ← e]; simp only [τ, dep, ← sup_assoc, sup_eq_left.2 (act_ball_le b θ)]
  choose! F f using fun s z => f _ (test s z)
  choose! G g using fun s z => g _ (test s z)
  refine .of_lt ((((Lat.const _).sup ((Lat.const Z).sup mem.lat)).lat_preact φ).inf (.const _)) (fun _ => inf_le_right)
    (fun s z => ((f s z).const_sub s).congr (key s z)) (fun s z => ((g s z).const_sub s).congr (key s z)) p ?_
  rw [tendsto_nhds_unique (f θ p.le) ((x.const_mul _).congr last), tendsto_nhds_unique (g θ p.le) ((y.const_mul _).congr last), r]; gcongr

end SteinbergForms.Canonical.FunctionFieldWithConstants
