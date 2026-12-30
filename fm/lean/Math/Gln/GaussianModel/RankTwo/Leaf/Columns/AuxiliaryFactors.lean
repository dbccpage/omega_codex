import Gln.GaussianModel.RankTwo.Leaf.Columns.OuterExponent

noncomputable section
namespace RankTwoForms.Leaf.Column.Setting
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub ValuedField Filter Topology Finset Congruence Rows MeasureTheory
open Lattices hiding move Lat

variable {τ : Scale} {F K : Lin} [Tensor F] [Tensor K] [ValuedField K] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {T : Setting K 𝓛} {A A' : G × Pt → K.Sub Unit}
  {I R R' : G × Pt → K.Sub Unit} {B L M Λ Λ' : K.Mod Unit} {η q r s n n' ϱ ϱ' : ℝ} {t : ℚ} {U : Set Lattices.Lat} {S S' S₀ : Set Site} {o : G → ℝ}

theorem Aux.copy (a : T.Aux R ϱ n Λ S) (σ) : T.Aux (fun z => perm σ (R z)) ϱ n (move σ Λ) (σ '' S) :=
  ⟨a.1.copy σ, a.2.image σ, fun z => On.image (a.3 z) σ, Lies.image a.4 σ, lattice_move a.5 σ⟩

theorem Aux.mul (a : T.Aux R ϱ n Λ S) (b : T.Aux R' ϱ' n' Λ' S') (d : Disjoint S S') : T.Aux (fun z => R z ⊔ R' z) (ϱ * ϱ') (n + n') (Λ * Λ') (S ∪ S') :=
  have := a.4; have := b.4
  ⟨a.1.sup b.1 a.3 fun z => On.compl (b.3 z) d, a.2.union b.2, fun z => by sites [a.3 z, b.3 z], by sites, lattice_mul a.5 b.5⟩

theorem Aux.len_mul (a : T.Aux R ϱ n Λ S) (t) (o : ∀ z, On Sᶜ (A z)) (L M : K.Mod Unit) (x : Lies Sᶜ L := by sites) (y : Lies Sᶜ M := by sites)
    (w : L ≲ M := by within) : tubeLen (T.S.point t) (fun z => A z ⊔ R z) (L * Λ) (M * Λ) = fun g => rankAt R g * tubeLen (T.S.point t) A L M g :=
  funext fun g => a.1.len_mul (T.generic t) o (by simpa using a.3) (by simpa using a.4) a.5 L M g x y w

theorem Lifts.copy {σ} (e : ∀ z, perm σ (I z) = I z) : T.Lifts I R ϱ Λ U t s q η → T.Lifts I (fun z => perm σ (R z)) ϱ (move σ Λ) U t s q η
  | ⟨Y, l, h⟩ => ⟨move σ Y, (move σ).mono l, by rw [← len_perm σ Λ, ← len_perm σ Y] at h; simpa [e] using h⟩

theorem Lifts.mul (h : T.Lifts I R ϱ Λ U t s q η) (a : T.Aux R ϱ n Λ S) (b : T.Aux R' ϱ' n' Λ' S') (c : S₀.Countable) (o : ∀ z, On S₀ (I z))
    (d : Disjoint (S₀ ∪ S) S') : T.Lifts I (fun z => R z ⊔ R' z) (ϱ * ϱ') (Λ * Λ') U t s q η := by
  obtain ⟨Y, l, h⟩ := h
  obtain ⟨V, v, y⟩ := exists_lies Y
  obtain ⟨σ, f, k⟩ := exists_perm_disjoint (c.union a.2) v b.2 d.symm
  have := a.4; have := b.4
  have e : move σ Λ = Λ := Lies.fixed (by sites) f
  replace y := Lies.image y σ
  replace l := ((move σ).mono l).trans e.le
  rw [← len_perm σ Λ, ← len_perm σ Y] at h
  simp only [Hom.map_sup, move_twist, e, On.fixed (On.inl (o _)) f, On.fixed (On.inr (a.3 _)) f] at h
  generalize move σ Y = Y at *
  refine ⟨Y * Λ', mul_le_mul_of_apart l le_rfl, ?_⟩
  rw [← twist_mul, ← sup_mul_eq, b.len_mul _ (fun z => by sites [a.3 z]) Λ _]
  simp only [← sup_assoc]
  rw [b.len_mul _ (fun z => by sites [a.3 z, o z]) Y _, b.1.above_mul U _ (bdd_tubeLen _ _)]
  have := b.1.tame_rank; have := a.1.tame_len T.ρ Λ (Y ⊔ twist s Λ)
  generalize tubeLen (T.S.point T.ρ) R Λ (Y ⊔ twist s Λ) = x at *
  have k := (T.above U).mono (f := fun g => min (rankAt R' g * x g) (q * (ϱ * ϱ'))) (g := fun g => ϱ' * min (x g) (q * ϱ) + |rankAt R' g * x g - ϱ' * x g|)
    fun g => by rw [mul_min_of_nonneg _ _ b.1.pos.le, mul_comm ϱ' (q * ϱ), mul_assoc]; clear * -; grind
  grw [k, Weight.map_add, T.above_abs_le U _, b.1.mean_abs_mul x, Weight.const_mul]
  linarith [mul_le_mul_of_nonneg_left h b.1.pos.le]

theorem exists_common {ι : Type} (J : Finset ι) {I : ι → G × Pt → K.Sub Unit} {U : ι → _} {s q η : ι → ℝ} (c : S₀.Countable) (o : ∀ i z, On S₀ (I i z))
    (h : ∀ i, ∃ R ϱ Λ S, T.Aux R ϱ n Λ S ∧ (∀ z, On Sᶜ (I i z)) ∧ T.Lifts (I i) R ϱ Λ (U i) t (s i) (q i) (η i)) :
    ∃ R ϱ Λ S, T.Aux R ϱ (#J * n) Λ S ∧ Disjoint S₀ S ∧ ∀ i ∈ J, T.Lifts (I i) R ϱ Λ (U i) t (s i) (q i) (η i) := by
  induction J using Finset.cons_induction with
  | empty => exact ⟨fun _ => ⊥, 1, ball 0, ∅, ⟨by simpa using Sized.system (T := T) ⟨one_pos, by simp, .one⟩, by simp, fun _ => by sites, by sites, .refl _⟩, by simp⟩
  | cons i J m ih =>
    obtain ⟨R, ϱ, Λ, S, a, d, l⟩ := ih
    obtain ⟨R', ϱ', Λ', S', b, o', l'⟩ := h i
    obtain ⟨σ, f, k⟩ := exists_copy (c.mono (Set.inter_subset_left (t := S'ᶜ))) b.2 (c.union a.2) (by sites)
    have b := b.copy σ
    refine ⟨_, _, _, _, by rw [card_cons, Nat.cast_succ, add_one_mul]; exact a.mul b (by sites), by sites,
      (forall_mem_cons ..).2 ⟨?_, fun j m => (l j m).mul a b c (o j) k⟩⟩
    simpa only [sup_comm (R _), mul_comm ϱ, mul_comm Λ] using (l'.copy fun z => On.fixed (On.inter (o i z) (o' z)) f).mul b a c (o i) (by sites)

variable (T) in
structure Based (A : G × Pt → K.Sub Unit) (o : G → ℝ) (η : ℝ) (M B : K.Mod Unit) : Prop where
  bounded : M ≲ ball 0
  lattice : B ≋ ball 0
  tame : Tame o
  order : ∃ Y m ζ, 0 ≤ m ∧ T.V.emb Y = span M ∧ (mean T.𝒰 fun g => max 0 (o g - T.orderOf A (span M) m g)) + m * ζ ≤ η ∧ ζ ≤ η ∧
    ∀ s ≥ 0, mean T.𝒰 (tubeLen (T.S.point T.ρ) A B (M ⊔ twist s B)) ≤ s * ζ

theorem Typed.based {X} (h : T.Typed X r o η M) : ∀ᶠ k in atTop, T.Based (T.V.tube X) (r * o ·) (2 * η * r) M (ball k) := by
  obtain ⟨b, a, Y, m, m₀, e, l, k, h⟩ := h
  have z := (mean T.𝒰).nonneg (fun g => (tubeLen_mem (L := ball k) (L' := M ⊔ ball (k + 1)) (T.S.point T.ρ) (T.V.tube X) g).1) (bdd_tubeLen _ _)
  simp only [← orderOf_tube X 1, perm_one, e] at l
  filter_upwards [eventually_ge_atTop (1 + k)] with j u
  refine ⟨b, by within, by fun_prop, Y, m, mean T.𝒰 (T.length X (ball k) (M ⊔ ball (k + 1))), m₀, e, by linarith, by nlinarith, fun s p => ?_⟩
  rw [← Weight.const_mul]
  refine Weight.mono _ (fun g => le_of_tendsto_of_tendsto' (tendsto_len _ _ (ball j) _ g) ((tendsto_len _ _ (ball k) _ g).const_mul s) fun q => ?_)
    (bdd_tubeLen _ _) ((Bdd.const _).mul (bdd_tubeLen _ _))
  rw [sup_right_comm M, sup_right_comm M (ball _)]
  refine (len_sup_twist_le _ _ p).trans (mul_le_mul_of_nonneg_left ?_ p)
  have := le_len_sup_twist (ball k) (M ⊔ sub (T.V.tube X (g, q))) zero_le_one
  exact le_trans (by gcongr) (by simpa [add_comm k] using this : gens (ball (1 + k)) (M ⊔ sub (T.V.tube X (g, q))) ≤ _)

theorem Based.ordered (h : T.Based A o η M B) (w : L ≲ ball 0) (l : M ⊔ B ≤ L) (u : L ≤ sub (span M) ⊔ B) : T.Ordered A L o η := by
  obtain ⟨-, b, a, Y, m, ζ, m₀, e, k, -, h⟩ := h
  rw [sup_le_iff] at l
  refine ⟨⟨w, b.2.trans_le l.2⟩, a, Y, m, ζ, m₀, e ▸ k, fun s p => le_trans ?_ (h s p)⟩
  refine Weight.mono _ (fun g => le_of_tendsto_of_tendsto' (tendsto_len _ _ L _ g) (tendsto_len _ _ B _ g) fun q => ?_) (bdd_tubeLen _ _) (bdd_tubeLen _ _)
  nth_rw 1 [e, show L = B ⊔ L ⊓ sub (span M) by rw [sup_comm, inf_sup_assoc_of_le _ l.2, inf_of_le_left u]]
  rw [len_sup_of_le (le_sup_left.trans le_sup_left)]
  exact len_mono_right _ (sup_le_sup_right (sup_le_sup (le_inf l.1 (le_sub_span M)) ((twist s).mono l.2)) _)

theorem Based.self (h : T.Based A o η M B) : T.Ordered A (M ⊔ B) o η := h.ordered (h.1.sup h.2.1) le_rfl (sup_le_sup_right (le_sub_span M) _)

theorem System.order_sup (h : T.System A r n) (a : T.System R ϱ n') (x : ∀ z, On S (A z)) (x' : ∀ z, On Sᶜ (R z)) {Y} (y : On S Y) (m g) :
    T.orderOf (fun z => A z ⊔ R z) Y m g = rankAt R g * T.orderOf A Y m g := by
  have this (t s) := a.len_mul (Λ := ball 0) (T.O.over t).generic x x' (by sites) (.refl _) (lat Y) (ball s) g
  simp only [mul_ball_eq, twist_zero] at this
  simp only [orderOf, h.rank_sup a x x', this, mul_div_assoc, Weight.const_mul]; ring

theorem System.mean_short (a : T.System R ϱ n) {f} (b : Tame o) (c : Tame f) :
    (mean T.𝒰 fun g => max 0 (ϱ * o g - rankAt R g * f g)) ≤ ϱ * mean T.𝒰 fun g => max 0 (o g - f g) := by
  have := a.tame_rank
  rw [← add_zero (ϱ * _), ← Weight.const_mul]
  nth_rw 3 [← a.mean_abs_mul f]
  rw [← Weight.map_add]
  exact Weight.mono _ fun g => by rw [mul_max_of_nonneg _ _ a.pos.le]; grind

theorem Based.mul (h : T.Based A o η M B) (s : T.System A r n) (a : T.Aux R ϱ n' Λ S) (x : ∀ z, On Sᶜ (A z)) (y : Lies Sᶜ M) (z : Lies Sᶜ B) :
    T.Based (fun z => A z ⊔ R z) (ϱ * o ·) (ϱ * η) (M * Λ) (B * Λ) := by
  obtain ⟨w, b, c, Y, m, ζ, m₀, e, k, l, h⟩ := h
  have := a.lies
  have p := a.1.pos
  have sp : span (M * Λ) = span M := by simp [a.5.span_eq]
  refine ⟨(smul_within w).trans a.5.1, lattice_mul b a.5, by fun_prop, Y, m, ϱ * ζ, m₀, sp ▸ e, ?_, by gcongr, fun s q => ?_⟩
  · simp only [sp, s.order_sup a.1 x (by simpa using a.3) (Y := span M) (by sites)]
    grw [a.1.mean_short c (e ▸ s.tame_order Y m₀), ← k]; linarith
  · rw [← twist_mul, ← sup_mul_eq, a.len_mul _ x B _, a.1.mean_mul _ (bdd_tubeLen _ _)]
    grw [h s q]; linarith

end RankTwoForms.Leaf.Column.Setting
