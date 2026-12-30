import Gln.GaussianModel.Ramanujan.Pigeonhole.LetterMeans

noncomputable section
namespace RamanujanBound.Pigeon
open CategoryTheory Limits Finset Space
open GaussianFoundations.Laurent (Op Products Lies OpField)
open scoped BigOperators

theorem exists_two_units {R : Type} [OpField R] (x : R) : ∃ y : Bool → Rˣ, x = y true - y false := by
  obtain ⟨S, c, l⟩ := GaussianFoundations.Laurent.exists_lies x
  obtain ⟨M⟩ := MatrixUnits.nonempty R Bool c
  have comm (i j y) : M.E i j * (x * y) = x * (M.E i j * y) := (l.apart (M.lies i j) M.disjoint).commute.symm.left_comm y
  have one := M.sum
  rw [Fintype.sum_bool] at one
  let y : Rˣ := ⟨M.E true false + M.E false true + x * M.E true true, M.E true false + M.E false true - x * M.E false false,
    by simp [mul_add, add_mul, mul_sub, mul_assoc, comm, M.mul, ← one]; abel, by simp [mul_add, add_mul, sub_mul, mul_assoc, comm, M.mul, ← one]; abel⟩
  exact ⟨(cond · y y⁻¹), by simp [y, ← mul_add, one]⟩

def Degree {V X : Type} (s : X → V) (d : ℕ) : Prop := ∃ k : X → Fin d, ∀ x y, s x = s y → k x = k y → x = y

variable {p : ℕ} {F : Fld p} {K : Type} [Field K] {J A V X : Type} [Fintype A] [Fintype V] [Fintype X] {k η : ℝ}

def Enough (R : ℕ) (k : ℝ) (j : ℕ) (η : ℝ) : Prop := ∃ b : ℕ, 0 < b ∧ 2 ^ b ≤ R ∧ 1600 * j ^ 2 * k ^ 3 / √b ≤ η

theorem exists_enough (k : ℝ) (j : ℕ) (pos : 0 < η) : ∃ R, ∀ n ≥ R, Enough n k j η := by
  obtain ⟨b, b0, l⟩ := ((Filter.eventually_gt_atTop 0).and
    (((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_div_atTop (1600 * j ^ 2 * k ^ 3)).eventually_le_const pos)).exists
  exact ⟨2 ^ b, fun n h => ⟨b, b0, h, l⟩⟩

theorem means_of_perms {L : GaussianFoundations.Lin} [GaussianFoundations.Tensor L] [GaussianFoundations.Complete L] [Products L] [Algebra K (Op L)] (o : (Space K (Op L)).Over F)
    (hard : HardWith L k) [Fintype J] [Nonempty V] (big : Enough (Fintype.card A) k (Fintype.card J * 2 + 1) η) (π : J → Equiv.Perm V)
    (x : J → V → ((fun _ : A => W K (Op L)) ⟶ fun _ => W K (Op L))) : ∃ (P : Means F A (Space K (Op L)) 1) (φ : V → _),
      ∑ v, isoError (φ v) ≤ 2 * η * Fintype.card V ∧ ∀ l, ∑ v, rank (defect P.Φ (x l v) (φ v) (φ (π l v))) ≤ 6 * η * Fintype.card V := by
  choose y e using fun l v a => exists_two_units ((op K).symm (x l v a))
  obtain ⟨b, b0, big, small⟩ := big
  let π' (l : Option (J × Bool)) := l.elim 1 (π ·.1)
  let y' (l : Option (J × Bool)) (v a) := l.elim 1 fun l => y l.1 v a l.2
  obtain ⟨P, φ, iso, comm⟩ := theorem_5_1 K o hard (J := Option (J × Bool)) (c := V ⊕ V) (η := η)
    ⟨fun l => Sum.elim (.inr <| π' l ·) (.inl <| (π' l).symm ·), by simp, fun l a => Sum.elim (fun v => ↑(y' l v a)⁻¹) fun v => y' l ((π' l).symm v) a, by simp⟩
    b0 big (by simpa using small)
  have sum {f : V ⊕ V → ℝ} (h : 𝔼 v, f v ≤ η) : ∑ v, f (.inl v) + ∑ v, f (.inr v) ≤ 2 * η * Fintype.card V := by
    grw [← Fintype.sum_sum_type, ← Fintype.card_mul_expect, h]; simp; linarith
  let u (l v) : (fun _ : A => W K (Op L)) ⟶ fun _ => W K (Op L) := fun a => op K (y' l v a : Op L)
  have near (l) : ∑ v, rank (defect P.Φ (u l v) (φ (.inl v)) (φ (.inr (π' l v)))) ≤ 2 * η * Fintype.card V := by
    have := le_of_add_le_of_nonneg_right (sum (comm l)) (sum_nonneg fun _ _ => rank_nonneg _)
    rw [← Equiv.sum_comp (π' l)] at this; simpa using this
  have one (v) : u none v = 𝟙 _ := funext fun _ => map_one (op K)
  have two (l v) : x l v = u (some (l, true)) v - u (some (l, false)) v := funext fun a => ((op K).symm_apply_eq.1 (e l v a)).trans (map_sub ..)
  clear_value u
  refine ⟨P, fun v => φ (.inl v), le_of_add_le_of_nonneg_left (sum iso) (sum_nonneg fun _ _ => isoError_nonneg _), fun l => ?_⟩
  have a := near none
  rw [← Equiv.sum_comp (π l)] at a
  have := add_le_add_three (near (some (l, true))) (near (some (l, false))) a
  simp only [← sum_add_distrib] at this
  refine le_trans (sum_le_sum fun v _ => ?_) (this.trans_eq (by ring))
  grw [← rank_sub_le, ← rank_comp_le_right ((P.Φ true).map (x l v)) (defect _ (u none _) ..), ← rank_sub_le]
  refine (congrArg rank ?_).le
  simp [defect, one, two, π']; abel

theorem isoError_corner {D : Type*} [Category D] [Abelian D] [SemiLength D] {P Q P' Q' : D} {i : P ⟶ P'} {r : P' ⟶ P} {j : Q ⟶ Q'} {s : Q' ⟶ Q}
    (a : i ≫ r = 𝟙 _) (b : j ≫ s = 𝟙 _) (φ : P' ⟶ Q') : isoError (i ≫ φ ≫ s) ≤ isoError φ + 2 * rank ((r ≫ i) ≫ φ - φ ≫ s ≫ j) := by
  have := mono_of_mono_fac a; have := mono_of_mono_fac b; have := epi_of_epi_fac a; have := epi_of_epi_fac b
  have u := (abs_rank_sub_le (i ≫ φ) ((i ≫ φ ≫ s) ≫ j)).trans (le_of_eq_of_le (by simp [reassoc_of% a]) (rank_comp_le_right i ((r ≫ i) ≫ φ - φ ≫ s ≫ j)))
  have v := (abs_rank_sub_le (r ≫ i ≫ φ ≫ s) (φ ≫ s)).trans (le_of_eq_of_le (by simp [b]) (rank_comp_le_left ((r ≫ i) ≫ φ - φ ≫ s ≫ j) s))
  rw [rank_comp_mono _ j, abs_le] at u; rw [rank_epi_comp r, abs_le] at v
  rw [isoError_eq, isoError_eq]; linarith [rank_sylvester i φ, rank_sylvester φ s, rank_of_mono i, rank_of_epi s]

theorem related_equal {C : LenCat K} (o : C.Over F) (hard : HardWith F.L k) [Nonempty V] {d : ℕ} (big : Enough (Fintype.card A) k ((d * d + 1) * 2 + 1) η)
    {s t : X → V} (ds : Degree s d) (dt : Degree t d) (E : V → A → C) (f : ∀ x, E (s x) ⟶ E (t x)) (le : ∀ v a, len (E v a) ≤ 1) :
    Related F s t E f ((6 * d * d + 14) * η * Fintype.card V) := by
  classical
  obtain ⟨L, _, _, -, _, _, ⟨j⟩, ⟨T⟩⟩ := o.exists_lin
  let G : (A → C) ⥤ (A → Space K (Op L)) := .pi fun _ => T.toFunctor
  have : G.Additive := ⟨funext fun _ => T.toFunctor.map_add⟩
  have : G.Linear K := ⟨fun _ _ => funext fun _ => T.toFunctor.map_smul ..⟩
  have rG {X Y : A → C} (g : X ⟶ Y) (a) : rank (G.map g a) = rank (g a) := (rank_map T.toFunctor _).trans (one_mul _)
  have retract (v) : ∃ (i : G.obj (E v) ⟶ fun _ => W K (Op L)) (r : _), i ≫ r = 𝟙 _ := by
    choose i r e using fun a => exists_retract (X := T.obj (E v a)) (Y := W K (Op L)) (by simpa [len_obj T.toFunctor] using le v a)
    exact ⟨i, r, funext e⟩
  clear_value G
  choose i r ir using retract
  obtain ⟨k₁, inj₁⟩ := ds; obtain ⟨k₂, inj₂⟩ := dt
  have is (l) : Function.Injective fun x : {x // (k₁ x, k₂ x) = l} => s x := fun x y e => by grind
  choose π eπ using fun l => Equiv.Perm.exists_extending_pair _ (fun x : {x // (k₁ x, k₂ x) = l} => t x) (is l) fun x y e => by grind
  obtain ⟨P, φ, iso, comm⟩ := means_of_perms (J := Option (Fin d × Fin d)) (η := η) (Fld.embeds_op j).over (hard.map j.toEmb) (by simpa) (·.elim 1 π)
    (·.elim (fun v => r v ≫ i v) fun l => Function.extend (fun x : {x // (k₁ x, k₂ x) = l} => s x) (fun x => r _ ≫ G.map (f x) ≫ i _) 0)
  have ir' (b v) : (P.Φ b).map (i v) ≫ (P.Φ b).map (r v) = 𝟙 _ := by rw [← Functor.map_comp, ir]; simp
  refine ⟨⟨P.D, fun b => G ⋙ P.Φ b, P.w, P.isOver, P.nonneg, P.sum_eq, P.disjoint, fun b _ _ g => (P.rank_eq ..).trans (by simp only [rG]),
    inferInstance, inferInstance⟩, fun v => (P.Φ true).map (i v) ≫ φ v ≫ (P.Φ false).map (r v), ?_⟩
  change err P.Φ s t (G.obj <| E ·) (G.map <| f ·) (fun v => (P.Φ true).map (i v) ≫ φ v ≫ (P.Φ false).map (r v)) ≤ _
  refine (add_le_add (b := 14 * η * Fintype.card V) (d := ∑ _ : Fin d × Fin d, 6 * η * Fintype.card V) ?_ ?_).trans_eq (by simp; ring)
  · have := comm none
    simp only [defect, Option.elim, Functor.map_comp, Equiv.Perm.one_apply] at this
    grw [sum_le_sum fun v _ => isoError_corner (ir' true v) (ir' false v) (φ v), sum_add_distrib, ← mul_sum]; linarith
  · rw [← Fintype.sum_fiberwise fun x => (k₁ x, k₂ x)]
    refine sum_le_sum fun l _ => le_trans (sum_le_sum_of_injOn _ (is l).injOn (subset_univ _) (fun x _ => ?_) fun _ _ _ => rank_nonneg _) (comm (some l))
    refine le_of_eq_of_le (congrArg rank ?_) (rank_comp_comp_le ((P.Φ true).map (i (s x))) _ ((P.Φ false).map (r (t x))))
    simp [defect, (is l).extend_apply _ _ x, eπ, reassoc_of% ir', ir']

end RamanujanBound.Pigeon
