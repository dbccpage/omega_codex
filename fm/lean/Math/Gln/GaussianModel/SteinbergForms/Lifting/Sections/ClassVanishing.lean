import Gln.GaussianModel.SteinbergForms.Lifting.Sections.GeneratedPartFunctor
import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.LargeCategory
import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.NarrowObjectRegular
import Gln.GaussianModel.SteinbergForms.Lifting.Toric.Main

noncomputable section

namespace SteinbergForms.Lifting.Spread
open CategoryTheory Limits RamanujanBound Degrees Finset Scheme Real

variable {n q W H : ℕ} [NeZero n] {Y : Scheme n} {large : W + n < H}

section
variable {C : Type*} [Category* C] [Abelian C] (N : (levels Y large).base.Mod C) {v w : Weight} {s : Y.B}

theorem mem_base (p q) (m : s ∈ Y.forms.hom v w) : s ∈ (levels Y large).base.hom ⟨v, p⟩ ⟨w, q⟩ := ((grid_generates Y large).sec_zero ..).ge m

abbrev extend : Y.forms.Mod C where
  obj w := ⨁ fun h : PLift _ => N.obj ⟨w, h.1⟩
  act _ _ s := biproduct.matrix fun _ _ => N.act _ _ s
  act_one _ := by ext ⟨_⟩ ⟨_⟩; simp
  act_add p q := by ext; simp [N.act_add (mem_base _ _ p) (mem_base _ _ q)]
  act_mul {_ v _ _ _} p q := by
    ext k i
    obtain rfl | ⟨d, rfl, -⟩ := Forms.hom_cases p; · simp [biproduct.lift_desc]
    have h : PLift (∀ k, v k ≤ W) := ⟨fun j => le_self_add.trans (k.1 j)⟩
    simp [biproduct.lift_desc, Fintype.sum_subsingleton _ h, N.act_mul (mem_base h.1 _ p) (mem_base _ _ q)]

def extendIso : N ≅ (extend N).comap _ (.id _) Subtype.val (((grid_generates Y large).sec_zero ..).le ·) :=
  Mod.isoMk (fun w => ⟨biproduct.lift fun _ => 𝟙 _, biproduct.π (fun h : PLift _ => N.obj ⟨w, h.1⟩) ⟨w.2⟩, by simp, by ext ⟨_⟩; simp⟩)
    fun {w _ _} _ => by ext; simp [biproduct.lift_desc, Fintype.sum_subsingleton _ (PLift.up w.2)]

theorem homology_of_eq [SemiLength C] (N : Y.forms.Mod C) {a b : ℕ → Weight} (x : Fin n → Y.B) (h : ∀ j ≤ n, a j = b j) : N.homology a x = N.homology b x :=
  congrArg (fun c : Finset (Fin n) → Weight => ∑ I, len (N.obj (c I)) - 2 * rank (biproduct.matrix fun I K =>
    ∑ i ∈ K, if K.erase i = I then (-1 : ℤ) ^ #(K.filter (· < i)) • N.act (c I) (c K) (x i) else 0))
      (funext fun I : Finset (Fin n) => h #I (by simpa using I.card_le_univ))

end

theorem isNet_coord {c : ℕ → Weight} (k) (h : ∀ j < n, c j + weight (Pi.single k 1) = c (j + 1)) : (grid Y).IsNet 1 c (Y.nets.x k) := by
  refine ⟨⟨fun i l => Forms.mem_hom (A := Y.forms) (Y.nets.x_mem k i) (h _ l), fun _ _ => Y.nets.x_comm ..⟩, fun i =>
    ⟨Pi.single (i k) (Y.nets.x k.rev (i k.rev)), ?_, fun _ _ => (Y.nets.x_comm ..).symm, fun l j lt => ?_⟩⟩
  · rw [Grid.pure_two]; fin_cases k <;> simp [Pi.single_apply]; exact Y.mono_comm ..
  rw [Pi.single_apply]; split
  · refine Forms.mem_hom (A := Y.forms) (Y.nets.x_mem ..) ?_
    rw [← h j lt, add_assoc, ← map_add]; congr 2; clear * -; revert k; decide
  · exact zero_mem _

universe u v

theorem exists_null (n q : ℕ) [NeZero n] [NeZero q] : ∃ W ≥ 2 * n, ∀ {H} {large : W + n < H} {Y : Scheme n} (γ : Y.Cut q) {D : Type u} [Category.{v} D]
    [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D] [Linear ℚ D]
    {S : Sector D _} (E : S.Obj (levels Y large)) {f : _ → ℝ}, (∀ p, (cut large γ).On p E) → (∀ a, S.σ.proj 0 (E.obj (colour a)) = f a.1) →
      ∀ a : Fin n × Fin n, beta n q (fun b => f (![a.1.1, a.2.1] + b)) = 0 := by
  obtain ⟨W, zero⟩ := beta_eq_zero n q
  refine ⟨W + 2 * n, by simp, fun {H large Y} γ D _ _ _ _ _ _ _ _ S E f on eq a => ?_⟩
  have lt (a : Fin n × Fin n) k : ![a.1.1, a.2.1] k < n := by fin_cases k <;> simp
  have la := lt a; generalize ![a.1.1, a.2.1] = a at *
  let c (b : Fin n × Fin n) := colour (W := W + 2 * n) ⟨a + ![b.1.1, b.2.1], Nets.mem_window.2 fun k => by dsimp; linarith [la k, lt b k]⟩
  have key θ (w : E.Within (θ + 1 / 100) (θ + 31 / 10 - 1 / 100)) : ∑ b, Toric.dual b (Toric.β n q) * S.σ.proj (θ + π / 2) (E.obj (c b)) = 0 := by
    obtain ⟨C, N, same⟩ := exists_small (E.inHeart w)
    rw [← one_smul ℝ (E.inHeart w).ranks] at same
    let M := (extend N).comap Y.forms.degrees (.id _) (weight a + ·) fun m => by
      obtain rfl | ⟨_, rfl, h⟩ := Forms.hom_cases m; exacts [zero_mem _, Forms.mem_hom h]
    refine .trans ?_ ((Toric.beta_eq ..).symm.trans (zero γ M (fun v l k => ?_) fun p v d s m => ?_))
    · refine sum_congr rfl fun b _ => congrArg _ ((one_mul _).symm.trans ((Mod.len_of_ranks same (c b)).symm.trans ?_))
      exact (len_congr ((Mod.eval _ _ (c b)).mapIso (extendIso N))).trans (congrArg (len <| (extend N).obj ·) (map_add ..))
    · let g j : Colour (W + 2 * n) := ⟨weight a + (v + weight (Pi.single k (min j n))), fun i => by
        have : (Pi.single k (min j n) : Fin 2 → ℕ) i ≤ n := by by_cases i = k <;> simp [*]
        simp only [Pi.add_apply, weight_apply]; grw [l i]; norm_cast; linarith [la i]⟩
      have net := (grid_generates Y large).isNet (γ := g) (isNet_coord k fun j l => by simp [g, l.le, l, Pi.single_add, add_assoc]) (by omega)
      have := Mod.abs_homology_sub_le ⟨net.mem, net.comm⟩ (extendIso N).hom
      simp only [isoError_of_isIso, sum_const_zero, abs_nonpos_iff, sub_eq_zero] at this
      rw [Mod.homology_of_ranks same ⟨net.mem, net.comm⟩, E.regular w net, mul_zero] at this
      exact (homology_of_eq (extend N) (a := fun j => weight a + (v + weight (Pi.single k j))) (b := (g ·)) _ fun j l => by simp [g, l]).trans this.symm
    · refine biproduct.hom_ext _ _ fun j => biproduct.hom_ext' _ _ fun i => ?_
      have e := add_assoc (weight a) v d
      refine ((_ ≫= biproduct.matrix_π ..).trans (biproduct.ι_desc ..)).trans (.trans ?_ ((_ ≫= zero_comp).trans comp_zero).symm)
      exact Mod.act_of_ranks same (mem_base i.1 j.1 (Forms.mem_hom ((γ.isIdeal p 1).le _ m) e)) (ObjectProperty.hom_ext _ (on p ⟨d, e, m⟩))
  obtain ⟨θ, h⟩ := E.narrow
  have rot X : sin (1 / 50) * S.σ.proj 0 X = sin (θ - 61 / 20 + 1 / 50 + π / 2) * S.σ.proj (θ - 61 / 20 + π / 2) X -
      sin (θ - 61 / 20 + π / 2) * S.σ.proj (θ - 61 / 20 + 1 / 50 + π / 2) X := by
    nth_rw 1 [show 1 / 50 = θ - 61 / 20 + 1 / 50 + π / 2 - (θ - 61 / 20 + π / 2) by ring]
    simp only [Stability.proj, sin_sub, cos_zero, sin_zero]; ring
  refine (mul_eq_zero_iff_left (sin_pos_of_pos_of_le_one (x := 1 / 50) (by norm_num) (by norm_num)).ne').1 ?_
  simp only [Toric.beta_eq, show ∀ b : Fin n × Fin n, f (a + ![b.1.1, b.2.1]) = S.σ.proj 0 (E.obj (c b)) from fun _ => (eq ⟨_, _⟩).symm, mul_sum,
    mul_left_comm (sin _), rot]
  simp only [mul_sub, sum_sub_distrib, mul_left_comm _ (sin _), ← mul_sum]
  rw [key (θ - 61 / 20) ⟨fun γ => (h γ).2.mono, fun γ => (h γ).1.mono⟩, key (θ - 61 / 20 + 1 / 50) ⟨fun γ => (h γ).2.mono, fun γ => (h γ).1.mono⟩]; simp

end SteinbergForms.Lifting.Spread
