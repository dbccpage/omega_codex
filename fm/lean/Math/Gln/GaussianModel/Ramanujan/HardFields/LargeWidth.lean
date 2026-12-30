import Gln.GaussianModel.Ramanujan.HardFields.Basic
import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Mixing.SignChanges
import Gln.GaussianModel.MaassForms.RichFields.SupermodularMaximisers

noncomputable section

namespace RamanujanBound.HardFields

open GaussianFoundations Lin.Sub Maass.HardSubspace₂.SeparatingFlags₂.Mixing
open Maass.HardSubspace₂ (Unimodular displacement unimodular_swap repeats)
open Maass.HardSubspace₂.Scales (mapExcess mapExcess_le_add_dist)
open Maass.HardSubspace₂.Copies (ofMatrix inside)
open scoped BigOperators

variable {L : Lin} [Ranked L] {α κ ι P : Type} [Fintype α] [Fintype κ] [Fintype ι] [Fintype P] [DecidableEq P]

def IsSplit (Z : L.Sub α) : Prop := ∀ c : α → ℤ, ∀ x ∈ Z, (fun a => c a • x a) ∈ Z

def unsplit (X : L.Sub α) (S : Set α) : ℝ := rk X - rk (X ⊓ summands S) - rk (X ⊓ summands Sᶜ)

def toggle (E : α → Bool) (Y : L.Sub (Bool × α)) := Y.reindex (Function.Involutive.toPerm (fun p => (p.1 ^^ E p.2, p.2)) fun _ => by simp)

omit [Ranked L] in
theorem mem_toggle {E} {Y : L.Sub (Bool × α)} {x} : x ∈ toggle E Y ↔ (fun p => x (p.1 ^^ E p.2, p.2)) ∈ Y := mem_reindex

@[simp] theorem rk_toggle (E) (Y : L.Sub (Bool × α)) : rk (toggle E Y) = rk Y := rk_reindex ..

theorem exists_median [Complete L] [DecidableEq α] (X : L.Sub (Bool × α)) : ∃ Y, (∀ E, toggle E Y = Y) ∧ dist X Y ≤ 𝔼 E, dist X (toggle E X) := by
  have mul E E' : toggle E (toggle E' X) = toggle (E' + E) X := by ext; simp only [mem_toggle, Bool.xor_assoc]; rfl
  have iso E (Y Y' : L.Sub (Bool × α)) : dist (toggle E Y) (toggle E Y') = dist Y Y' := by simp [toggle]
  let f Y := -𝔼 E, dist Y (toggle E X)
  have super : Maass.Supermodular (fun _ => True) f := ⟨⟨⊥, trivial⟩, by simp, by simp, fun {Y Y'} _ _ => by
    simp only [f, ← neg_add, neg_le_neg_iff, ← Finset.expect_add_distrib]; refine Finset.expect_le_expect fun E _ => ?_
    generalize toggle E X = V
    have := rk_sup_add_inf (Y ⊓ V) (Y' ⊓ V); rw [← inf_inf_distrib_right] at this
    simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂]
    linarith [rk_sup_add_inf Y Y', rk_mono (show Y ⊓ V ⊔ Y' ⊓ V ≤ (Y ⊔ Y') ⊓ V by order)],
    fun c => by simp only [f, true_and, Finset.expect_eq_sum_div_card]; exact isClosed_le (by fun_prop) (by fun_prop),
    0, fun _ _ => neg_nonpos.2 (by positivity)⟩
  have best := super.greatest
  have fixed E : toggle E (Maass.greatestMax (fun _ => True) f) = Maass.greatestMax (fun _ => True) f :=
    eq_of_le_of_rk_le (best.of_le trivial (neg_le_neg (Fintype.expect_equiv (.addRight E) _ _ fun E' => by simp [← mul, iso]).ge)).le_greatestMax (by simp)
  generalize Maass.greatestMax (fun _ => True) f = Y at *
  refine ⟨Y, fixed, ?_⟩
  simpa only [show ∀ E, dist Y (toggle E X) = dist X Y from fun E => by rw [← iso E _ Y, fixed, dist_comm], Fintype.expect_const] using
    neg_le_neg_iff.1 (best.le (Y := X) trivial)

theorem dist_toggle (X : L.Sub α) (E) : dist (X.right Bool) (toggle E (X.right Bool)) ≤ 4 * unsplit X {a | E a} := by
  have keep : (X ⊓ summands {a | E a} ⊔ X ⊓ summands {a | E a}ᶜ).right Bool ≤ X.right Bool ⊓ toggle E (X.right Bool) := fun x m => by
    choose u hu v hv e using fun b => mem_sup.1 (mem_right.1 m b)
    refine ⟨mem_right.2 fun b => e b ▸ add_mem (s := X) (hu b).1 (hv b).1, mem_toggle.2 (mem_right.2 fun b => ?_)⟩
    convert add_mem (s := X) (hu (!b)).1 (hv b).1 using 1; ext a
    have p b := mem_summands.1 (hu b).2 a; have q b := mem_summands.1 (hv b).2 a
    refine congr($(e _) a).symm.trans ?_; cases k : E a <;> simp [p, q, k]
  have := rk_sup_add_inf (X ⊓ summands {a | E a}) (X ⊓ summands {a | E a}ᶜ)
  rw [← inf_inf_distrib_left, ← summands_inter, Set.inter_compl_self, summands_empty, inf_bot_eq, rk_bot] at this
  have r := rk_mono keep
  simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, unsplit, rk_toggle, rk_right, Nat.card_eq_fintype_card, Fintype.card_bool] at r ⊢; push_cast at r ⊢; linarith

theorem exists_isSplit [Complete L] [DecidableEq α] (X : L.Sub α) : ∃ Z, IsSplit Z ∧ dist X Z ≤ 4 * 𝔼 E : α → Bool, unsplit X {a | E a} := by
  obtain ⟨Y, fixed, near⟩ := exists_median (X.right Bool)
  obtain ⟨Z, mem⟩ : ∃ Z : L.Sub α, ∀ {x}, x ∈ Z ↔ ∀ a, Pi.single a (x a) ∈ Y.map (.pull (true, ·)) :=
    ⟨inter fun a => (Y.map (.pull (true, ·))).comap (proj {a}), by simp only [mem_inter, Lin.Sub.mem_comap, proj_app, Set.indicator_singleton, implies_true]⟩
  refine ⟨Z, fun c x m => mem.2 fun a => ?_, le_trans (b := dist (X.right Bool) Y) (add_le_add ?_ ?_) ?_⟩
  · rw [Pi.single_smul]; exact zsmul_mem (mem.1 m a) (c a)
  · refine le_trans (excess_mono₃ (fun x m => by simpa using m) fun x m => mem.2 fun a => ?_) (excess_comap_le₄ (.of fun x p => if p.1 then 0 else x p.2) (X.right Bool) Y)
    rw [Lin.Sub.mem_comap, ← fixed (· = a), mem_toggle] at m
    exact ⟨_, m, by ext b; by_cases e : b = a <;> simp [e]⟩
  · refine le_trans (excess_mono₃ (fun x m => ?_) (map_le_iff.2 fun x m => by simpa using mem_right.1 m true)) (excess_map_le₃ (.pull (true, ·)) Y (X.right Bool))
    rw [← Finset.univ_sum_single x]; exact sum_mem fun a _ => mem.1 m a
  rw [Finset.mul_expect]; exact near.trans (Finset.expect_le_expect fun E _ => dist_toggle X E)

theorem slip_comp_le (g h : Mat α α) (X : L.Sub α) : mapExcess (g.comp h) X ≤ mapExcess g X + mapExcess h X := by
  rw [mapExcess, ← Lin.Sub.map_map, add_comm]; exact (excess_triangle₄ _ (X.map g) _).trans (add_le_add (excess_map_le₃ ..) le_rfl)

theorem slip_inside_eq_card_mul (g : Mat α α) (X : L.Sub α) : mapExcess (inside κ g) (X.right κ) = Fintype.card κ * mapExcess g X := by
  have : (X.right κ).map (inside κ g) = (X.map g).right κ := le_antisymm (map_le_iff.2 fun x m => mem_right.2 fun k => ⟨_, mem_right.1 m k, by simp⟩) fun x m => by
    choose y m e using mem_right.1 m; exact ⟨fun p => y p.1 p.2, mem_right.2 m, by ext; simp [e]⟩
  simp [mapExcess, this]

def power (f : α → P → ι) (m : Matrix ι ι ℤ) : Mat α α := ofMatrix (.of fun x y => ∏ p, m (f x p) (f y p))

theorem power_mul (f : α ≃ (P → ι)) (m m' : Matrix ι ι ℤ) : power f (m * m') = (power f m).comp (power f m') := Mat.ext fun v x => by
  simp only [power, ofMatrix, Mat.comp_app, Mat.of_app, Matrix.of_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib, ← f.sum_comp,
    Finset.smul_sum, Finset.sum_smul, mul_smul]
  exact Finset.sum_comm

def square (a b c d : ℤ) : Matrix Bool Bool ℤ := .of fun i j => cond i (cond j d c) (cond j b a)

variable (P) in
def shears (b : Bool) (c : ℤ) : Mat (P → Bool) (P → Bool) := power (Equiv.refl (P → Bool)) (cond b (square 1 c 0 1) (square 1 0 c 1))

omit [Fintype κ] in
variable (P κ) in
theorem unimodular_shears (b) : Unimodular (inside κ (shears P b 1)) := fun M _ => by
  have (c) (x : (P → Bool) → M) : (shears P b c).app ((shears P b (-c)).app x) = x := by
    rw [← Mat.comp_app, shears, shears, ← power_mul, show cond b _ _ * _ = (1 : Matrix Bool Bool ℤ) by
      ext i j; cases b <;> cases i <;> cases j <;> simp [square, Matrix.mul_apply]]
    simp only [power, ofMatrix, Mat.of_app, Matrix.of_apply, Matrix.one_apply, Fintype.prod_boole]; simp [← funext_iff]
  exact Function.bijective_iff_has_inverse.2 ⟨(inside κ (shears P b (-1))).app, fun x => by ext p; simpa [inside] using congr($(this (-1) fun a => x (p.1, a)) p.2),
    fun x => by simp [inside, this]⟩

theorem displacement_swap_le (X : L.Sub (P → Bool)) {Z} (h : IsSplit Z) :
    mapExcess (.pull Prod.swap) (X.right (P → Bool)) ≤ 10 * Fintype.card (P → Bool) * (dist X Z + ∑ b, mapExcess (shears P b 1) X) := by
  let f := (Equiv.arrowProdEquivProdArrow P (fun _ => Bool) fun _ => Bool).symm
  have ef x p : f x p = (x.1 p, x.2 p) := rfl
  let s m := mapExcess (power f m) (X.right (P → Bool))
  have mul {m m' a b} (h : s m ≤ a) (k : s m' ≤ b) : s (m * m') ≤ a + b := by simp only [s, power_mul]; exact (slip_comp_le ..).trans (add_le_add h k)
  have diag (A B : Matrix Bool Bool ℤ) : s (.of fun x y => if x.2 = y.2 then cond x.2 B A x.1 y.1 else 0) ≤ Fintype.card (P → Bool) * dist X Z := by
    suffices mapExcess (power f (.of fun x y => if x.2 = y.2 then cond x.2 B A x.1 y.1 else 0)) (Z.right _) = 0 from (mapExcess_le_add_dist _ _ (Z.right _)).trans_eq (by rw [this]; simp)
    refine excess_eq_zero₂.2 (map_le_iff.2 fun x m => mem_right.2 fun b => ?_)
    convert sum_mem (t := .univ) fun c _ => h (fun a => ∏ p, cond (a p) B A (b p) (c p)) _ (mem_right.1 m c) using 1
    ext a; simp [power, ef, Finset.prod_ite_zero, ← funext_iff, Fintype.sum_prod_type]
  have gate b : s (.of fun x y => if x.1 = y.1 then cond b (square 1 1 0 1) (square 1 0 1 1) x.2 y.2 else 0) ≤ Fintype.card (P → Bool) * mapExcess (shears P b 1) X := by
    rw [← slip_inside_eq_card_mul]; refine le_of_eq (congrArg (mapExcess · _) (Mat.ext fun v x => ?_))
    simp [power, shears, inside, ofMatrix, ef, Finset.prod_ite_zero, ← funext_iff, Fintype.sum_prod_type]
  have same {m m' a} (h : s m ≤ a) (e : m = m') : s m' ≤ a := e ▸ h
  have up := same (m' := 1 + .single (true, false) (false, true) 1)
    (mul (mul (mul (mul (diag (square 1 0 1 1) 1) (gate true)) (diag (square (-1) 0 1 (-1)) 1)) (gate true)) (diag (-1) 1)) (by decide +kernel)
  have down := same (m' := 1 - .single (false, true) (true, false) 1)
    (mul (mul (mul (mul (diag 1 (square 1 (-1) 0 1)) (gate false)) (diag 1 (square (-1) (-1) 0 (-1)))) (gate false)) (diag 1 (-1))) (by decide +kernel)
  have := same (m' := .of fun x y => if x.swap = y then 1 else 0) (mul (mul (mul (diag 1 (square (-1) 0 0 1)) up) down) up) (by decide +kernel)
  refine le_trans (le_of_eq (congrArg (mapExcess · _) (Mat.ext fun v x => ?_))) (this.trans ?_)
  · have (y : _ × _) : (∀ p, (f x p).swap = f y p) ↔ x.swap = y := (funext_iff (f := f x.swap)).symm.trans f.injective.eq_iff
    simp only [power, ofMatrix, Mat.of_app, Matrix.of_apply, Fintype.prod_boole, this]; simp
  have (b : Bool) : 0 ≤ Fintype.card (P → Bool) * mapExcess (shears P b 1) X := mul_nonneg (by simp) (exc_nonneg ..)
  rw [Fintype.sum_bool]; linarith [this true, this false]

theorem integrates_two_mul_slip (F : GaussianFoundations.Flag (L.Sub α)) {g : Mat α α} (h : Unimodular g) : Flag.Integrates (fun t => 2 * mapExcess g (F t)) (dist (F.map h.map) F) :=
  (Flag.integrates_dist _ _).congr (fun t => by rw [dist_eq_two_mul_excess, Flag.map_apply, (isEmb h).rk_eq, add_sub_cancel_right]; rfl) rfl

theorem exists_wide [Complete L] [Nonempty κ] {F : GaussianFoundations.Flag (L.Sub (P → Bool))} (s : F.LawSupportedIn (.Icc (-1) 1)) {ε : ℝ}
    (h : ∀ b, displacement F (unimodular_shears κ P b) ≤ ε) : ∃ S, displacement F unimodular_swap ^ 2 ≤ 160 * mixSet F S + 40 * ε := by
  obtain ⟨E, best⟩ := Finite.exists_max fun S => mixSet F S
  obtain ⟨n, pos, en⟩ : ∃ n > (0 : ℝ), Fintype.card (P → Bool) = n := ⟨_, by simp, rfl⟩
  have k : (0 : ℝ) < Fintype.card κ := by simp [Fintype.card_pos]
  have wide S : Flag.Integrates (fun t => unsplit (F t) S) (n * mixSet F S) :=
    ((F.integrates_mean.sub (F.integrates_meanOn (summands S))).sub (F.integrates_meanOn (summands Sᶜ))).congr (fun t => by
      simp only [unsplit, rk_summands, rk_top, ← S.ncard_add_ncard_compl, Nat.cast_add]; split <;> ring) (by rw [mixSet, en]; field_simp)
  have gate b : ∃ v ≤ n * ε / 2, Flag.Integrates (fun t => mapExcess (shears P b 1) (F t)) v := by
    refine ⟨_, ?_, ((integrates_two_mul_slip (F.map (repeats κ)) (unimodular_shears κ P b)).mul (2 * Fintype.card κ)⁻¹).congr (fun t => ?_) rfl⟩
    · grw [← h b, displacement_eq, d_comm, inv_mul_le_iff₀ (by positivity)]
      refine le_of_sq_le_sq ((Flag.dist_sq_le ..).trans_eq ?_) (mul_nonneg (by positivity) (div_nonneg (mul_nonneg pos.le (d_nonneg ..)) zero_le_two))
      simp only [mul_pow, div_pow, d_sq, rk_top, Nat.card_eq_fintype_card, Fintype.card_prod, Nat.cast_mul, en]; field_simp
    · rw [Flag.map_apply, repeats_eq, slip_inside_eq_card_mul]; field_simp
  choose v small gate using gate
  have := (integrates_two_mul_slip (F.map (repeats _)) unimodular_swap).le
    ((((Flag.Integrates.sum .univ fun E : (P → Bool) → Bool => wide {a | E a}).mul (4 / Fintype.card ((P → Bool) → Bool))).add (.sum .univ gate)).mul (20 * n)) fun t => by
      obtain ⟨Z, split, near⟩ := exists_isSplit (F t)
      grw [Flag.map_apply, repeats_eq, displacement_swap_le _ split, near, Fintype.expect_eq_sum_div_card, en]; exact le_of_eq (by ring)
  grw [small, best] at this
  refine ⟨E, ?_⟩
  grw [displacement_eq, d_comm, d_sq, Flag.d2_sq_le_dist ((s.map _).map _) (s.map _), this]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Nat.cast_mul, en, nsmul_eq_mul, Fintype.card_bool]
  exact le_of_eq (by field_simp; ring)

end RamanujanBound.HardFields
