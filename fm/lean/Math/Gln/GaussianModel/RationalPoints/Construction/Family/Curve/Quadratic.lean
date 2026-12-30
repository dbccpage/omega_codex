import Gln.GaussianModel.RationalPoints.Construction.Family.Curve.DegreeRules
import Gln.GaussianModel.RationalPoints.Construction.Family.Curve.Surface
import Gln.GaussianModel.RationalPoints.Construction.QuadraticForms.IntegerForms

noncomputable section
namespace GaussianFoundations.Points.Construction
open Filter Topology Lin.Sub Finset
open scoped ENNReal
variable {k : Type} [Field k] [Ground k]

namespace Curve
attribute [-simp] Finsupp.single_mul

def rows (c : Bool → ℕ → M k) (b : Bool) (i : ℕ) (s : M k) : M k × M k := bif b then (c b i, s) else (s, c b i)
def diagonals (c : Bool → ℕ → M k) (b : Bool) (i : ℕ) (s : M k) : M k × M k := (s, bif b then -s + c b i else s + c b i)

variable (k) in
def box (n : ℕ) (b : Fin (Module.finrank k (Sec (.single (0 : M k) (2 * n)))) × Fin (Module.finrank k (Sec (.single (0 : M k) (2 * n)))))
    (u : M k × M k) : k := secBasis (.single 0 (2 * n)) b.1 u.1 * secBasis (.single 0 (2 * n)) b.2 u.2

variable {n : ℕ} {c : Bool → ℕ → M k}

private theorem finrank_box (pos : 0 < n) : Module.finrank k (Sec (.single (0 : M k) (2 * n))) = 2 * n := by
  have := (isSystem_sec (.single (0 : M k) (2 * n))).finrank_eq (by simpa)
  rw [Finsupp.degree_single] at this; omega

theorem net_rows (pos : 0 < n) (i : ∀ b, (c b).Injective) : Net (box k n) 1 (2 * n) (rows c) where
  pos := one_pos
  card := by rw [Nat.card_prod, Nat.card_fin, finrank_box pos]; ring
  system b i := ⟨_, by simpa using isSystem_sec (.single (0 : M k) (2 * n)), fun j => by
    cases b
    · simpa only [box, mul_comm (secBasis _ j.1 _)] using! Submodule.smul_mem _ (secBasis _ j.2 (c false i)) (secBasis_mem _ j.1)
    · exact Submodule.smul_mem _ (secBasis _ j.1 (c true i)) (secBasis_mem _ j.2)⟩
  disjoint {b _ _ _ _} e := i b (by cases b <;> simp_all [rows])
  meet b i j := ⟨{c (!b) j}, by cases b <;> simp [rows]⟩

theorem net_diagonals (pos : 0 < n) (i : ∀ b, (c b).Injective) : Net (box k n) 4 (1 * n) (diagonals c) where
  pos := by simp
  card := by rw [Nat.card_prod, Nat.card_fin, finrank_box pos]; ring
  system b i := by
    have s := isSystem_sec (.single (0 : M k) (2 * n))
    rw [Finsupp.degree_single] at s
    rw [show ((4 : ℕ) : ℤ) * (1 * n : ℕ) = 2 * n + 2 * n by omega]
    cases b
    · exact (s.exists_mul_le (s.add (c false i))).imp fun _ h => ⟨h.1, fun j => h.2 (Submodule.mul_mem_mul (secBasis_mem _ j.1) ⟨_, secBasis_mem _ j.2, rfl⟩)⟩
    · exact (s.exists_mul_le (s.add (c true i)).neg).imp fun _ h =>
        ⟨h.1, fun j => h.2 (Submodule.mul_mem_mul (secBasis_mem _ j.1) ⟨_, ⟨_, secBasis_mem _ j.2, rfl⟩, rfl⟩)⟩
  disjoint {b _ _ _ _} e := i b (by obtain ⟨rfl, e⟩ := Prod.mk.inj e; cases b <;> simpa using e)
  meet b i j := by
    obtain ⟨u, e⟩ := zsmul_surjective (a := 2) (by simp) (bif b then c b i - c (!b) j else c (!b) j - c b i)
    have f := Set.finite_of_ncard_ne_zero (ncard_two_torsion (k := k) ▸ four_ne_zero)
    refine ⟨f.toFinset.map (addLeftEmbedding u), by rw [card_map, ← Set.ncard_eq_toFinset_card _ f, ncard_two_torsion], fun s m => ⟨s, ?_⟩⟩
    obtain ⟨z, h, rfl⟩ := Finset.mem_map.1 m
    have h : 2 • z = 0 := f.mem_toFinset.1 h
    cases b <;> simp only [diagonals, Prod.mk.injEq, true_and, Bool.not_false, Bool.not_true, Bool.cond_true, Bool.cond_false, addLeftEmbedding_apply] at e ⊢
    exacts [by linear_combination (norm := abel) e + h, by linear_combination (norm := abel) -e - h]

theorem box_eq_zero {ι V : Type} [Finite ι] [AddCommGroup V] [Module k V] (g : M k → ℕ → M k) (i : ∀ s, (g s).Injective) :
    ∀ᶠ J in atTop, ∀ x : _ × ι → V, (∀ j < J, ∀ s, act (evalAt ι (box k n) (s, g s j)) x = 0) → x = 0 := by
  filter_upwards [eventually_gt_atTop (2 * n)] with J l x z
  have b := isBasis_sec (.single (0 : M k) (2 * n))
  suffices (fun p : _ × _ × _ => x ((p.1, p.2.1), p.2.2)) = 0 from funext fun p => congrFun this (p.1.1, p.1.2, p.2)
  refine eq_zero_of_evalAt b.indep fun s => eq_zero_of_evalAt b.indep <|
    (b.system.determined (S := (range J).map ⟨_, i s⟩) (by simp; omega)).evalAt (mem_span_self _) fun u m => ?_
  obtain ⟨j, o, rfl⟩ := Finset.mem_map.1 m
  rw [← z j (mem_range.1 o) s]; simp [act_evalAt, box, Fintype.sum_prod_type_right, smul_sum, smul_smul, mul_comm]

variable [Uncountable k]

theorem exists_character (c : ℕ → M k) : ∃ (χ : M k →+ ℚ) (δ : M k), χ δ = 1 ∧ ∀ i, χ (c i) = 0 := by
  let A := Submodule.span ℤ (.range c)
  obtain ⟨δ, h⟩ := (eventually_countable_forall.2 fun n : {n : ℤ // n ≠ 0} =>
    (Morphism.general (by fun_prop) (zsmul_surjective n.2)).eventually (general_notMem (S := (A : Set (M k))) (Set.countable_coe_iff.1
      (inferInstanceAs (Countable A))))).exists
  obtain ⟨χ, e⟩ := (Module.Baer.of_divisible ℚ).extension_property_addMonoidHom (A.mkQ.toAddMonoidHom.comp (zmultiplesHom _ δ))
    ((injective_iff_map_eq_zero _).2 fun n z => by_contra fun o => h ⟨n, o⟩ ((Submodule.Quotient.mk_eq_zero A).1 z)) (Int.castAddHom ℚ)
  exact ⟨χ.comp A.mkQ.toAddMonoidHom, δ, by simpa using DFunLike.congr_fun e 1, fun i => by
    simp [(Submodule.Quotient.mk_eq_zero A).2 (Submodule.subset_span ⟨i, rfl⟩)]⟩

end Curve

namespace Fam
open Curve
variable [Uncountable k] {ι J : Type} [Finite ι] [Finite J] {L : Lin} [Module k L.M] [Linear k L] [Ranked L] [Complete L] {t : J → ℤ}
  {Y : (Fam (J → M k) L).Sub ι}

private theorem uniform {h D} (lt : h < defect (fun u => shift t u Y) D) : ∀ᶠ G in (atTop : Filter (Finset (M k))), ∀ᶠ ℓ : ℕ in atTop,
    ∀ {d} {w : Fin d → M k → k} {a S} (v z u), IsBasis w a → (∀ g ∈ G, g + u ∈ S) → ℓ ≤ a → a + ℓ ≤ S.card →
      rk (cut w S fun s => shift t s (shift v z Y)) ≤ a * rk Y - h := by
  obtain ⟨G₀, ℓ₀, -, bound⟩ := (tame t Y).exists_uniform lt
  refine (eventually_ge_atTop G₀).mono fun G sub => (eventually_ge_atTop ℓ₀).mono fun ℓ le d w a S v z u b m _ _ => ?_
  have := bound (S := S.map (Equiv.subRight u).toEmbedding) (b.add u) (fun g o => by simpa using m g (sub o)) (by simp) (by omega) (by rw [card_map]; omega)
  rw [genericRank_shift, ← (shift t u).rk_eq, ← (shift v z).rk_eq, map_cut, map_cut, cut, inf_map] at this
  refine le_of_eq_of_le (congrArg rk (inf_congr rfl fun s _ => ?_)) this
  simp only [Function.comp, Equiv.coe_toEmbedding, Equiv.subRight_apply, shift_comp, evalAt_comp (· + u), sub_add_cancel]
  rw [pull_shift (t := t) (t' := t) Y (move_surjective v z) _ fun _ _ => funext fun _ => add_right_comm ..]; simp

private def Crosses (c : ℕ → M k) (C C' : Bool → ℕ → M k → M k × M k) : Prop := ∀ b i, ∃ (u : M k) (g : ℕ → M k), g.Injective ∧ (∀ j l, c j + u ≠ g l) ∧
  ∀ j, ∀ s ∈ ({c j + u, g j} : Set _), (∃ b' s', C' b i s = C b' j s') ∧ ∀ l s', C' b i s ≠ C' (!b) l s'

private theorem compare {F : M k × M k → (Fam (J → M k) L).Sub ι} (r : ∀ u, rk (F u) = rk Y) (d d' : Bool → J → ℤ) {m m' p p' : ℕ} (pos : 0 < p) (pos' : 0 < p')
    (deg : m' * p' = 2 * p) (nets : ∀ c : ℕ → M k, c.Injective → ∃ C C', Crosses c C C' ∧ (∀ n > 0, Net (box k n) m (p * n) C ∧ Net (box k n) m' (p' * n) C') ∧
      (∀ b i, ∃ v z, ∀ s, F (C b i s) = shift (d b) s (shift v z Y)) ∧ (∀ b i, ∃ v z, ∀ s, F (C' b i s) = shift (d' b) s (shift v z Y)) ∧
      ∀ i s, (C' false i s).1 = s) :
    p' * (height (d' false) Y + height (d' true) Y) ≤ p * (height (d false) Y + height (d true) Y) := by
  by_cases! fin : ∃ b, height (d b) Y = ⊤
  · rcases fin with ⟨_ | _, e⟩ <;> simp [e, pos.ne']
  let H b := (height (d b) Y).toReal
  have hH b : height (d b) Y = .ofReal (H b) := (ENNReal.ofReal_toReal (fin b)).symm
  have key {h : Bool → ℝ} {D} (lt : ∀ b, h b < defect (fun u => shift (d' b) u Y) D) : p' * (h false + h true) ≤ p * (H false + H true) := by
    obtain ⟨G, a⟩ := (eventually_all.2 fun b => uniform (lt b)).exists
    obtain ⟨c, inj, on⟩ : ∃ c : ℕ → M k, c.Injective ∧ ∀ g ∈ G, ∃ i, c i = g := by
      let e := Infinite.natEmbedding (M k)
      obtain ⟨_⟩ := Set.countable_infinite_iff_nonempty_denumerable.1
        ⟨G.countable_toSet.union (Set.countable_range e), (Set.infinite_range_of_injective e.injective).mono Set.subset_union_right⟩
      let f := Denumerable.eqv ↥(↑G ∪ Set.range e)
      exact ⟨fun i => f.symm i, Subtype.val_injective.comp f.symm.injective, fun g m => ⟨f ⟨g, .inl m⟩, by simp⟩⟩
    choose! idx on using on
    obtain ⟨ℓ, bound, big, one⟩ := ((eventually_all.2 a).and ((G.eventually_all.2 fun g _ => eventually_gt_atTop (idx g)).and (eventually_gt_atTop 0))).exists
    obtain ⟨C, C', cross, net, e, e', fst⟩ := nets c inj
    have t b i : Tame .univ fun s => F (C b i s) := by obtain ⟨v, z, e⟩ := e b i; simpa only [e] using tame _ _
    by_contra! lt
    obtain ⟨n, large, o⟩ := (((tendsto_natCast_atTop_atTop.atTop_mul_const (sub_pos.2 lt)).eventually_gt_atTop
      (ℓ * (H false + H true + h false + h true) + 4 * Nat.card ι)).and (eventually_gt_atTop ℓ)).exists
    obtain ⟨N, N'⟩ := net n (by omega)
    have lo := N.le_rk t r (H := H) (J := p * n + ℓ) (by simp [H]) (fun b i => by
      obtain ⟨v, z, e⟩ := e b i; simpa only [e, ← hH] using! height_shift v z) (Nat.mul_pos pos (by omega)) (by omega)
    have hi := N'.rk_le r (H := h) (ℓ := ℓ) (N := onCurves (box k n) C F false (p * n + ℓ) ⊓ onCurves (box k n) C F true (p * n + ℓ))
      (o.trans_le (Nat.le_mul_of_pos_left _ pos'))
      ((box_eq_zero (fun s i => (C' false i s).2) fun s _ _ e => N'.disjoint (Prod.ext (by simp only [fst]) e)).mono fun J h x z =>
        h x fun j l s => (Prod.ext (fst j s) rfl : C' false j s = (s, (C' false j s).2)) ▸ z j l s) fun b i => by
        obtain ⟨u, g, inj', ne, good⟩ := cross b i
        obtain ⟨v, z, e⟩ := e' b i
        have w : m' * (p' * n) = 2 * (p * n) := by rw [← mul_assoc, deg, mul_assoc]
        refine ⟨((range (p * n + ℓ)).disjSum (range (p * n + ℓ))).map ⟨_, ((add_left_injective u).comp inj).sumElim inj' ne⟩, by simp; omega, fun s m => ?_,
          fun {_ w' a} base l l' => ?_⟩
        · obtain ⟨j, l, m⟩ : ∃ j < p * n + ℓ, s ∈ ({c j + u, g j} : Set _) := by
            obtain ⟨j | j, l, rfl⟩ := Finset.mem_map.1 m <;> exact ⟨j, by simpa using l, by simp⟩
          obtain ⟨⟨b', s', e⟩, off⟩ := good j s m
          exact ⟨fun x m => e ▸ N.mem t (by cases b'; exacts [m.1, m.2]) l s', off⟩
        · simp only [e]
          exact bound b v z u base (fun g m => Finset.mem_map.2 ⟨.inl (idx g), by simpa using (big g m).trans_le le_add_self, by simp [on g m]⟩) l
            (by zify at w; push_cast at l'; simp; omega)
    push_cast at lo hi; linarith
  refine le_of_tendsto (ENNReal.Tendsto.const_mul ((tendsto_height _ Y).add (tendsto_height _ Y)) (by simp)) ((eventually_gt_atTop 0).mono fun a z => ?_)
  rw [hH, hH, ← ENNReal.ofReal_add (sub_nonneg.2 (count_le _ _ z)) (sub_nonneg.2 (count_le _ _ z)), ← ENNReal.ofReal_add (p := H _) (by simp [H]) (by simp [H])]
  simp only [← nsmul_eq_mul p, ← nsmul_eq_mul p', ← ENNReal.ofReal_nsmul, ← defect_single]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε z => ?_)
  obtain ⟨δ, z, l⟩ := exists_pos_mul_lt z (2 * p')
  have := key (D := .single 0 a) fun b => sub_lt_self _ z
  simp only [nsmul_eq_mul]; linarith

variable (t Y) in
theorem height_parallelogram (v : J → ℤ) : height (t + v) Y + height (t - v) Y = 2 * height t Y + 2 * height v Y := by
  let F (u : M k × M k) := shift t u.1 (shift v u.2 Y)
  have r u : rk (F u) = rk Y := by simp [F]
  have row c b i : ∃ o z, ∀ s, F (rows c b i s) = shift (bif b then v else t) s (shift o z Y) := ⟨bif b then t else v, c b i, fun s => by
    cases b; exacts [rfl, pull_shift Y _ _ (fun _ _ => funext fun _ => add_right_comm ..) s]⟩
  have diag c b i : ∃ o z, ∀ s, F (diagonals c b i s) = shift (bif b then t - v else t + v) s (shift o z Y) := ⟨v, c b i, fun s => by
    simp only [F, pull_pull]; congr 4; ext p j; cases b <;> simp [diagonals, move] <;> module⟩
  refine le_antisymm ?_ ?_
  · simpa [mul_add] using compare r (bif · then v else t) (bif · then t - v else t + v) (m := 1) (m' := 4) two_pos one_pos rfl fun c inj => by
      obtain ⟨χ, δ, one, zero⟩ := exists_character c
      let d (b : Bool) i := c i + bif b then δ + δ else δ
      refine ⟨rows fun _ => c, diagonals d, fun b i => ⟨0, fun j => bif b then d b i - c j else c j - d b i, ?_⟩,
        fun n p => ⟨net_rows p fun _ => inj, net_diagonals p fun _ => (add_left_injective _).comp inj⟩, row _, diag _, fun _ _ => rfl⟩
      cases b <;> simp [rows, diagonals, Function.Injective, inj.eq_iff] <;>
        repeat' first | apply And.intro | (refine ne_of_apply_ne χ ?_; norm_num [d, one, zero]) | intro
  · simpa [mul_add] using compare r (bif · then t - v else t + v) (bif · then v else t) (m := 4) (m' := 1) one_pos two_pos rfl fun c inj => by
      obtain ⟨χ, δ, one, zero⟩ := exists_character c
      let d (b : Bool) i := c i + bif b then δ + δ else δ
      refine ⟨diagonals fun _ => c, rows d, fun b i => ⟨bif b then d b i else -d b i, fun j => bif b then -d b i + c j else d b i - c j, ?_⟩,
        fun n p => ⟨net_diagonals p fun _ => inj, net_rows p fun _ => (add_left_injective _).comp inj⟩, diag _, row _, fun _ _ => rfl⟩
      cases b <;> simp [rows, diagonals, Function.Injective, inj.eq_iff] <;>
        repeat' first | apply And.intro | (refine ne_of_apply_ne χ ?_; norm_num [d, one, zero]) | exact .inl (add_comm ..) | intro

theorem height_neg : height (-t) Y = height t Y := by
  have a := height_parallelogram 0 Y t
  have b := height_parallelogram 0 Y (-t)
  simp at a b; rw [add_comm, a] at b; exact ((ENNReal.mul_right_inj two_ne_zero (by simp)).1 b).symm

variable (Y) in
def finiteAlong : AddSubgroup (J → ℤ) where
  carrier := {t | height t Y ≠ ⊤}
  zero_mem' := by simp
  add_mem' {t v} (a : height t Y ≠ ⊤) (b : height v Y ≠ ⊤) := ne_top_of_le_ne_top (by finiteness) (le_self_add.trans (height_parallelogram t Y v).le)
  neg_mem' := by simp [height_neg]

private theorem mem_intForms : (fun t : finiteAlong Y => Fam.deg t.1 Y) ∈ intForms _ := fun t v => by
  have := congrArg ENNReal.toReal (height_parallelogram t.1 Y v)
  rw [ENNReal.toReal_add (add_mem t.2 v.2) (sub_mem t.2 v.2), ← mul_add, ENNReal.toReal_mul, ENNReal.toReal_add t.2 v.2] at this
  simp [Fam.deg] at this ⊢; linarith

theorem fin_of_basis [DecidableEq J] (h : ∀ j, Fam.Fin (Pi.single j 1) Y) (t : J → ℤ) : Fam.Fin t Y :=
  have := Fintype.ofFinite J
  pi_eq_sum_univ' t ▸ (finiteAlong Y).sum_mem fun j _ => (finiteAlong Y).zsmul_mem (h j) _

theorem deg_mem_intForms (h : ∀ t, Fam.Fin t Y) : (Fam.deg · Y) ∈ intForms (J → ℤ) := fun t v => mem_intForms (Y := Y) ⟨t, h t⟩ ⟨v, h v⟩

end Fam
end GaussianFoundations.Points.Construction
