import Gln.GaussianModel.SteinbergForms.Leaf.Lists.GeneralHyperplanes

noncomputable section

namespace SteinbergForms.Leaf

open Finset Matrix Grids
open SteinbergRankThree.Datum (ℓ)
open Roots (log)
open scoped NNReal MatrixGroups

variable {m : ℕ}

namespace Grids

def colours (p : patterns m) (k : Option (Fin 2)) : Finset (Colour m) := {i | p.1 i = k}

theorem card_side (k : Option (Fin 2)) : #{i : Colour m | i.map Prod.fst = k} = k.elim 1 fun _ => m := by
  rw [card_filter, Fintype.sum_option, Fintype.sum_prod_type_right]; cases k <;> simp

theorem card_colours (p : patterns m) (k) : #(colours p k) = k.elim 1 fun _ => m := by
  obtain ⟨q, -, e⟩ := mem_image.1 p.2
  exact (card_equiv q (by simp [colours, ← e])).trans (card_side k)

def last (p : patterns m) : Colour m := (card_eq_one.1 (card_colours p none)).choose

theorem eq_last {p : patterns m} {i} : p.1 i = none ↔ i = last p := by
  rw [← mem_singleton (b := i), last, ← (card_eq_one.1 (card_colours p none)).choose_spec]; simp [colours]

@[simp] theorem apply_last (p : patterns m) : p.1 (last p) = none := eq_last.2 rfl

theorem mem_patterns {p : Colour m → Option (Fin 2)} (h : ∀ k, #{i | p i = k} ≤ k.elim 1 fun _ => m) : p ∈ patterns m := by
  have e (k) : {i // p i = k} ↪ {i : Colour m // i.map Prod.fst = k} :=
    (Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_subtype, card_side] using h k)).some
  let f := (Equiv.sigmaFiberEquiv p).symm.toEmbedding.trans ((Function.Embedding.sigmaMap (.refl _) e).trans (Equiv.sigmaFiberEquiv _).toEmbedding)
  exact mem_image.2 ⟨f.equivOfFiniteSelfEmbedding, mem_univ _, funext fun i => (e _ ⟨i, rfl⟩).2⟩

instance : Nonempty (patterns m) := (univ_nonempty.image _).to_subtype

end Grids

variable [SteinbergRankThree.Datum] {v : Vertex m} {V : Finset Rim} {z : Pt (m + 1)} {r : ℝ≥0} {d : Side → ℝ} {t : ℝ}

theorem Grids.of_planes {α : Type} {x : α → Tilted} (le : ∀ a, ‖x a‖₊ ≤ 1) (far : Pairwise fun a b => ‖x a - x b‖₊ = 1) (o : log z.base ≠ 0) {s : Finset α}
    (c : #s = m) (l : r < 1) {k} (h : ∀ a ∈ s, ‖z.form k (v.plane k (x a))‖₊ / v.metric k z ≤ r) : ‖z.form k (v.row k 0)‖₊ = v.metric k z ∧
      (∀ i : Fin m, ‖z.form k (v.row k i.succ - sym s (fun a => teich (x a)) i • v.row k 0)‖₊ ≤ r * v.metric k z) ∧
      ∀ a, ‖z.form k (v.plane k (x a))‖₊ / v.metric k z < 1 → a ∈ s := by
  have p := metric_pos v o k
  have F : Pairwise fun a b => (z.side k).leg (teich (x a) - teich (x b)) = 1 := fun a b n => leg_teich_sub (Shtuka.side_ne o k) (le b) (far n)
  replace l := mul_lt_of_lt_one_left p l
  simp only [div_le_iff₀ p, div_lt_one p, nnnorm_form, plane_dot, sub_dotProduct, smul_dotProduct, smul_eq_mul] at h ⊢
  replace h := sym_near _ (by simpa using le) F c h
  have e := (row_le v o k 0).eq_of_not_lt fun n => (metric_eq v o k).not_gt <| (Finset.sup_lt_iff p).2 fun i _ => (nnnorm_form ..).trans_lt <| i.cases n fun i => by
    simpa using Valuation.map_add_lt _ ((h i).trans_lt l) (((map_mul ..).trans_le (mul_le_of_le_one_left'
      (leg_constant (sym_mem (s := s) (fun a => teich_mem (le a)) i) (Shtuka.side_ne o k)))).trans_lt n)
  refine ⟨e, h, fun a q => by_contra fun n => (Valuation.map_sub_lt _ q ((prod_near (t := (v.row k · ⬝ᵥ z.vector k)) _ c h (y := teich (x a)) (by simpa using le a)).trans_lt l)).ne ?_⟩
  rw [sub_sub_cancel, map_mul, e, map_prod, prod_eq_one fun b i => F (ne_of_mem_of_not_mem i n).symm, one_mul]

@[simp] theorem Rim.size_pos (c : Rim) (y) : 0 < c.size y := lt_max_of_lt_right (negPower_pos _)

@[simp] theorem inl_mem_sides (k) : .inl k ∈ sides V := by simp [sides]
@[simp] theorem inr_mem_sides {c} : .inr c ∈ sides V ↔ c ∈ V := by simp [sides]

namespace Grid
variable (X : Grid v V)

theorem dist_smul (o : log z.base ≠ 0) (γ : SL(m + 1, ℚ_[ℓ])) (k a) : X.dist k a (γ • z) = X.dist k a z := by cases k <;> simp [dist, metric_smul v o]

theorem size_smul (o : log z.base ≠ 0) (γ : SL(m + 1, ℚ_[ℓ])) : X.size d (γ • z) = X.size d z := by simp only [size, X.dist_smul o]

@[simp] theorem smul_mem_tubes (γ : SL(m + 1, ℚ_[ℓ])) : γ • z ∈ X.tubes d t ↔ z ∈ X.tubes d t := by simp +contextual [tubes, size_smul]

theorem dist_le_one (o : log z.base ≠ 0) : ∀ k ∈ sides V, ∀ a, X.dist k a z ≤ 1
  | .inl k, _, a => div_le_one_of_le₀ (by
      rw [nnnorm_form, plane_dot]; exact Valuation.map_sum_le _ fun i _ => by
        simpa using mul_le_of_le_one_of_le (pow_le_one' (X.root_le k a) _) (row_le v o k i)) zero_le
  | .inr c, h, a => div_le_one_of_le₀ (by
      rw [← sub_sub_sub_cancel_right _ _ c.centre]; exact nn_sub_le le_sup_left (le_sup_of_le_right (X.spot_le c (by simpa using h) a))) zero_le

theorem size_eq_of_spot {c a y} (h : c ∈ V) (l : ‖y - X.spot c a‖₊ < c.size y) : c.size y = pw c.depth := max_eq_right <| not_lt.1 fun n => by
  simpa using nn_add_lt (l.trans_eq (max_eq_left n.le)) ((X.spot_le c h a).trans_lt n)

theorem dist_lt_one {c a} (h : c ∈ V) : X.dist (.inr c) a z < 1 ↔ ‖z.base - X.spot c a‖₊ < pw c.depth :=
  (div_lt_one (c.size_pos _)).trans ⟨fun l => l.trans_eq (X.size_eq_of_spot h l), lt_max_of_lt_right⟩

theorem spot_unique {c c' a a'} (h : c ∈ V) (h' : c' ∈ V) (l : X.dist (.inr c) a z < 1) (l' : X.dist (.inr c') a' z < 1) : c = c' ∧ a = a' := by
  wlog k : pw c'.depth ≤ pw c.depth generalizing c c' a a'; · exact (this h' h l' l (le_of_not_ge k)).imp .symm .symm
  exact X.spot_far c h c' h' a a' (by simpa using nn_sub_lt (((X.dist_lt_one h').1 l').trans_le k) ((X.dist_lt_one h).1 l))

theorem card_le (o : log z.base ≠ 0) {s : Finset _} {k} (h : ∀ a ∈ s, X.dist (.inl k) a z < 1) : #s ≤ m := not_lt.1 fun l => by
  obtain ⟨t, i, c⟩ := exists_subset_card_eq l.le
  have := (of_planes (X.root_le k) (X.root_far k) o c ((Finset.sup_lt_iff one_pos).2 h) fun a j => le_sup (f := (X.dist (.inl k) · z)) (i j)).2.2
  exact l.not_ge ((card_le_card fun a j => this a (h a j)).trans_eq c)

namespace Node
variable {X} (u : X.Node)

def coeff (j : Fin 2 × Fin m) : Curve := sym (colours u.2.1 j.1) (fun i => teich (X.root j.1 (i, u.2.2 i))) j.2

def spot : Roots ℂ_[ℓ] := X.spot u.1 (last u.2.1, u.2.2 (last u.2.1))

theorem coeff_mem (j) : u.coeff j ∈ constants := sym_mem (fun _ => teich_mem (X.root_le ..)) _

theorem side_mem (i) : u.side i ∈ sides V := by rw [side]; cases u.2.1.1 i <;> simp

theorem dist_last : u.dist (last u.2.1) z = ‖z.base - u.spot‖₊ / u.1.1.size z.base := by simp [Node.dist, side, Grid.dist, spot]

theorem dist_colour {k : Fin 2} {i} (h : i ∈ colours u.2.1 k) : u.dist i = X.dist (.inl k) (i, u.2.2 i) := by simp [Node.dist, side, (mem_filter.1 h).2]

theorem dist_smul (o : log z.base ≠ 0) (γ : SL(m + 1, ℚ_[ℓ])) (i) : u.dist i (γ • z) = u.dist i z := X.dist_smul o ..

theorem prod_side (d : Side → ℝ) : ∏ i, d (u.side i) = u.1.1.volume m d := by
  refine (prod_fiberwise' univ u.2.1.1 fun k => d (k.elim (.inr u.1) .inl)).symm.trans ?_
  simp only [prod_const]; erw [Fintype.prod_congr _ _ fun k => congrArg _ (card_colours u.2.1 k)]; simp [Rim.volume]; ring

theorem of_dist (o : log z.base ≠ 0) (l : r < 1) {k : Fin 2} (h : ∀ i ∈ colours u.2.1 k, u.dist i z ≤ r) : ‖z.form k (v.row k 0)‖₊ = v.metric k z ∧
    ∀ i : Fin m, ‖z.form k (v.row k i.succ - u.coeff (k, i) • v.row k 0)‖₊ ≤ r * v.metric k z :=
  have := of_planes (v := v) (k := k) (x := fun i => X.root k (i, u.2.2 i)) (fun _ => X.root_le ..) (fun _ _ n => X.root_far k (by simp [n])) o
    (card_colours u.2.1 k) l fun i j => by simpa only [u.dist_colour j, Grid.dist] using h i j
  ⟨this.1, this.2.1⟩

theorem dist_le (o : log z.base ≠ 0) {k : Fin 2} (h : ∀ i : Fin m, ‖z.form k (v.row k i.succ - u.coeff (k, i) • v.row k 0)‖₊ ≤ r * v.metric k z) {i}
    (j : i ∈ colours u.2.1 k) : u.dist i z ≤ r := by
  simp only [nnnorm_form, sub_dotProduct, smul_dotProduct, smul_eq_mul] at h
  simp only [coeff] at h
  have := prod_near (t := (v.row k · ⬝ᵥ z.vector k)) (x := fun i => teich (X.root k (i, u.2.2 i))) (z.side k).leg (card_colours u.2.1 k) h
    (y := teich (X.root k (i, u.2.2 i))) (by simp [X.root_le])
  rw [prod_eq_zero j (by simp), zero_mul, sub_zero, ← plane_dot, ← nnnorm_form] at this
  rw [u.dist_colour j, Grid.dist]; exact NNReal.div_le_of_le_mul this

variable {u} (h : z ∈ u.class)
include h

theorem base_lt : ‖z.base - u.spot‖₊ < pw u.1.1.depth := (X.dist_lt_one u.1.2).1 (u.dist_last ▸ h.2 _ :)

theorem size_base_eq_powNeg_depth : u.1.1.size z.base = pw u.1.1.depth := X.size_eq_of_spot u.1.2 (lt_max_of_lt_right (base_lt h))

theorem eq_of_lt {k i a} (s : k ∈ sides V) (l : X.dist k (i, a) z < 1) : k = u.side i ∧ a = u.2.2 i := by
  classical
  obtain k | c := k
  · by_contra n
    have := X.card_le h.1 (k := k) (s := insert (i, a) ((colours u.2.1 k).image fun i => (i, u.2.2 i)))
      ((forall_mem_insert ..).2 ⟨l, forall_mem_image.2 fun i j => u.dist_colour j ▸ h.2 i⟩)
    rw [card_insert_of_notMem, card_image_of_injective _ (Function.LeftInverse.injective (g := Prod.fst) fun _ => rfl), card_colours] at this; · simp at this
    contrapose n
    obtain ⟨j, p, ⟨⟩⟩ := mem_image.1 n
    simp [side, (mem_filter.1 p).2]
  · obtain ⟨rfl, ⟨⟩⟩ := X.spot_unique (inr_mem_sides.1 s) u.1.2 l (u.dist_last ▸ h.2 _ :)
    simp [side]

theorem unique {w : X.Node} (k : z ∈ w.class) : w = u := by
  have e (i) := eq_of_lt h (w.side_mem i) (k.2 i)
  have p : w.2.1 = u.2.1 := Subtype.ext <| funext fun i => by have := (e i).1; revert this; rw [side, side]; cases w.2.1.1 i <;> cases u.2.1.1 i <;> simp
  exact Prod.ext (by simpa [side, p] using (e (last u.2.1)).1) (Prod.ext p (funext fun i => (e i).2))

theorem prod_eq (i) (d : Side → ℝ) : ∏ k ∈ sides V, ∏ a, X.dist k (i, a) z ^ d k = u.dist i z ^ d (u.side i) := by
  rw [← prod_product']
  refine prod_eq_single_of_mem (u.side i, u.2.2 i) (by simp [u.side_mem]) fun p s n => ?_
  replace s := (mem_product.1 s).1
  rw [(X.dist_le_one h.1 _ s _).eq_of_not_lt fun l => n (Prod.ext_iff.2 (eq_of_lt h s l)), NNReal.one_rpow]

theorem size_eq (d) : X.size d z = univ.sup fun i => u.dist i z ^ (d (u.side i) / X.count) := congrArg _ (funext fun i => prod_eq h i (d · / X.count))

end Node

theorem exists_node (o : log z.base ≠ 0) (h : ∀ i, ∏ k ∈ sides V, ∏ a, X.dist k (i, a) z ^ d k ≠ 1) : ∃ u : X.Node, z ∈ u.class := by
  classical
  have : ∀ i, ∃ k ∈ sides V, ∃ a, X.dist k (i, a) z < 1 := fun i => by
    by_contra! n
    exact h i (prod_eq_one fun k s => prod_eq_one fun a _ => by simp [(X.dist_le_one o k s _).antisymm (n k s a)])
  choose k s a l using this
  have p := mem_patterns (p := fun i => (k i).getLeft?) fun
    | none => card_le_one.2 fun i p j q => by
      obtain ⟨⟨c, p⟩, c', q⟩ := And.intro ((Sum.isRight_iff (x := k i)).1 (by simpa using p)) ((Sum.isRight_iff (x := k j)).1 (by simpa using q))
      exact congrArg Prod.fst (X.spot_unique (inr_mem_sides.1 (p ▸ s i)) (inr_mem_sides.1 (q ▸ s j)) (p ▸ l i) (q ▸ l j)).2
    | some b => (card_image_of_injective (f := fun i => (i, a i)) _ fun _ _ e => congrArg Prod.fst e).ge.trans <| X.card_le o (k := b) <|
      forall_mem_image.2 fun i p => (show k i = .inl b by simpa using p) ▸ l i
  have e (i) := (Sum.getLeft?_eq_none_iff.trans Sum.isRight_iff).symm.trans (eq_last (p := ⟨_, p⟩) (i := i))
  obtain ⟨c, f⟩ := (e _).2 rfl
  refine ⟨(⟨c, inr_mem_sides.1 (f ▸ s _)⟩, ⟨_, p⟩, a), o, fun i => ?_⟩
  rw [Node.dist]; convert l i using 2
  rcases j : k i with b | c'; · simp [Node.side, j]
  obtain rfl := (e i).1 ⟨c', j⟩
  simp [Node.side, ← j, f]

theorem exists_class (p : 0 < t) (h : z ∈ X.tubes d t) : ∃ u : X.Node, z ∈ u.class :=
  X.exists_node (d := (d · / X.count)) h.1 fun i => ((Finset.sup_le_iff.1 h.2 i (mem_univ _)).trans_lt (powNeg_lt_one_iff.2 p)).ne

end SteinbergForms.Leaf.Grid
