import Gln.GaussianModel.SteinbergForms.Leaf.Lists.VertexWeights
import Gln.GaussianModel.SteinbergForms.Leaf.Weight.VertexCoordinates
import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.BerkovichTopology

noncomputable section

namespace SteinbergForms.Leaf

open Finset Filter Topology Grids
open Potential (lg log_negPower log_le_log₂ log_nonpos_of_le_one neg_le_log₂)
open SteinbergRankThree.Datum (ℓ)
open Roots (log)
open scoped NNReal

variable [SteinbergRankThree.Datum] {m : ℕ} {v : Vertex m} {V : Finset Rim} {c : Rim} {z : Pt (m + 1)} {F : MvPolynomial (Colour m) ℤ} {μ : ℝ} {U U' C C' : Set (Pt (m + 1))}

abbrev Rim.side (c : Rim) (k : Option (Fin 2)) : Side := k.elim (.inr c) .inl

theorem Rim.side_mem (h : c ∈ V) (k) : c.side k ∈ sides V := by cases k <;> simp [h]

namespace Grids

variable (v) in
def growth : Side → Pt (m + 1) → ℝ≥0
  | .inl k, z => v.metric k z / ‖v.form k 0 z‖₊
  | .inr c, z => c.size z.base / pw c.depth

theorem nnnorm_row (o : log z.base ≠ 0) (k i) : ‖z.form k (v.row k i)‖₊ = ‖v.form k i z‖₊ := by
  obtain ⟨a, h, e⟩ := row_dot v k i (z.vector k)
  rw [v.nnnorm_form o, Shtuka.wall_eq o, nnnorm_form, nnnorm_form, e, map_mul, Roots.leg_teich, ← nnnorm_untilt, h, nnnorm_inv, nnnorm_toC, nnnorm_scalar]; rfl

theorem form_ne (h : z ∈ v.piece F μ) (k) : v.form k 0 z ≠ 0 := fun n => (metric_pos v h.1 k).not_ge <| metric_eq v h.1 k ▸ Finset.sup_le fun i _ =>
  i.cases (by simp [nnnorm_row h.1, n]) fun i => by simpa [Vertex.coord, n] using (h.2.1 (some (k, i))).1

theorem growth_le (h : z ∈ (v.over c).piece F μ) {k R} :
    growth v (c.side k) z ≤ R ↔ 1 ≤ R ∧ ∀ j : Colour m, j.map Prod.fst = k → ‖(v.over c).coord j z‖₊ ≤ R := by
  obtain _ | k := k
  · simp [growth, Rim.size, ← max_div_div_right, show (v.over c).coord none z = place c z.base from rfl, nnnorm_place, and_comm]
  · have : v.form k 0 z ≠ 0 := form_ne h k
    simp [growth, metric_eq v h.1, nnnorm_row h.1, NNReal.finset_sup_div, Fin.forall_fin_succ (n := m), this, Option.forall, Vertex.coord,
      show (v.over c).form = v.form from rfl, -Fin.forall_fin_two, forall_comm (α := Fin 2)]

theorem one_le_growth (h : z ∈ (v.over c).piece F μ) (k) : 1 ≤ growth v (c.side k) z := ((growth_le h).1 le_rfl).1

theorem growth_eq (h : z ∈ (v.over c).piece F 0) (k) : growth v (c.side k) z = 1 :=
  ((growth_le h).2 ⟨le_rfl, fun j _ => by simpa using (h.2.1 j).2⟩).antisymm (one_le_growth h k)

variable (v F U) in
def flat : Submodule ℝ (Pt (m + 1) → ℝ) where
  carrier := {Φ | ∃ Ψ ∈ Submodule.span ℝ ((fun g z => lg (g z)) '' {g ∈ v.monomials F | Above U g}), ∀ z ∈ U, Φ z = Ψ z}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by rintro _ _ ⟨f, a, h⟩ ⟨g, b, k⟩; exact ⟨f + g, add_mem a b, fun z i => by simp [h z i, k z i]⟩
  smul_mem' := by rintro r _ ⟨f, a, h⟩; exact ⟨r • f, Submodule.smul_mem _ r a, fun z i => by simp [h z i]⟩

theorem log_monomial_mem_flat {g} (h : g ∈ v.monomials F) (a : Above U g) : (fun z => lg (g z)) ∈ flat v F U := ⟨_, Submodule.subset_span ⟨g, ⟨h, a⟩, rfl⟩, fun _ _ => rfl⟩

theorem flat_congr {Φ Ψ} (h : Φ ∈ flat v F U) (l : U' ⊆ U) (e : ∀ z ∈ U', Ψ z = Φ z) : Ψ ∈ flat v F U' :=
  h.imp fun _ h => ⟨Submodule.span_mono (Set.image_mono fun _ => And.imp_right (Above.subset · l)) h.1, fun z i => (e z i).trans (h.2 z (l i))⟩

variable (v F μ U C) in
def Chamber : Prop := ∃ (ι : Type) (_ : Finite ι) (a b : ι → Pt (m + 1) → ℝ≥0), U = {z ∈ v.piece F μ | ∀ i, a i z ≤ b i z} ∧
  (∀ i, a i ∈ v.monomials F ∧ b i ∈ v.monomials F ∧ Above U (b i)) ∧ ∀ z ∈ U, z ∈ v.corners F μ a b → z ∈ C

theorem Chamber.subset : Chamber v F μ U C → U ⊆ v.piece F μ | ⟨_, _, _, _, e, _⟩ => e ▸ Set.sep_subset ..

theorem Chamber.mono : Chamber v F μ U C → (∀ z ∈ U, z ∈ C → z ∈ C') → Chamber v F μ U C'
  | ⟨ι, f, a, b, e, h, k⟩, l => ⟨ι, f, a, b, e, h, fun z i j => l z i (k z i j)⟩

end Grids

namespace Grid
variable (X : Grid v V) {d : Side → ℝ}

theorem exists_monomial (c F k a) : ∃ g ∈ (v.over c).monomials F, ∀ z : Pt (m + 1), log z.base ≠ 0 → g z = X.dist k a z * growth v k z := by
  obtain k | c := k
  · exact ⟨_, Submonoid.subset_closure (.inr (.inl ⟨k, v.plane k (X.root k a), rfl⟩)), fun z o => (nnnorm_div ..).trans (div_mul_div_cancel₀ (metric_pos v o k).ne').symm⟩
  · exact ⟨_, mul_mem (Submonoid.subset_closure (.inr (.inr (.inl ⟨X.spot c a, rfl⟩)))) (Submonoid.subset_closure (.inl ⟨-c.depth, rfl⟩)),
      fun z _ => by simp [dist, growth, negPower_neg, div_eq_mul_inv, mul_assoc, (c.size_pos _).ne']⟩

theorem prod_le (h : c ∈ V) (o : log z.base ≠ 0) (p : ∀ k, 0 ≤ d k) {n : Option (Fin 2) → ℕ} {r : ℝ} (q : 0 ≤ r) (l : ∀ k, n k * r ≤ d (c.side k)) (i) :
    ∏ k ∈ sides V, ∏ a, X.dist k (i, a) z ^ d k ≤ (∏ k, ∏ a, X.dist (c.side k) (i, a) z ^ n k) ^ r := by
  refine (prod_le_prod_of_subset_of_le_one (s := univ.map ⟨c.side, by rintro (_ | a) (_ | b) <;> simp⟩) (forall_mem_map.2 fun k _ => c.side_mem h k)
    fun k s _ => prod_le_one fun a _ => NNReal.rpow_le_one (X.dist_le_one o k s _) (p k)).trans ?_
  simp only [prod_map, ← NNReal.finsetProd_rpow, ← NNReal.rpow_natCast_mul]
  exact prod_le_prod fun k _ => prod_le_prod fun a _ =>
    Real.rpow_le_rpow_of_exponent_ge' (NNReal.coe_nonneg _) (X.dist_le_one o _ (c.side_mem h k) _) (by positivity) (l k)

def classes (c : Rim) : Set (Pt (m + 1)) := {z | ∃ u : X.Node, u.1.1 = c ∧ z ∈ u.class}

theorem exists_barrier (h : c ∈ V) (p : ∀ k, 0 < d k) {l t : ℝ} (l₀ : 0 < l) (t₀ : 0 < t) {e : Option (Fin 2) → ℝ} (lt : ∀ k, e k < l * d (c.side k))
    {ι : Type} [Finite ι] {a b : ι → Pt (m + 1) → ℝ≥0} (eq : U = {z ∈ (v.over c).piece F μ | ∀ i, a i z ≤ b i z})
    (mon : ∀ i, a i ∈ (v.over c).monomials F ∧ b i ∈ (v.over c).monomials F ∧ Above U (b i)) :
    ∃ (Φ : Pt (m + 1) → ℝ) (P : Option (Colour m) → Set (Pt (m + 1))), (∀ z ∈ U, ∃ i, z ∈ P i) ∧ (∀ z ∈ (v.over c).piece F 0, Φ z ≤ 0) ∧ (∀ z, -(l * t) ≤ Φ z) ∧
      (∀ z ∈ U, z ∈ X.classes c ∨ ∑ k, e k * lg (growth v (c.side k) z) ≤ Φ z) ∧ ∀ i, P i ⊆ U ∧ Φ ∈ flat (v.over c) F (P i) ∧
        Chamber (v.over c) F μ (P i) {z | z ∈ X.classes c ∩ X.tubes d t ∨ (∀ ν < μ, z ∉ (v.over c).piece F ν) ∨ ∃ i, a i z = b i z} := by
  classical
  have := X.count_pos
  obtain ⟨s, sl, s₀, lt⟩ := ((eventually_gt_nhds l₀).and (eventually_all.2 fun k => (tendsto_id.mul_const _).eventually_const_lt (lt k))).exists_lt
  obtain ⟨Q, Q₀, big⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun k =>
    (tendsto_nat_floor_mul_div_atTop (mul_pos s₀ (p (c.side k))).le).eventually_const_le (lt k))).exists
  obtain ⟨n, lo, hi⟩ : ∃ n : _ → ℕ, (∀ k, e k ≤ n k / Q) ∧ ∀ k, n k ≤ s * d (c.side k) * Q := ⟨_, big, fun k => Nat.floor_le (by have := p (c.side k); positivity)⟩
  obtain ⟨q, ql, qu⟩ := exists_rat_btwn (show Q * X.count * s * t < Q * X.count * l * t by gcongr)
  have q₀ : (0 : ℝ) < q := lt_trans (by positivity) ql
  choose f fm fe using X.exists_monomial c F
  let g (i : Option (Colour m)) : Pt (m + 1) → ℝ≥0 := i.elim (fun _ => pw q) fun i => ∏ k, ∏ a, f (c.side k) (i, a) ^ n k
  have gm : ∀ i, g i ∈ (v.over c).monomials F := fun
    | none => Submonoid.subset_closure (.inl ⟨q, rfl⟩)
    | some i => prod_mem fun _ _ => prod_mem fun _ _ => pow_mem (fm _ _) _
  let H (i z) := ∏ k, ∏ a, X.dist (c.side k) (i, a) z ^ n k
  have ge {z : Pt (m + 1)} (o : log z.base ≠ 0) (i) : g (some i) z = H i z * ∏ k, (growth v (c.side k) z ^ n k) ^ X.count := by
    simp [-Fintype.prod_option, g, H, fe _ _ z o, mul_pow, prod_mul_distrib]
  have le {z : Pt (m + 1)} (o : log z.base ≠ 0) (i) : _ ≤ H i z ^ (Q * X.count * s)⁻¹ :=
    X.prod_le (d := (d · / X.count)) h o (fun k => by have := p k; positivity) (by positivity) (fun k => by grw [hi]; simp [field]) i
  have one {z : Pt (m + 1)} (o : log z.base ≠ 0) (i) : H i z ≤ 1 := prod_le_one fun k _ => prod_le_one fun _ _ => pow_le_one' (X.dist_le_one o _ (c.side_mem h k) _) _
  have cls {z : Pt (m + 1)} (o : log z.base ≠ 0) (k : ∀ i, H i z ≠ 1) : z ∈ X.classes c := by
    obtain ⟨u, j⟩ := X.exists_node o fun i => ((le o i).trans_lt (NNReal.rpow_lt_one ((one o i).lt_of_ne (k i)) (by positivity))).ne
    refine ⟨u, by_contra fun n => k (last u.2.1) (prod_eq_one fun k _ => prod_eq_one fun a _ => ?_), j⟩
    rw [(X.dist_le_one o _ (c.side_mem h k) _).eq_of_not_lt fun l => n ?_, one_pow]
    have := (Node.eq_of_lt j (c.side_mem h k) l).1.symm
    cases k <;> simp [Node.side] at this; exact this
  have M {z} (u : z ∈ (v.over c).piece F μ) : 1 ≤ ∏ k, (growth v (c.side k) z ^ n k) ^ X.count := one_le_prod fun k _ => one_le_pow₀ (one_le_pow₀ (one_le_growth u k))
  have low (z) : pw q ≤ univ.sup (g · z) := le_sup (f := (g · z)) (mem_univ none)
  refine ⟨fun z => (Q * X.count)⁻¹ * lg (univ.sup (g · z)), fun i => {z ∈ U | ∀ j, g j z ≤ g i z}, fun z u => (Finite.exists_max (g · z)).imp fun _ k => ⟨u, k⟩,
    fun z u => mul_nonpos_of_nonneg_of_nonpos (by positivity) (log_nonpos_of_le_one (Finset.sup_le ?_)), fun z => by dsimp; grw [← neg_le_log₂ (low z), qu]; simp [field], fun z u => ?_, fun i => ?_⟩
  · rintro (_ | i) -; exacts [negPower_le_one.2 q₀.le, by simpa only [ge u.1, growth_eq u, one_pow, prod_const_one, mul_one] using one u.1 i]
  · replace u := (eq ▸ u).1
    have G := one_le_growth u
    refine (forall_or_exists_not _).imp (cls u.1) fun ⟨j, k⟩ => ?_
    have := le_sup (f := (g · z)) (mem_univ (some j))
    rw [ge u.1, not_not.1 k, one_mul] at this; dsimp only
    grw [← log_le_log₂ (one_pos.trans_le (M u)) this, lg, NNReal.coe_prod, Real.logb_prod _ _ fun k _ => by have := G k; positivity, mul_sum]
    refine sum_le_sum fun k _ => (mul_le_mul_of_nonneg_right (lo k) (by simpa using log_le_log₂ one_pos (G k))).trans_eq ?_
    simp [lg, Real.logb_pow, field]
  have A : Above {z ∈ U | ∀ j, g j z ≤ g i z} (g i) := ⟨_, negPower_pos q, fun _ k => k.2 none⟩
  refine ⟨Set.sep_subset .., flat_congr (Submodule.smul_mem _ (Q * X.count)⁻¹ (log_monomial_mem_flat (gm i) A)) .rfl fun z k => by
    rw [(Finset.sup_le fun j _ => k.2 j).antisymm (le_sup (f := (g · z)) (mem_univ i))]; rfl,
    ι ⊕ {j // j ≠ i}, inferInstance, Sum.elim a (g ·), Sum.elim b fun _ => g i, ?_,
    fun | .inl j => ⟨(mon j).1, (mon j).2.1, (mon j).2.2.subset (Set.sep_subset ..)⟩ | .inr j => ⟨gm j, gm i, A⟩, fun z ⟨u, top⟩ corner => ?_⟩
  · ext z; simp only [eq, Set.mem_ofPred, Sum.forall, Sum.elim_inl, Sum.elim_inr, Subtype.forall, and_assoc]
    exact and_congr_right' (and_congr_right' (forall_congr' fun j => by by_cases e : j = i <;> simp [e]))
  replace u := (eq ▸ u).1
  obtain k | k := corner; · exact .inr (.inl k)
  by_cases! tight : ∃ i, a i z = b i z; · exact .inr (.inr tight)
  have all (j) : g j z = g i z := by
    obtain rfl | n := eq_or_ne j i; · rfl
    refine (Set.eq_of_subset_of_ncard_le (t := .range Sum.inr) ?_ (le_trans ?_ k)).ge ⟨⟨j, n⟩, rfl⟩
    · rintro (j | j) k; exacts [(tight j k).elim, ⟨j, rfl⟩]
    · rw [Set.ncard_range_of_injective Sum.inr_injective]; simp
  replace all (j) : H j z ≤ pw q := (le_mul_of_one_le_right' (M u)).trans ((ge u.1 j).symm.trans ((all _).trans (all none).symm)).le
  exact .inl ⟨cls u.1 fun j => ((all j).trans_lt (powNeg_lt_one_iff.2 q₀)).ne, u.1, Finset.sup_le fun j _ => (le u.1 j).trans (by grw [all, negPower_rpow, negPower_le_negPower, ← ql]; simp [field])⟩

end SteinbergForms.Leaf.Grid
