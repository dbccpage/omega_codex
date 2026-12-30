import Gln.GaussianModel.Foundations.Nullstellensatz.CavityMethod.SpinLaw
import Gln.GaussianModel.Foundations.Nullstellensatz.Shadow.Gibbs

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Cavity
open Galois GaussianFoundations.Flag Finset Equiv Filter Topology

variable {K : Lin} [Tensor K] {P : Spins} {Z : ℕ → ℕ → ℕ → K.Sub Unit} {β δ ε η a : ℝ} {N l n v w : ℕ} {A B : Finset ℕ} {σ ρ : RankOneConstantFlag K} {X X' : K.Sub Unit}

theorem exists_perm_pair {v' w' : ℕ} (h : v ≠ w) (h' : v' ≠ w') :
    ∃ π : Perm ℕ, π v = v' ∧ π w = w' ∧ ∀ n, n ≠ v → n ≠ w → n ≠ v' → n ≠ w' → π n = n :=
  ⟨swap (swap v v' w) w' * swap v v', by simp only [Perm.mul_apply, swap_apply_def]; grind⟩

structure Edges (P : Spins) (Z : ℕ → ℕ → ℕ → K.Sub Unit) : Prop where
  «on» (v w k) : On (P.sites {v, w}) (Z v w k)
  move (π v w k) : perm (P.move π) (Z v w k) = Z (π v) (π w) k

theorem exists_edges {Y : ℕ → K.Sub Unit} (o : ∀ k, On (P.sites {0, 1}) (Y k)) : ∃ Z, Edges P Z ∧ Z 0 1 = Y := by
  choose! p h h' _ using fun v w (n : v ≠ w) => exists_perm_pair zero_ne_one n
  refine ⟨fun v w k => if v = w then ⊤ else perm (P.move (p v w)) (Y k), ⟨fun v w k => ?_, fun π v w k => ?_⟩, funext fun k => ?_⟩
  · split_ifs with n; exacts [Class.top _, P.on_move (o k) (by simp [h v w n, h' v w n])]
  · simp only [π.injective.eq_iff]; split_ifs with n; · simp
    rw [P.move_move]; exact P.on_congr (o k) (by simp [h, h', n])
  · simpa using P.on_fixed (o k) (by simp [h, h'])

def Ψ (β δ : ℝ) (N : ℕ) (Z : ℕ → ℕ → ℕ → K.Sub Unit) (A : Finset ℕ) : RankOneConstantFlag K → ℝ :=
  value (β * δ / (#A - 1)) (A.offDiag ×ˢ range N) fun j => Z j.1.1 j.1.2 j.2

theorem Ψ_eq : Ψ β δ N Z A ρ = entropy ρ - β / (#A - 1) * ∑ p ∈ A.offDiag, cost δ N (Z p.1 p.2) ρ.meanOn ⊤ := by
  simp only [Ψ, value, cost, sum_product, ← mul_sum, meanOn_top, top_inf_eq]; ring

theorem Edges.cost (h : Edges P Z) (π : Perm ℕ) (v w) (ρ : RankOneConstantFlag K) (X) :
    cost δ N (Z (π v) (π w)) (img (perm (P.move π)) ρ).meanOn (perm (P.move π) X) = cost δ N (Z v w) ρ.meanOn X := by
  have := (Map.isEmb_ofEmb (perm (P.move π))).meanOn ρ
  simp only [Map.ofEmb_apply] at this
  simp only [Cavity.cost, ← h.move, ← Hom.map_inf, this]

theorem Edges.Ψ (h : Edges P Z) {π : Perm ℕ} (e : ∀ v, v ∈ A ↔ π v ∈ B) : Ψ β δ N Z B (img (perm (P.move π)) ρ) = Ψ β δ N Z A ρ := by
  rw [Ψ_eq, Ψ_eq, entropy, (Map.isEmb_ofEmb _).law, card_equiv π e]; congr 2
  exact (sum_equiv (π.prodCongr π) (by simp [e]) fun p _ => by simpa using (h.cost π p.1 p.2 ρ ⊤).symm).symm

theorem weight_le (β0 : 0 ≤ β) (δ0 : 0 ≤ δ) (two : 2 ≤ #A) :
    #(A.offDiag ×ˢ range N \ (A \ B).offDiag ×ˢ range N) * (β * δ / (#A - 1)) ≤ 4 * β * δ * N * #B := by
  have a : (2 : ℝ) ≤ #A := mod_cast two
  have p : (0 : ℝ) < #A - 1 := by linarith
  grw [card_le_card (t := (B ×ˢ A ∪ A ×ˢ B) ×ˢ range N) (by grind), card_product, card_union_le]
  rw [← mul_div_assoc, div_le_iff₀ p]; simp only [card_product, card_range]; push_cast
  linear_combination 2 * β * δ * N * #B * a

structure IsGibbs (P : Spins) (β δ : ℝ) (N : ℕ) (Z : ℕ → ℕ → ℕ → K.Sub Unit) (A : Finset ℕ) (σ : RankOneConstantFlag K) : Prop
    extends Optimal (β * δ / (#A - 1)) (A.offDiag ×ˢ range N) (fun j => Z j.1.1 j.1.2 j.2) σ where
  «on» (t) : On (P.sites A) (σ t)
  symm {π : Perm ℕ} : (∀ v ∉ A, π v = v) → img (perm (P.move π)) σ = σ
  lipschitz {B : Finset ℕ} {b : ℕ} {X X'} : #B ≤ b → On (P.sites (↑B)ᶜ)ᶜ X → On (P.sites (↑B)ᶜ)ᶜ X' →
    σ.meanOn X - σ.meanOn X' ≤ Real.exp (4 * β * δ * N * b) * dist X X'

theorem meanOn_indep (m : Mass ρ) (i : ∀ t, Indep X (ρ t ⊓ X')) : ρ.meanOn (X ⊓ X') = rk X * ρ.meanOn X' :=
  (m.integrates _).unique ((m.integrates X').mul _) fun t => by rw [inf_left_comm, (i t).rk_inf]; simp

theorem Edges.exists_gibbs [Complete K] (h : Edges P Z) (β0 : 0 ≤ β) (δ0 : 0 ≤ δ) (N) (two : 2 ≤ #A) : ∃ σ, IsGibbs P β δ N Z A σ := by
  have p : (0 : ℝ) < #A - 1 := by linarith [show (2 : ℝ) ≤ #A from mod_cast two]
  have t (B : Finset ℕ) : Terms (B.offDiag ×ˢ range N) (fun _ => β * δ / (#A - 1)) (fun j => ind (Z j.1.1 j.1.2 j.2)) (fun _ => 0) fun _ => 1 :=
    ⟨by intros; positivity, by intros; exact Shadow.lawSupportedIn_ind _⟩
  have o (B : Finset ℕ) : ∀ j ∈ B.offDiag ×ˢ range N, ∀ t, On (P.sites B) (ind (Z j.1.1 j.1.2 j.2) t) := fun j m =>
    (isLat_class _).ind (P.on_mono (h.on ..))
  have e ρ : gain (A.offDiag ×ˢ range N) (fun _ => β * δ / (#A - 1)) (fun j => ind (Z j.1.1 j.1.2 j.2)) ρ =
      Cavity.Ψ β δ N Z A ρ + β * δ / (#A - 1) * ∑ _j ∈ A.offDiag ×ˢ range N, ρ.mean := by
    simp only [gain, Cavity.Ψ, value, pair_ind, sum_sub_distrib, ← mul_sum]; ring
  have s := (t A).isState_of_on (T := .univ) (o A) Set.inter_subset_right
  refine ⟨_, ⟨s.bounded, s.mean, fun m r => ?_⟩, s.on, fun {π} f => (t A).gibbs_perm (by simp) fun ρ => ?_, fun {B b X X'} l x x' => ?_⟩
  · have := (t A).gain_le' (T := .univ) ⟨by simp, m, r⟩
    rw [e, e, r, s.mean, Cavity.Ψ] at this; linarith
  · obtain ⟨ρ, rfl⟩ : ∃ τ, img (perm (P.move π)) τ = ρ := ⟨img (perm (P.move π)⁻¹) ρ, by ext1; simp⟩
    rw [gain_img, e, e, (Map.isEmb_ofEmb _).mean, h.Ψ (A := A) fun v => by have := π.injective.eq_iff (a := π v) (b := v); grind]
  have le := ((t A).gibbs_drop (F' := (A \ B).offDiag ×ˢ range N) (Λ := 4 * β * δ * N * b) (by grind)
    (by grw [← l, ← weight_le β0 δ0 two]; simp) .univ).2
  have r := (t (A \ B)).isState_of_on (T := .univ) (o _) Set.inter_subset_right
  generalize gibbs (K := K) .univ (A.offDiag ×ˢ range N) _ _ = σ at s le ⊢
  generalize gibbs (K := K) .univ ((A \ B).offDiag ×ˢ range N) _ _ = τ at r le
  have q {Y : K.Sub Unit} (y : On (P.sites (↑B)ᶜ)ᶜ Y) {c} : (Real.exp c • τ).meanOn Y = Real.exp c * rk Y := by
    rw [← pair_ind, pair_smul_left _ _ (by positivity), pair_ind]; congr 1
    simpa [r.mean] using meanOn_indep (X' := ⊤) r.bounded fun t => by simpa using (On.indep_compl (P.on_mono (r.on t)) y).symm
  have k := mean_mono (Flag.map_mono (induce (X ⊓ X') (X ⊔ X')) le)
  rw [mean_induce inf_le_sup, mean_induce inf_le_sup, q (Class.sup _ x x'), q (Class.inf _ x x')] at k
  rw [dist_eq_rk]; linarith [Mass.mono s.bounded (le_sup_left (a := X) (b := X')), Mass.mono s.bounded (inf_le_right (a := X) (b := X'))]

theorem IsGibbs.cost (h : IsGibbs P β δ N Z A σ) (z : Edges P Z) {π : Perm ℕ} (f : ∀ v ∉ A, π v = v) (x : perm (P.move π) X = X) (v w) :
    cost δ N (Z (π v) (π w)) σ.meanOn X = cost δ N (Z v w) σ.meanOn X := by rw [← z.cost π v w, h.symm f, x]

theorem exists_compl [ComplementedLattice (K.Sub Unit)] (x : On (P.sites (.Iic l)) X) (x' : On (P.sites (.Iic l)) X') :
    ∃ C, IsCompl X C ∧ On (P.sites (.Ioi l))ᶜ C ∧ dist X' C ≤ 2 * rk (X ⊓ X') + 1 - rk X - rk X' := by
  obtain ⟨D, d⟩ := exists_isCompl (X ⊓ X')
  obtain ⟨C, le, c⟩ := (show Disjoint (X' ⊓ D) X by rw [disjoint_comm, disjoint_iff, ← inf_assoc, d.inf_eq_bot]).exists_isCompl
  obtain ⟨T, t, k, o⟩ := exists_on_union (P.sites (.Iic l)) C
  obtain ⟨g, f, off⟩ := exists_copy (P.countable_sites _) t (P.countable_sites (.Ioi l)) k
  refine ⟨perm g C, ?_, On.mono (On.copy o f) (Set.union_subset (P.sites_subset_compl (by simp)) off.subset_compl_left), ?_⟩
  · rw [← On.fixed x f]; exact .of_eq (by simp [← Hom.map_inf, c.symm.inf_eq_bot]) (by simp [← Hom.map_sup, c.symm.sup_eq_top])
  have h₁ := rk_sup_add_inf C X; have h₂ := rk_sup_add_inf (X ⊓ X') D
  simp only [c.sup_eq_top, c.inf_eq_bot, d.sup_eq_top, d.inf_eq_bot, rk_bot, rk_top, Nat.card_unique, Nat.cast_one] at h₁ h₂
  rw [show dist X' (perm g C) = dist X' C by rw [← (perm g).dist_eq X' C, On.fixed x' f], dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂]
  linarith [rk_mono (le_inf inf_le_left le), rk_sup_add_inf X' D, rk_le_one (X' ⊔ D)]

structure NearlySplits (P : Spins) (Z : ℕ → ℕ → ℕ → K.Sub Unit) (N l : ℕ) (η : ℝ) (X X' : K.Sub Unit) : Prop where
  left : On (P.sites (.Iic l)) X
  right : On (P.sites (.Iic l)) X'
  rank : 2 * rk (X ⊓ X') + 1 - rk X - rk X' ≤ η
  le : ∀ j ∈ (range (l + 3)).offDiag ×ˢ range N, dist (Z j.1.1 j.1.2 j.2) (split X X' (Z j.1.1 j.1.2 j.2)) ≤ η

theorem NearlySplits.all (h : NearlySplits P Z N l η X X') (z : Edges P Z) {k} (n : v ≠ w) (lt : k < N) : dist (Z v w k) (split X X' (Z v w k)) ≤ η := by
  obtain ⟨π, f, a, b⟩ : ∃ π : Perm ℕ, (∀ n ∈ Set.Iic l, π n = n) ∧ π v < l + 3 ∧ π w < l + 3 := by
    obtain a | a := le_or_gt v l <;> obtain b | b := le_or_gt w l
    · exact ⟨1, by simp; omega⟩
    · exact ⟨swap w (l + 1), by grind⟩
    · exact ⟨swap v (l + 1), by grind⟩
    · exact (exists_perm_pair n (by simp : l + 1 ≠ l + 2)).imp (by grind)
  rw [← (perm (P.move π)).dist_eq]
  simpa only [split, Hom.map_sup, Hom.map_inf, z.move, P.on_fixed h.left f, P.on_fixed h.right f] using h.le ((π v, π w), k) (by simp [*])

theorem exists_tolerance (β0 : 0 ≤ β) (δ0 : 0 ≤ δ) (N l : ℕ) (ε0 : 0 < ε) : ∃ η > 0, ∀ {K : Lin} [Tensor K] [ComplementedLattice (K.Sub Unit)] {P Z A σ}
    {X X' : K.Sub Unit}, Edges P Z → 2 ≤ #A → IsGibbs P β δ N Z A σ → NearlySplits P Z N l η X X' →
      1 - σ.meanOn X - σ.meanOn X' ≤ ε ∧ ∃ y, IsCut σ X y ∧ y.mean * (Ψ β δ N Z A σ - 1) - ε ≤ Ψ β δ N Z A y := by
  set Λ := Real.exp (4 * β * δ * N * (l + 3 : ℕ))
  obtain ⟨η, η0, h₁, h₂⟩ : ∃ η > 0, 4 * β * δ * N * #(Iic l) * (Λ * (η + η)) < ε ∧ √(2 * (4 * β * δ * N * #(Iic l) * (Λ * (η + η)))) + Λ * η < ε := by
    refine Eventually.exists_gt (.and ?_ ?_) <;> exact ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
  refine ⟨η, η0, fun {K _ _ P Z A σ X X'} z two g s => ?_⟩
  have p : (0 : ℝ) < #A - 1 := by linarith [show (2 : ℝ) ≤ #A from mod_cast two]
  obtain ⟨C, c, o, d⟩ := exists_compl s.left s.right
  replace d := d.trans s.rank
  obtain ⟨y, cut⟩ := g.mass.exists_cut X
  suffices err : _ ≤ 4 * β * δ * N * #(Iic l) * (Λ * (η + η)) by
    obtain ⟨k₁, k₂⟩ := g.condition (by positivity) c cut err
    have := g.lipschitz (B := Iic l) (b := l + 3) (by simp) (P.off_mono o) (P.on_compl s.right)
    grw [dist_comm, d] at this
    exact ⟨by linarith, y, cut, le_trans (sub_le_sub_left h₁.le _) k₂⟩
  grw [← weight_le β0 δ0 two, mul_comm (#(_ \ _) : ℝ), mul_assoc (_ / _), ← nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_left ((sum_subset sdiff_subset fun j a b => ?_).ge.trans (sum_le_card_nsmul _ _ _ fun j a => ?_)) (by positivity)
  · have k : On (P.sites (.Ioi l)) (Z j.1.1 j.1.2 j.2) := P.on_mono (z.on ..)
    rw [split, ← (P.indep k s.left).inf_sup (On.indep_compl k o), c.sup_eq_top, inf_top_eq, sub_self]
  have k : On (P.sites (↑(insert j.1.1 (insert j.1.2 (Iic l))))ᶜ)ᶜ (Z j.1.1 j.1.2 j.2) := P.on_compl (z.on ..)
  refine (g.lipschitz (b := l + 3) (by grw [card_insert_le, card_insert_le]; simp) k
    (Class.sup _ (Class.inf _ k (P.on_compl s.left)) (Class.inf _ k (P.off_mono o)))).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine (dist_triangle ..).trans (add_le_add (s.all z (by grind) (by grind)) ?_)
  grw [split, dist_sup_sup, dist_inf_inf _ X', d]; simp

theorem sum_new_spin {c : ℕ → ℕ → ℝ} {D : ℝ} (b : ∀ v w, c v w ∈ Set.Icc 0 D) (m : (v, w) ∈ (Ioc l n).offDiag)
    (one : ∀ u ∈ Ioc l n, c u 0 = c v 0 ∧ c 0 u = c 0 w) (two : ∀ p ∈ (Ioc l n).offDiag, c p.1 p.2 = c v w) :
    (∑ p ∈ (Iic n).offDiag, c p.1 p.2) / n ≤ (∑ p ∈ (Ioc 0 n).offDiag, c p.1 p.2) / (n - 1) + (c v 0 + c 0 w - c v w) + 4 * l * D / n := by
  have ln : l + 2 ≤ n := by grind
  have n1 : (0 : ℝ) < n - 1 := by linarith [show (2 : ℝ) ≤ n from mod_cast by omega]
  have old : (n - 2 * l) * c v w ≤ (∑ p ∈ (Ioc 0 n).offDiag, c p.1 p.2) / (n - 1) := by
    grw [le_div_iff₀ n1, ← sum_le_sum_of_subset_of_nonneg (s := (Ioc l n).offDiag) (by grind) fun _ _ _ => (b ..).1]
    rw [sum_congr rfl two, sum_const, offDiag_card, nsmul_eq_mul, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul, Nat.card_Ioc, Nat.cast_sub (by omega)]
    nlinarith [mul_le_mul_of_nonneg_right (show (l : ℝ) ≤ l * l from mod_cast l.le_mul_self) (b v w).1]
  have new : ∑ u ∈ Ioc 0 n, (c u 0 + c 0 u) ≤ l * (D + D) + n * (c v 0 + c 0 w) := by
    have := add_nonneg (b v 0).1 (b 0 w).1
    rw [← sum_Ioc_consecutive _ l.zero_le (by omega)]
    grw [sum_le_card_nsmul (Ioc 0 l) _ _ fun _ _ => add_le_add (b ..).2 (b ..).2,
      sum_le_card_nsmul (Ioc l n) _ _ fun u m => add_le_add (one u m).1.le (one u m).2.le]
    simp only [Nat.card_Ioc, nsmul_eq_mul, Nat.sub_zero]; gcongr; omega
  have all : ∑ p ∈ (Iic n).offDiag, c p.1 p.2 = (∑ p ∈ (Ioc 0 n).offDiag, c p.1 p.2) / (n - 1) * (n - 1) + ∑ u ∈ Ioc 0 n, (c u 0 + c 0 u) := by
    rw [show Iic n = insert 0 (Ioc 0 n) by grind, offDiag_insert (by simp), sum_union (by grind [Finset.disjoint_left]),
      sum_union (by grind [Finset.disjoint_left]), div_mul_cancel₀ _ n1.ne']
    simp only [sum_product, sum_singleton, sum_add_distrib]; ring
  rw [all, ← sub_le_iff_le_add, ← sub_div, div_le_iff₀ (by linarith)]
  linear_combination old + new + 2 * l * (b v w).2

def Ordered (β δ : ℝ) (N : ℕ) (Z : ℕ → ℕ → ℕ → K.Sub Unit) (a : ℝ) (A : Finset ℕ) : Prop := ∃ ρ, Mass ρ ∧ ρ.mean = 1 ∧ -(#A * a) ≤ Ψ β δ N Z A ρ

theorem Ordered.le (h : Ordered β δ N Z a A) (g : IsGibbs P β δ N Z A σ) : -(#A * a) ≤ Ψ β δ N Z A σ :=
  let ⟨_, m, e, l⟩ := h; l.trans ((g.le m e).trans (sub_le_self _ (by positivity)))

theorem Ordered.of_card (h : Ordered β δ N Z a A) (z : Edges P Z) (e : #A = #B) : Ordered β δ N Z a B := by
  obtain ⟨ρ, ⟨b, m⟩, r, l⟩ := h
  obtain ⟨π, rfl⟩ := Perm.exists_map_finset_eq A B e
  exact ⟨img (perm (P.move π)) ρ, ⟨b, m.map _⟩, ((Map.isEmb_ofEmb _).mean _).trans r, by rwa [z.Ψ (A := A) (by simp), ← e]⟩

theorem IsGibbs.add_spin (g : IsGibbs P β δ N Z (Ioc 0 n) σ) (z : Edges P Z) (β0 : 0 ≤ β) (δ0 : 0 ≤ δ) (h : Ordered β δ N Z a (Ioc 0 n))
    (x : On (P.sites (.Iic l)) X) (large : 4 * l * N ≤ n) (m : (v, w) ∈ (Ioc l n).offDiag) {y} (cut : IsCut σ X y)
    (cond : y.mean * (Ψ β δ N Z (Ioc 0 n) σ - 1) - 1 ≤ Ψ β δ N Z (Ioc 0 n) y) (pos : 0 < σ.meanOn X)
    (small : 2 + β * (Cavity.cost δ N (Z v 0) σ.meanOn X + Cavity.cost δ N (Z 0 w) σ.meanOn X - Cavity.cost δ N (Z v w) σ.meanOn X) <
      (a - β * δ) * σ.meanOn X) : Ordered β δ N Z a (Iic n) := by
  have sym {π : Perm ℕ} (f : ∀ u ∉ Ioc l n, π u = u) := g.cost z (π := π) (by grind) (P.on_fixed x (by grind))
  have s := sum_new_spin (c := fun v w => Cavity.cost δ N (Z v w) σ.meanOn X) (D := δ * ∑ _k ∈ range N, σ.meanOn X)
    (fun v w => ⟨mul_nonneg δ0 (sum_nonneg fun _ _ => sub_nonneg.2 (g.mass.mono inf_le_left)),
      mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => sub_le_self _ (g.mass.nonneg _)) δ0⟩) m
    (fun u k => ⟨by convert sym (π := swap u v) (by grind) v 0 <;> grind, by convert sym (π := swap u w) (by grind) 0 w <;> grind⟩) fun p k => by
      obtain ⟨π, a, b, f⟩ := exists_perm_pair (mem_offDiag.1 m).2.2 (mem_offDiag.1 k).2.2
      rw [← a, ← b]; exact sym (by grind) v w
  have e v w : Cavity.cost δ N (Z v w) y.meanOn ⊤ = Cavity.cost δ N (Z v w) σ.meanOn X := by simp only [Cavity.cost, cut.meanOn, top_inf_eq, inf_top_eq]
  have r : 4 * l * (δ * ∑ _k ∈ range N, σ.meanOn X) / n ≤ δ * σ.meanOn X := div_le_of_le_mul₀ (by positivity) (by positivity) (by
    simp only [sum_const, card_range, nsmul_eq_mul]; rify at large; linear_combination δ * σ.meanOn X * large)
  rw [← cut.mean] at pos small r s
  refine ⟨_, cut.mass.smul (inv_pos.2 pos).le, by rw [mean_smul _ (inv_pos.2 pos).le, inv_mul_cancel₀ pos.ne'], le_of_mul_le_mul_left ?_ pos⟩
  rw [Ψ, cut.mass.value_normal pos, ← Ψ]
  grw [← h.le g] at cond
  simp only [Ψ_eq, e, Nat.card_Iic, Nat.card_Ioc, Nat.sub_zero, Nat.cast_succ, add_sub_cancel_right] at cond ⊢
  linear_combination cond + β * (s + r) + small.le + Real.negMulLog_le_one_sub_self pos.le

end GaussianFoundations.Nullstellensatz.Cavity
