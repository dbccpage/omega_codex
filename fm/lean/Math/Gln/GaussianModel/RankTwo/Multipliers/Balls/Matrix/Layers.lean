import Gln.GaussianModel.RankTwo.Multipliers.Balls.Matrix.SubmoduleLattice
import Gln.GaussianModel.RankTwo.Multipliers.Balls.PointsWithModule.Proportions
import Gln.GaussianModel.MaassForms.Variety.Hull.SourceKernel

noncomputable section
namespace RankTwoForms.Spot
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset

variable {Ω L : Lin} [Tensor Ω] [Tensor L] {k F : SubField Ω} {ψ : Spot k F L} {U : Set Site} {C A : Ω.Sub Unit} {ι κ : Type} [Finite ι] [Finite κ]

theorem rk_inf_pow_le {Z : L.Sub ι} (z : On (U ∪ ψ.sites) Z) (a : F A) (o : On (U ∪ ψ.sites)ᶜ A) : rk (Z ⊓ (ψ A).pow ι) ≤ rk Z * rk A := by
  classical
  obtain ⟨s, h⟩ : ∃ s : Finset ι, ∀ x ∈ Z, ∀ i ∉ s, x i = 0 := ⟨Set.finite_univ.toFinset, by simp⟩
  induction s using Finset.induction generalizing Z with
  | empty => simp [show Z = ⊥ from le_bot_iff.1 fun x m => by simpa [funext_iff] using h x m]
  | insert i s _ ih =>
    let f : Mat ι Unit := .pull fun _ => i
    have h₁ := ih (Z := Z ⊓ ker f) (by in_class) fun x m j n => by
      obtain rfl | e := eq_or_ne j i
      exacts [by simpa [f, funext_iff] using m.2, h x m.1 j (by simp [e, n])]
    have h₂ := rk_inf_le (Class.map _ (f := f) z) a o
    have h₃ : rk ((Z ⊓ (ψ A).pow ι).map f) ≤ rk (Z.map f ⊓ ψ A) := rk_mono <| by
      rintro _ ⟨x, m, rfl⟩
      exact ⟨⟨x, m.1, rfl⟩, by simpa [f] using mem_pow.1 m.2 i⟩
    have h₄ := rk_exact f (Z ⊓ (ψ A).pow ι)
    rw [inf_right_comm] at h₁
    linarith [congr($(rk_exact f Z) * rk A)]

variable (ψ) in
structure Layers where
  sites : Set Site
  countable : sites.Countable
  subset : ψ.sites ⊆ sites
  step : ℕ → L.Sub Unit
  anti : Antitone step
  keeps (j) : ψ.Keeps sites (step j)
  top : step 0 = ⊤
  length : ℕ
  kernel : Ω.Sub Unit
  mem : F kernel
  on : On (sites \ ψ.sites) kernel
  pos : 0 < 1 - rk kernel
  last {j} : length ≤ j → step j = ψ kernel

namespace Layers
variable (Λ : ψ.Layers) {X X' : L.Sub ι} {Y Y' : Ω.Sub ι}

def layer (j : ℕ) (X : L.Sub ι) : L.Sub ι := (Λ.step (j + 1)).pow ι ⊔ X ⊓ (Λ.step j).pow ι

def layerExcess (X X' : L.Sub ι) : ℝ := (∑ j ∈ range Λ.length, exc (Λ.layer j X) (Λ.layer j X')) / (1 - rk Λ.kernel)

@[gcongr] theorem layer_mono (j) (l : X ≤ X') : Λ.layer j X ≤ Λ.layer j X' := by unfold layer; gcongr

theorem layerExcess_nonneg : 0 ≤ Λ.layerExcess X X' := div_nonneg (sum_nonneg (by simp)) Λ.pos.le

theorem layerExcess_eq_zero_of_le (l : X ≤ X') : Λ.layerExcess X X' = 0 := by simp [layerExcess, excess_eq_zero₂.2 (Λ.layer_mono _ l)]

theorem layerExcess_le {Z Z' : L.Sub κ} (h : ∀ j, exc (Λ.layer j X) (Λ.layer j X') ≤ exc (Λ.layer j Z) (Λ.layer j Z')) : Λ.layerExcess X X' ≤ Λ.layerExcess Z Z' :=
  div_le_div_of_nonneg_right (sum_le_sum fun j _ => h j) Λ.pos.le

theorem layerExcess_le_add {Z Z' V V' : L.Sub ι} (h : ∀ j, exc (Λ.layer j X) (Λ.layer j X') ≤ exc (Λ.layer j Z) (Λ.layer j Z') + exc (Λ.layer j V) (Λ.layer j V')) :
    Λ.layerExcess X X' ≤ Λ.layerExcess Z Z' + Λ.layerExcess V V' := by
  simpa only [layerExcess, ← add_div, ← sum_add_distrib] using div_le_div_of_nonneg_right (sum_le_sum fun j _ => h j) Λ.pos.le

theorem layerExcess_triangle (X Z X' : L.Sub ι) : Λ.layerExcess X X' ≤ Λ.layerExcess X Z + Λ.layerExcess Z X' := Λ.layerExcess_le_add fun _ => excess_triangle₄ ..

theorem on_step (j) : On Λ.sites (Λ.step j) := On.mono (Λ.keeps j).on (by simp [Λ.subset])

theorem layerExcess_perm {g : Perm Site} (f : ∀ s ∈ Λ.sites, g s = s) : Λ.layerExcess (perm g X) (perm g X') = Λ.layerExcess X X' := by
  have (j) (X : L.Sub ι) : Λ.layer j (perm g X) = perm g (Λ.layer j X) := by simp [layer, On.fixed (Λ.on_step _) f]
  simp [layerExcess, this]

theorem sum_rk_layer (y : F Y) (o : On Λ.sitesᶜ Y) : ∑ j ∈ range Λ.length, (rk (Λ.layer j (ψ Y)) - rk ((Λ.step (j + 1)).pow ι)) = rk Y * (1 - rk Λ.kernel) := by
  have e (j) : rk (Λ.layer j (ψ Y)) - rk ((Λ.step (j + 1)).pow ι) = rk (ψ Y ⊓ (Λ.step j).pow ι) - rk (ψ Y ⊓ (Λ.step (j + 1)).pow ι) := by
    rw [layer, sup_comm, ← exc, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_of_le_right (a := (Λ.step j).pow ι) (by gcongr; exact Λ.anti (by simp))]
  have := Λ.on; have := Λ.subset
  have p : On ψ.sitesᶜ Y := by sites
  have q : On ψ.sitesᶜ Λ.kernel := by sites
  have : rk (ψ Y ⊓ (ψ Λ.kernel).pow ι) = rk Y * rk Λ.kernel := by
    refine le_antisymm (ψ.rk_value y p ▸ rk_inf_pow_le (ψ.on y p o) Λ.mem (by sites)) ?_
    rw [← rk_inf_pow (by sites), ← ψ.rk_value (F.inf y (F.pow Λ.mem)) (by sites), ← ψ.spec.map_pow ⟨Λ.mem, q⟩]
    exact rk_mono (ψ.spec.inf_le ⟨y, p⟩ ⟨F.pow Λ.mem, Class.pow _ q⟩)
  simp only [e]
  rw [sum_range_sub', Λ.top, Λ.last le_rfl, this]
  simp [ψ.rk_value y p, mul_sub]

theorem layerExcess_swap (y : F Y) (y' : F Y') (o : On Λ.sitesᶜ Y) (o' : On Λ.sitesᶜ Y') : Λ.layerExcess (ψ Y) (ψ Y') = Λ.layerExcess (ψ Y') (ψ Y) + (rk Y - rk Y') := by
  have a := Λ.sum_rk_layer y o
  have b := Λ.sum_rk_layer y' o'
  rw [layerExcess, layerExcess, div_add' _ _ _ Λ.pos.ne']
  simp only [excess_swap₂ (Λ.layer _ (ψ Y')), sum_sub_distrib, sum_add_distrib] at *
  congr 1; linarith

theorem layerExcess_le_excess (y : F Y) (y' : F Y') (o : On Λ.sitesᶜ Y) (o' : On Λ.sitesᶜ Y') : Λ.layerExcess (ψ Y) (ψ Y') ≤ exc Y Y' := by
  have := Λ.subset
  have l := sup_le_iff.1 (ψ.spec.sup_le (X := Y) (Y := Y') ⟨y, show On _ _ by sites⟩ ⟨y', show On _ _ by sites⟩)
  refine (Λ.layerExcess_triangle _ (ψ (Y ⊔ Y')) _).trans_eq ?_
  rw [Λ.layerExcess_eq_zero_of_le l.1, Λ.layerExcess_swap (Class.sup _ y y') y' (by sites) o', Λ.layerExcess_eq_zero_of_le l.2]; simp [exc]

theorem layerExcess_unit (b a : L.Sub Unit) : Λ.layerExcess b a = (∑ j ∈ range Λ.length, exc (Λ.step j ⊓ b) (Λ.step (j + 1) ⊔ a)) / (1 - rk Λ.kernel) := by
  have p (Q : L.Sub Unit) : Q.pow Unit = Q := by ext x; simp
  have := RankLattice.isModular (α := L.Sub Unit)
  unfold layerExcess layer
  congr 2 with j
  rw [p, p, ← Hulls.excess_inf_right_of_le₂ inf_le_left (_ ⊔ a), inf_comm _ (_ ⊔ a), sup_inf_assoc_of_le _ (Λ.anti (by simp)), exc, exc]
  congr 2; order

theorem sum_excess_step_le_layerExcess (b a : L.Sub Unit) (N) : ∑ j ∈ range N, exc (Λ.step j ⊓ b) (Λ.step (j + 1) ⊔ a) ≤ Λ.layerExcess b a * (1 - rk Λ.kernel) := by
  rw [layerExcess_unit, div_mul_cancel₀ _ Λ.pos.ne', sum_subset (range_mono (le_max_right N Λ.length))]
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (le_max_left ..)) (by simp)
  · intro j _ l
    rw [Λ.last (by grind), Λ.last (by grind), excess_eq_zero₂]; order

theorem layerExcess_factor {A' : Ω.Sub Unit} {b} (c : F C) (a : F A) (a' : F A') (oc : On U C) (oa : On U A) (d : Disjoint Λ.sites U) (o : On (Λ.sites ∪ U)ᶜ A') (l : ψ C ≤ b) :
    Λ.layerExcess (ψ C) (ψ A) * (1 - rk A') ≤ Λ.layerExcess b (ψ (A ⊔ A')) := by
  have := Λ.subset
  have s (j) := (Λ.keeps j).mono (Set.subset_union_left (t := U))
  rw [layerExcess_unit, layerExcess_unit, div_mul_eq_mul_div, sum_mul, ψ.map_sup_of_indep a a' (by sites) (by sites) (by sites)]
  refine div_le_div_of_nonneg_right (sum_le_sum fun j _ => ?_) Λ.pos.le
  rw [← ((s j).inf (keeps_value c (by sites) (On.inr oc))).excess_sup_value_eq_mul_corank ((s _).sup (keeps_value a (by sites) (On.inr oa))) a' (by sites), sup_assoc]
  gcongr

end Layers

theorem exists_layers {T : ℕ → Set Site} {C A : ℕ → Ω.Sub Unit} {n m : ℕ} (t : Pairwise fun i j => Disjoint (T i) (T j)) (u : ∀ i, Disjoint ψ.sites (T i))
    (ct : ∀ i, (T i).Countable) (c : ∀ i, F (C i)) (a : ∀ i, F (A i)) (oc : ∀ i, On (T i) (C i)) (oa : ∀ i, On (T i) (A i)) (r : ∀ i, 0 < 1 - rk (A i)) (p : 0 < n) :
    ∃ (Λ : ψ.Layers) (i : ℕ), Λ.length = m + 1 ∧ Disjoint Λ.sites (T i) ∧
      Λ.layerExcess (ψ (C i)) (ψ (A i)) / (1 - rk (A i)) ≤ m / n + exc (sorted (fun i => ψ (C i)) n m) (ψ ((range n).sup A)) / (1 - rk ((range n).sup A)) := by
  let V (i : ℕ) := ⋃ j < i, T j
  let B (i) := (range i).sup A
  let x := sorted fun i => ψ (C i)
  have v (i) : Disjoint (V i ∪ ψ.sites) (T i) := by simpa [V, u i] using fun j (l : j < i) => t l.ne
  have sub {i j} (l : j < i) : T j ⊆ V i := Set.subset_iUnion₂ (s := fun j (_ : j < i) => T j) j l
  have fB (i) : F (B i) := Class.finsetSup _ fun j _ => a j
  have oB (i) : On ψ.sitesᶜ (B i) := Class.finsetSup _ fun j _ => On.compl (oa j) (u j)
  have vB (i) : On (V i) (B i) := Class.finsetSup _ fun j l => On.mono (oa j) (sub (mem_range.1 l))
  have kB (i) := keeps_value (fB i) (oB i) (vB i)
  have kx (i j) : ψ.Keeps (V i) (x i j) := .sorted (fun j l => keeps_value (c j) (On.compl (oc j) (u j)) (On.mono (oc j) (sub l))) j
  have ind (i) : Indep (B i) (A i) := On.indep (On.inl (vB i)) (oa i) (v i)
  have sB (i) : B (i + 1) = B i ⊔ A i := by simp [B, range_add_one, sup_comm]
  have rB (i) : 1 - rk (B (i + 1)) = (1 - rk (B i)) * (1 - rk (A i)) := by rw [sB, (ind i).rk_sup]; ring
  have pB (i) : 0 < 1 - rk (B i) := by
    induction i with
    | zero => simp [B]
    | succ i h => exact rB i ▸ mul_pos h (r i)
  let σ (i j) := exc (x i j) (ψ (B i)) / (1 - rk (B i))
  have le (i j) : σ i j ≤ 1 := div_le_one_of_le₀ (by rw [exc, ψ.rk_value (fB i) (oB i)]; gcongr; exact rk_le_one _) (pB i).le
  have step (i j) : σ i (j + 1) + exc ((x i j ⊔ ψ (B i)) ⊓ ψ (C i)) (x i (j + 1) ⊔ ψ (B i) ⊔ ψ (A i)) / ((1 - rk (B i)) * (1 - rk (A i))) = σ (i + 1) (j + 1) := by
    have e : exc (x (i + 1) (j + 1)) (ψ (B (i + 1))) = exc (x i (j + 1)) (ψ (B i)) * (1 - rk (A i)) +
        exc ((x i j ⊔ ψ (B i)) ⊓ ψ (C i)) (x i (j + 1) ⊔ ψ (B i) ⊔ ψ (A i)) := by
      rw [← (kx ..).excess_sup_value_eq_mul_corank (kB i) (a i) (On.compl (oa i) (v i)), (kx ..).sup_inf (kB i) (c i) (On.compl (oc i) (v i)), sB,
        ψ.map_sup_of_indep (fB i) (a i) (oB i) (On.compl (oa i) (u i)) (ind i), exc, exc, exc, ← sup_assoc (x i _), sub_add_sub_cancel']
      congr 2; simp only [x, sorted_succ]; order
    simp only [σ]
    rw [e, rB, add_div, mul_div_mul_right _ _ (r i).ne']
  have mono : Monotone (σ · m) := monotone_nat_of_le_succ fun i => by
    obtain _ | m := m
    · exact (le ..).trans (by simp [σ, x, exc, ψ.rk_value (fB _) (oB _), (pB _).ne'])
    · exact (le_add_of_nonneg_right (div_nonneg (exc_nonneg ..) (mul_pos (pB i) (r i)).le)).trans_eq (step i m)
  obtain ⟨i, l, h⟩ : ∃ i ∈ range n, ∑ j ∈ range m, (σ (i + 1) (j + 1) - σ i (j + 1)) ≤ m / n := exists_le_of_sum_le (by simp [p.ne']) <| by
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp [mul_div_cancel₀, p.ne'])
    rw [sum_range_sub (σ · (j + 1))]
    exact (sub_le_self _ (div_nonneg (exc_nonneg ..) (pB 0).le)).trans (le ..)
  refine ⟨⟨V i ∪ ψ.sites, .union (Set.countable_iUnion fun j => Set.countable_iUnion fun _ => ct j) ψ.countable, by simp,
    fun j => (if j ≤ m then x i j else ⊥) ⊔ ψ (B i), fun j j' l => sup_le_sup_right ?_ _, fun j => Keeps.mono (.sup ?_ (kB i)) (by simp), by simp [x], m + 1, B i, fB i,
    On.inter (On.inl (vB i)) (oB i), pB i, fun l => by simp [Nat.not_le.2 l]⟩, i, rfl, v i, ?_⟩
  · split_ifs; exacts [sorted_antitone _ _ l, by omega, bot_le, bot_le]
  · split_ifs; exacts [kx .., .bot]
  rw [Layers.layerExcess_unit]
  dsimp only
  rw [div_div, sum_range_succ, add_div, sum_div]
  refine add_le_add ((sum_le_sum fun j l => ?_).trans h) (le_trans ?_ (mono (mem_range.1 l).le))
  · rw [ite_eq_left (by grind), ite_eq_left (by grind)]; linarith [step i j]
  · refine (div_le_div_of_nonneg_right ?_ (mul_pos (pB i) (r i)).le).trans_eq (mul_div_mul_right _ _ (r i).ne')
    rw [ite_eq_left le_rfl, ite_eq_right (by simp), bot_sup_eq]
    refine (excess_mono₃ inf_le_left le_rfl).trans_eq ?_
    rw [((kx ..).sup (kB i)).excess_sup_value_eq_mul_corank (kB i) (a i) (On.compl (oa i) (v i))]; simp [exc]

end RankTwoForms.Spot
