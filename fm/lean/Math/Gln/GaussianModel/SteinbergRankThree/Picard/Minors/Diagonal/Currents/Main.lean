import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.Currents.HahnBanachExtension

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Vertex Function Filter MvPolynomial
open Bundles (Alone fine)

variable [Datum] {ι κ S : Type} [MulAction (ι → Γ) S] {Z : Set (ι → G)} {g : ι → G} {R : ℕ}

def InOrbit (Z : Set (ι → G)) (x : S) (g : ι → G) (y : S) : Prop := ∃ γ : ι → Γ, γ • g ∈ Z ∧ γ • y = x

theorem inOrbit_smul (γ : ι → Γ) {x y : S} : InOrbit Z x (γ • g) (γ • y) ↔ InOrbit Z x g y :=
  (Equiv.mulRight γ).exists_congr (by simp [mul_smul])

variable [Fintype ι] [Fintype κ] [DecidableEq κ] [Nonempty κ] {χ : Poly ι →ₗ[ℝ] ℝ}

open scoped Classical

theorem measurable_inOrbit (m : MeasurableSet Z) (x y : S) : Measurable (InOrbit Z x · y) := by
  lamination_instances (ι → Hs) (ι → Γ) (ι → G)
  exact .exists fun γ => .and (m.mem.comp (measurable_const_smul γ)) measurable_const

omit [Fintype ι] in
theorem Admissible.restrict {F : (ι → G) → S → ℝ} (h : Admissible F) {p : (ι → G) → S → Prop} [∀ g y, Decidable (p g y)]
    (i : ∀ (γ : ι → Γ) g y, p (γ • g) (γ • y) ↔ p g y) (m : ∀ y, Measurable (p · y)) : Admissible fun g y => if p g y then F g y else 0 :=
  ⟨by simp [i, h.smul], fun y => .ite (m y).setOf (h.measurable y) measurable_const, fun y => (h.bounded y).imp fun C b g => by have := b g; grind⟩

theorem Admissible.eq_zero {F : (ι → G) → S → ℝ} (h : Admissible F) (B : ((ι → G) → S → ℝ) →ₗ[ℝ] ℝ) {c : ℝ} {C} (cpt : IsCompact C) {Y : Finset S}
    (b : ∀ F : (ι → G) → S → ℝ, ∀ t ≥ 0, (∀ g ∈ C, ∀ y ∈ Y, |F g y| ≤ t) → |B F| ≤ c * t)
    (k : ∀ x : S, ∀ᶠ Z in fine _, ∀ W ⊆ Z, MeasurableSet W → B (fun g y => if InOrbit W x g y then 1 else 0) = 0) : B F = 0 := by
  choose n Z _ cover k using fun x => Bundles.exists_fine_partition (k x) cpt .rfl cpt.measurableSet
  have one (x j) {F : (ι → G) → S → ℝ} (h : Admissible F) : B (fun g y => if InOrbit (Z x j) x g y then F g y else 0) = 0 := by
    set F' := fun g y => if InOrbit (Z x j) x g y then F g y else 0
    suffices ∀ t, |t * B F'| ≤ c by by_contra z; have := this ((c + 1) / B F'); rw [div_mul_cancel₀ _ z] at this; grind
    intro t; obtain ⟨N, l⟩ := h.bounded x
    have e (i g y) : InOrbit (Z x j ∩ {g | ⌊t * F g x⌋ = i}) x g y ↔ InOrbit (Z x j) x g y ∧ ⌊t * F g y⌋ = i := by
      rw [InOrbit, InOrbit, ← exists_and_right]; exact exists_congr fun γ => by have := h.smul γ g y; grind
    have z (i : ℤ) := (k x j).2.2 (Z x j ∩ {g | ⌊t * F g x⌋ = i}) Set.inter_subset_left
      ((k x j).1.inter (((h.measurable x).const_mul t).floor (measurableSet_singleton i)))
    have := b (t • F' - ∑ i ∈ .Icc ⌊-(|t| * N)⌋ ⌊|t| * N⌋, (i : ℝ) • fun g y => if InOrbit (Z x j ∩ {g | ⌊t * F g x⌋ = i}) x g y then 1 else 0) 1 zero_le_one
      fun g _ y _ => by
        by_cases m : InOrbit (Z x j) x g y <;> simp [F', e, m]
        obtain ⟨γ, -, rfl⟩ := m
        obtain ⟨u, v⟩ := abs_le.1 (show |t * F g y| ≤ |t| * N by grw [abs_mul, ← l (γ • g), h.smul])
        simp [Int.floor_mono u, Int.floor_mono v, Int.abs_fract, (Int.fract_lt_one _).le]
    simpa only [map_sub, map_sum, map_smul, z, smul_zero, Finset.sum_const_zero, sub_zero, mul_one, smul_eq_mul, mul_zero] using this
  have all (J : Finset (Σ x, Fin (n x))) (z : ∀ g ∈ C, ∀ y ∈ Y, (∀ j ∈ J, ¬InOrbit (Z j.1 j.2) j.1 g y) → F g y = 0) : B F = 0 := by
    induction J using Finset.cons_induction generalizing F with
    | empty => simpa using b F 0 le_rfl (by simpa using z)
    | cons j J _ ih =>
      convert congr($(one j.1 j.2 h) + $(ih (h.restrict (by simp [inOrbit_smul]) fun y => (measurable_inOrbit (k j.1 j.2).1 j.1 y).not)
        fun g a y b n => ite_eq_right_iff.2 fun m => z g a y b ((Finset.forall_mem_cons ..).2 ⟨m, n⟩))) using 1
      · rw [← map_add]; congr 1; ext; simp only [Pi.add_apply]; grind
      · simp
  refine all (Y.sigma fun _ => .univ) fun g a y b n => ?_
  obtain ⟨j, m⟩ := Set.mem_iUnion.1 ((cover y).ge a)
  exact (n ⟨y, j⟩ (by simpa) ⟨1, by simpa⟩).elim

namespace Mesh

variable {M : Mesh ι} {v : Corner ι}

theorem orbitSum_hat (a : Alone (ι → Hs) (ι → Γ) R Z) {x} (w : M.Within x R) {z} (m : z ∈ v.star) :
    orbitSum Z (M.hat x) g z = ∑ y ∈ M.around v, if InOrbit Z x g y then M.hat y (pos ∘ z) else 0 := by
  have e (γ : ι → Γ) (y) : M.hat (γ • y) (pos ∘ (γ • z)) = M.hat y (pos ∘ z) := by rw [pos_comp_smul, M.smul]
  by_cases! h : ∃ γ : ι → Γ, γ • g ∈ Z ∧ M.hat x (pos ∘ (γ • z)) ≠ 0
  · obtain ⟨γ, i, n⟩ := h
    have u (δ : ι → Γ) (j : δ • g ∈ Z) (k : M.hat x (pos ∘ (δ • z)) ≠ 0) : δ = γ :=
      mul_inv_eq_one.1 (a _ _ i (by simpa [mul_smul]) _ (w.mem n) (by simpa [mul_smul] using w.mem k))
    obtain ⟨x, rfl⟩ := MulAction.surjective γ x
    rw [orbitSum, finsum_eq_single _ γ (by grind), Finset.sum_eq_single_of_mem x (M.mem_around.2 ⟨_, m, e γ x ▸ n⟩), ite_eq_left i, ite_eq_left ⟨γ, i, rfl⟩, e]
    exact fun y _ d => ite_eq_right_iff.2 fun ⟨δ, j, k⟩ => by_contra fun n => d (by simpa [u δ j (by rwa [← k, e])] using k)
  · exact (finsum_eq_zero_of_forall_eq_zero fun γ => ite_eq_right_iff.2 (h γ)).trans
      (Finset.sum_eq_zero fun y _ => ite_eq_right_iff.2 fun ⟨γ, i, k⟩ => by rw [← e γ, k, h γ i]).symm

omit [Fintype κ] [DecidableEq κ] in
theorem inOrbit_iff (a : Alone (ι → Hs) (ι → Γ) R Z) {x y : κ → Pt ι} (w : ∀ k, M.Within (x k) R) (m : ∀ k, y k ∈ M.around v) :
    InOrbit Z x g y ↔ ∀ k, InOrbit Z (x k) g (y k) := by
  refine ⟨fun h k => h.imp fun _ => .imp_right (congrFun · k), fun h => ?_⟩
  choose γ i e using h; obtain ⟨j⟩ := ‹Nonempty κ›
  obtain ⟨z, s, -⟩ := pos_surjective.comp_left.exists.1 (M.mem_around.1 (m j))
  have r (k) : γ k • z ∈ region (ι → Hs) R :=
    w k _ (e k ▸ M.smul_mem_around (γ k) (m k)) (show Corner.Sees _ _ by rw [pos_comp_smul]; simpa [Corner.Sees] using s)
  refine ⟨γ j, i j, funext fun k => ?_⟩
  rw [← e, show γ k = γ j from mul_inv_eq_one.1 (a _ _ (i j) (by simpa [mul_smul] using i k) _ (r j) (by simpa [mul_smul] using r k))]; rfl

end Mesh

theorem IsCycle.fine_orbit (h : IsCycle χ) (M : Mesh ι) (x : κ → Pt ι) : ∀ᶠ Z in fine _, ∀ W ⊆ Z, MeasurableSet W →
    ∃ p, χ p = 0 ∧ M.Represents p fun g _ y => if InOrbit W x g y then 1 else 0 := by
  obtain ⟨R, w⟩ := (eventually_all.2 fun k => M.eventually_within (x k)).exists
  refine Bundles.fine_of_compact fun C c => (Bundles.fine_alone (ι → Hs) (ι → Γ) _ R).mono fun Z a s W l m => ?_
  replace a : Alone (ι → Hs) (ι → Γ) R W := fun γ g i j => a γ g (l i) (l j)
  choose μ ν like has using fun k => (M.isPiecewiseLinear₂ (x k)).exists_orbit (fun _ => (w k).mem) m c (l.trans s)
  refine ⟨∏ k, (X (μ k) - X (ν k)), ?_, fun o => ?_⟩
  · obtain ⟨j⟩ := ‹Nonempty κ›; rw [Fintype.prod_eq_mul_prod_compl j, sub_mul, map_sub, h.vertical (like j), sub_self]
  have ev (p : (ι → G) → Prop) : ∀ᶠ g in o.𝒰, p g ↔ ∀ᶠ g in o.𝒰, p g := by
    by_cases h : ∀ᶠ g in o.𝒰, p g <;> simp only [h, iff_true, iff_false, Ultrafilter.eventually_not, not_false_eq_true]
  refine ⟨fun y => if ∀ᶠ g in o.𝒰, InOrbit W x g y then 1 else 0, fun y => (ev _).mono fun _ e => if_congr e rfl rfl, ?_⟩
  let q (k y) : ℚ := if ∀ᶠ g in o.𝒰, InOrbit W (x k) g y then 1 else 0
  have e (k) : o.res (X (μ k) - X (ν k)) = o.linear M (q k ·) := by
    rw [o.linear_apply, ← o.cl_sum]; refine (o.cl_eq (has k o _ ?_)).symm
    filter_upwards [(M.around o.v).eventually_all.2 fun y _ => ev (InOrbit W (x k) · y)] with g e z s
    rw [M.orbitSum_hat a (w k) s]; exact Finset.sum_congr rfl fun y m => by simp only [q, e y m]; split <;> simp
  simp only [map_prod, e, ← o.kernel_pure, o.kernel_eq]
  refine Finset.sum_congr rfl fun y m => ?_
  simp only [M.inOrbit_iff a w (Fintype.mem_piFinset.1 m), eventually_all, ← Rat.cast_prod, q, Fintype.prod_boole]; split <;> simp

theorem IsCycle.exists_current (h : IsCycle χ) (M : Mesh ι) : ∃ B : Current κ M, ∀ (p : Poly ι) (F : Kernel ι κ),
    (∀ o : Germ ι, ∃ F₀, (∀ x, ∀ᶠ g in o.𝒰, F g o.v x = F₀ x) ∧ o.res p = o.kernel M F₀) → B.map F = χ p := by
  obtain ⟨B, r, n, c, C, S, cpt, b⟩ := h.bounded.exists_map κ M
  refine ⟨⟨B, n _, fun a => ?_, _, S, fun F h => b F 1 zero_le_one fun g _ => h g⟩, r⟩
  exact a.eq_zero (B ∘ₗ ⟨⟨fun F g _ => F g, fun _ _ => rfl⟩, fun _ _ => rfl⟩) cpt (Y := S.image (·.2))
    (fun F t t0 h => b _ t t0 fun g m s i => h g m _ (Finset.mem_image_of_mem _ i))
    fun x => (h.fine_orbit M x).mono fun Z h W l m => let ⟨p, z, e⟩ := h W l m; (r p _ e).trans z

end SteinbergRankThree.Picard.Minors
