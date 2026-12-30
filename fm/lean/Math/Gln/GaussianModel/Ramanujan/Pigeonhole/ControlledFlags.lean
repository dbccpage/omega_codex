import Gln.GaussianModel.Ramanujan.Pigeonhole.GateMaps
import Gln.GaussianModel.Ramanujan.Pigeonhole.Width

noncomputable section
namespace RamanujanBound
open GaussianFoundations Lin.Sub Function Finset Pigeon MeasureTheory
open scoped BigOperators

variable {L : Lin} [Ranked L] {ι κ γ σ : Type} [Finite ι] [Finite κ] [Fintype γ]

theorem pair_of_pi {y z : GaussianFoundations.Flag (L.Sub (γ × ι))} {y' z' : γ → GaussianFoundations.Flag (L.Sub ι)} (h : ∀ t, y t = .pi (y' · t))
    (k : ∀ t, z t = .pi (z' · t)) : y.pair z = ∑ g, (y' g).pair (z' g) := by
  have m (X : γ → L.Sub ι) : y.meanOn (.pi X) = ∑ g, (y' g).meanOn (X g) :=
    (y.integrates_meanOn _).unique (.sum _ fun g => (y' g).integrates_meanOn _) fun t => by
      rw [h, show Lin.Sub.pi (y' · t) ⊓ .pi X = .pi fun g => y' g t ⊓ X g by ext; simp [forall_and]]; split <;> simp
  have e : y.mean = ∑ g, (y' g).mean := by simpa [show Lin.Sub.pi (fun _ : γ => (⊤ : L.Sub ι)) = ⊤ by ext; simp] using m fun _ => ⊤
  exact (y.integrates_pair z).unique (.sum _ fun g => (y' g).integrates_pair _) fun t => by rw [k, m, e]; split <;> simp

theorem normalisedDist_of_pi {y z : GaussianFoundations.Flag (L.Sub (γ × ι))} {y' z' : γ → GaussianFoundations.Flag (L.Sub ι)} (h : ∀ t, y t = .pi (y' · t))
    (k : ∀ t, z t = .pi (z' · t)) : normalisedDist y z ^ 2 = 𝔼 g, normalisedDist (y' g) (z' g) ^ 2 := by
  simp only [normalisedDist_sq, Flag.d2_sq, ← Flag.pair_self, pair_of_pi h h, pair_of_pi h k, pair_of_pi k k, expect_eq_sum_div_card, ← sum_div,
    sum_add_distrib, sum_sub_distrib, mul_sum, div_div]
  simp [mul_comm]

theorem width_rep_eq_expect (y : GaussianFoundations.Flag (L.Sub ι)) (f : γ × ι → ℝ) : wid (rep γ y) f = 𝔼 g, wid y fun i => f (g, i) := by
  have e (f : γ × ι → ℝ) : (rep γ y).pair (obs f) = ∑ g, y.pair (obs fun i => f (g, i)) := pair_of_pi (fun _ => rfl) fun t => by ext; simp
  simp only [wid, e, expect_eq_sum_div_card, ← sum_div, sum_add_distrib, sum_neg_distrib, div_div, Pi.neg_def]
  simp [mul_comm]

theorem exists_centre [Complete L] [Nonempty γ] (y : γ → GaussianFoundations.Flag (L.Sub ι)) :
    ∃ b, ∀ z, 𝔼 g, normalisedDist (y g) b ^ 2 + normalisedDist b z ^ 2 ≤ 𝔼 g, normalisedDist (y g) z ^ 2 := by
  let _ : MeasurableSpace γ := ⊤
  refine ⟨Flag.bary (PMF.uniformOfFintype γ).toMeasure y, fun z => ?_⟩
  simp only [normalisedDist_sq, ← expect_div, ← add_div]; gcongr
  simpa [PMF.integral_eq_sum, expect_eq_sum_div_card, sum_div, inv_mul_eq_div] using
    (Flag.Random.of_finite (μ := (PMF.uniformOfFintype γ).toMeasure) (y := y)).variance z

namespace Pigeon

theorem exists_products {M : Type} [Monoid M] [Fintype σ] [DecidableEq σ] (g : σ → M) (c : ∀ i j, Commute (g i) (g j)) (s : ∀ j, g j * g j = 1) :
    ∃ G : (σ → Bool) → M, (∀ w, G w ∈ Submonoid.closure (.range g)) ∧ (∀ w, G w * G w = 1) ∧ ∀ w j, G (update w j (!w j)) = G w * g j := by
  let N := Submonoid.closure (.range g)
  have := Submonoid.isMulCommutative_closure M (s := .range g) (by rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _; exact c i j)
  let _ : CommMonoid N := { mul_comm := mul_comm' }
  let h (j : σ) (b : Bool) : N := if b then ⟨g j, Submonoid.subset_closure ⟨j, rfl⟩⟩ else 1
  have q (j b) : h j b * h j b = 1 := by cases b <;> simp [h, s]
  refine ⟨fun w => (∏ j, h j (w j) : N), fun _ => Subtype.prop _, fun w => ?_, fun w j => ?_⟩
  · simp [← Submonoid.coe_mul, ← prod_mul_distrib, q]
  · refine congrArg Subtype.val (?_ : _ = (∏ j, h j (w j)) * h j true)
    rw [← Fintype.prod_ite_eq' j (h · true), ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases e : i = j
    · subst e; ext; cases w i <;> simp [h, s]
    · simp [e]

def Keeps (X : L.Sub ι) (g : (κ → L.M) → κ → L.M) : Prop := ∀ x : κ → ι → L.M, (∀ k, x k ∈ X) → ∀ k, (fun a => g (x · a) k) ∈ X

end Pigeon

namespace HardFlag
variable {K : ℝ} {n : ℕ} (H : HardFlag L K n)

theorem still_rep [Nonempty κ] (ρ : κ → Equiv.Perm H.σ) :
    normalisedDist (rep (H.σ → Bool) (rep κ H.ν)) (move (question fun p => H.π p.2 * ρ p.1) (rep _ (rep κ H.ν))) ≤ K / √n := by
  have := H.still
  rw [← normalisedDist_rep (κ := κ), ← normalisedDist_move (κ := (H.σ → Bool) × κ × H.α) _ _ ⟨fun p => (p.2.1 ∘ ρ p.1, p.1, p.2.2),
    fun p => (p.2.1, p.1 ∘ (ρ p.2.1).symm, p.2.2), fun _ => by simp [comp_def], fun _ => by simp [comp_def]⟩] at this
  convert this using 2 <;> ext t x <;> simp only [move_apply, rep_apply, mem_reindex, mem_right] <;> rw [forall_comm]
  · exact forall_congr' fun k => ((ρ k).symm.arrowCongr (.refl Bool)).surjective.forall
  · rfl

abbrev uniform : HardFlag L K n where
  σ := H.σ
  α := Equiv.Perm H.σ × H.α
  π p := H.π p.2 * p.1
  ν := rep _ H.ν
  word := H.word
  bdd := H.bdd.map _
  norm_le := by rw [← rep_zero, normalisedDist_rep]; exact H.norm_le
  still := H.still_rep id
  wide := by
    simp only [width_rep_eq_expect]; rw [expect_comm]
    refine le_expect univ_nonempty fun ρ _ => H.wide.trans_eq (Fintype.expect_equiv (ρ.symm.arrowCongr (.refl _)) _ _ fun ξ => ?_)
    unfold matchSum; congr! 3
    exact (Equiv.sum_comp ρ _).symm

def IsUniform : Prop := ∀ f : Equiv.Perm H.σ → ℝ, 𝔼 a, f (H.π a) = 𝔼 π, f π

theorem isUniform_uniform : H.uniform.IsUniform := fun f => by
  change 𝔼 p : Equiv.Perm H.σ × H.α, f (H.π p.2 * p.1) = _
  rw [← univ_product_univ, expect_product, expect_comm]
  exact (expect_congr rfl fun a _ => Fintype.expect_equiv (.mulLeft (H.π a)) _ f fun _ => rfl).trans (Fintype.expect_const _)

theorem control [Nonempty κ] {P : Class L} {G : (H.σ → Bool) → (κ → L.M) → κ → L.M} (l : ∀ w, Lawful P (G w)) (s : ∀ w, Involutive (G w))
    (k : ∀ w t, Keeps (H.ν t) (G w)) : ∃ y : (H.σ → Bool) → GaussianFoundations.Flag (L.Sub (κ × H.α)), 𝔼 w, normalisedDist (y w) (rep κ H.ν) ^ 2 ≤ (2 * K / √n) ^ 2 ∧
      ∀ w t x, x ∈ y w t ↔ ∀ k, (fun a => G (w ∘ (H.π a).symm) (fun k => x (k, a)) k) ∈ H.ν t := by
  have lw (w : H.σ → Bool) := Lawful.pi (fun p : κ × H.α => (l (w ∘ (H.π p.2).symm)).comp (.pull (·, p.2))) Prod.fst
  have lC := Lawful.pi (fun p : (H.σ → Bool) × κ × H.α => (l p.1).comp (.pull (p.1, ·, p.2.2))) (·.2.1)
  have e := lC.isEmb (Involutive.bijective fun x => funext fun p => congrFun (s _ fun k => x (p.1, k, p.2.2)) p.2.1)
  refine ⟨fun w => (rep κ H.ν).map ((lw w).toMap (Involutive.bijective fun x => funext fun p => congrFun (s _ fun k => x (k, p.2)) p.1)), ?_, by simp⟩
  have q := H.still_rep fun _ : κ => 1
  set Q := question fun p : κ × H.α => H.π p.2 * 1
  set ν := rep (H.σ → Bool) (rep κ H.ν)
  set C := lC.toMap _
  have f : ν = ν.map C := Flag.eq_of_le_of_mean_le (fun t x m => by
    simpa [C, ν] using fun w => k w t (fun k a => x (w, k, a)) (mem_right.1 (mem_right.1 m w))) (e.mean ν).le
  rw [← normalisedDist_of_pi (y := move Q ((move Q.symm ν).map C)) (z := ν) (fun t => ?_) fun _ => rfl]
  · refine pow_le_pow_left₀ (by simp) ((normalisedDist_triangle _ (move Q (ν.map C)) _).trans ?_) 2
    rw [normalisedDist_move, normalisedDist_map _ _ e, ← f, ← normalisedDist_move _ _ Q, move_move, Q.symm_trans_self, move_refl, normalisedDist_comm _ ν, mul_div_assoc]
    linarith
  · ext x; simp [C, ν, Q, comp_def]

def inSlot (g : H.σ → (κ → L.M) → κ → L.M) (i : H.σ) (x : κ × H.α → L.M) (p : κ × H.α) : L.M := g (H.π p.2 i) (fun k => x (k, p.2)) p.1

theorem lawful_inSlot {P : Class L} {g : H.σ → (κ → L.M) → κ → L.M} (l : ∀ j, Lawful P (g j)) (i) : Lawful P (H.inSlot g i) :=
  Lawful.pi (fun p : κ × H.α => (l (H.π p.2 i)).comp (.pull (·, p.2))) Prod.fst

omit [Finite κ] in
theorem involutive_inSlot {g : H.σ → (κ → L.M) → κ → L.M} (s : ∀ j, Involutive (g j)) (i) : Involutive (H.inSlot g i) :=
  fun x => funext fun p => congrFun (s _ fun k => x (k, p.2)) p.1

theorem exists_fixed [Complete L] [Nonempty κ] {P : Class L} {g : H.σ → (κ → L.M) → κ → L.M} (l : ∀ j, Lawful P (g j))
    (s : ∀ j, Involutive (g j)) (c : ∀ i j x, g i (g j x) = g j (g i x)) (k : ∀ j t, Keeps (H.ν t) (g j)) :
    ∃ z, normalisedDist (rep κ H.ν) z ≤ 2 * K / √n ∧ ∀ i, z.map ((H.lawful_inSlot l i).toMap (H.involutive_inSlot s i).bijective) = z := by
  obtain ⟨G, m, q, u⟩ := exists_products (M := Function.End (κ → L.M)) g (fun i j => funext (c i j)) fun j => funext (s j)
  have good (w) : Lawful P (G w) ∧ ∀ t, Keeps (H.ν t) (G w) := by
    refine Submonoid.closure_induction (motive := fun (f : Function.End (κ → L.M)) _ => Lawful P f ∧ ∀ t, Keeps (H.ν t) f) ?_ ?_ ?_ (m w)
    · rintro _ ⟨j, rfl⟩; exact ⟨l j, k j⟩
    · exact ⟨.pull id, fun _ _ h => h⟩
    · exact fun f g _ _ a b => ⟨a.1.comp b.1, fun t x h => a.2 t _ (b.2 t x h)⟩
  obtain ⟨y, d, e⟩ := H.control (G := G) (fun w => (good w).1) (fun w => congrFun (q w)) fun w => (good w).2
  obtain ⟨z, v⟩ := exists_centre y
  have := (normalisedDist_nonneg ..).trans H.still
  refine ⟨z, le_of_sq_le_sq ?_ (by rw [mul_div_assoc]; positivity), fun i => ?_⟩
  · rw [normalisedDist_comm]; exact le_of_add_le_of_nonneg_right ((v _).trans d) (expect_nonneg fun _ _ => sq_nonneg _)
  have emb := (H.lawful_inSlot l i).isEmb (H.involutive_inSlot s i).bijective
  set f := (H.lawful_inSlot l i).toMap _
  have flip (w) : y (update w i (!w i)) = (y w).map f := by
    ext t x
    have eq (a) : G (update w i (!w i) ∘ (H.π a).symm) = fun x => G (w ∘ (H.π a).symm) (g (H.π a i) x) :=
      .trans (by simp [update_comp_equiv]) (u ..)
    simp [e, f, eq, inSlot]
  have := v (z.map f)
  rw [← Fintype.expect_bijective (fun w : H.σ → Bool => update w i (!w i)) (Involutive.bijective fun w => by simp)
    (fun w => normalisedDist (y w) z ^ 2) (fun w => normalisedDist (y w) (z.map f) ^ 2) fun w => by rw [flip, normalisedDist_map _ _ emb]] at this
  exact (Flag.d2_eq_zero.1 (by rw [d2_eq_normalisedDist, (sq_nonpos_iff _).1 (nonpos_of_add_le_right this), mul_zero])).symm

end HardFlag
end RamanujanBound
