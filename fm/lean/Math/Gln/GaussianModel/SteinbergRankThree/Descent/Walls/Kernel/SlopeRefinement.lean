import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Wall
import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Slopes.WildSubsheafShadow

namespace SteinbergRankThree.Descent.Walls.Kernel
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass RankTwoForms RankTwoForms.Surf Slopes Filter

variable {K F : RankTwoForms.Ground} (e : K.Hom F) (C : (Fun F.k).Sub Unit)

scoped notation "𝔥 " A:max => dot (1, 0) (Surf.chern (RankTwoForms.Ground.S _) A)

noncomputable def loss (Z : (Fun K.k).Sub Unit) : ℝ := rk Z - rk (C ⊓ Fun.map e.emb Z)

def Reach (μ : ℝ) (A B : (Fun K.k).Sub Unit) (v : ℝ) : Prop := ∃ l, Filters A B l ∧ (∀ p ∈ l, p.slope ∈ Set.Icc (-μ) 0) ∧ total e C l id ≤ v

variable {e C} {A B D R N N' : (Fun K.k).Sub Unit} {μ t v w θ θ' d η : ℝ}

theorem loss_mono (l : A ≤ B) : loss e C A ≤ loss e C B := by unfold loss; linarith [(supermodular e C).le l]

theorem loss_nonneg (A) : 0 ≤ loss e C A := (loss_mono bot_le).trans_eq' (by simp [loss])

theorem loss_submodular (A B) : loss e C (A ⊔ B) + loss e C (A ⊓ B) ≤ loss e C A + loss e C B := by
  unfold loss; linarith [(supermodular e C).add_le A B, rk_sup_add_inf A B]

theorem Reach.mono (h : Reach e C μ A B v) (l : v ≤ w) : Reach e C μ A B w := h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.trans l⟩

theorem Reach.trans : Reach e C μ A B v → Reach e C μ B D w → Reach e C μ A D (v + w) := fun ⟨_, f, s, t⟩ ⟨_, f', s', t'⟩ =>
  ⟨_, f.add f', fun p m => (Multiset.mem_add.1 m).elim (s p) (s' p), by simpa [total] using add_le_add t t'⟩

theorem Reach.single (a : K.S.V.Subsheaf A) (b : K.S.V.Subsheaf B) (l : A ≤ B) (h : K.S.SlopeBound (1, 0) A B (-t)) (t0 : 0 ≤ t) (t1 : t ≤ μ) :
    Reach e C μ A B (t * (loss e C B - loss e C A - (rk B - rk A))) :=
  ⟨_, .single ⟨A, B, -t, a, b, l, h⟩, by simp [t0, t1], le_of_eq (by simp [total, Piece.part, loss]; ring)⟩

theorem reach_piece (a : K.S.V.Subsheaf A) (b : K.S.V.Subsheaf B) (l : A ≤ B) (m : 0 ≤ μ) (t1 : θ ≤ 1) (p : 0 < η) (hi : K.S.SlopeBound (1, 0) A B 0)
    (lo : ∀ E, K.S.V.Subsheaf E → E ≤ B → 𝔥 B - μ * rk B ≤ 𝔥 E - μ * rk E)
    (wild : ∀ E, A ≤ E → E ≤ B → loss e C B - loss e C E ≤ θ * (rk B - rk E) + d) : Reach e C μ A B ((1 - θ) * (𝔥 A - 𝔥 B) + μ * d + η) := by
  have u := sub_nonneg.2 t1
  have key {δ : ℝ} (z : 0 ≤ δ) (n : ℕ) {t E} (t0 : 0 ≤ t) (q : t + n * δ = μ) (s : K.S.V.Subsheaf E) (i : A ≤ E) (j : E ≤ B) (h : K.S.SlopeBound (1, 0) E B (-t)) :
      Reach e C μ E B ((1 - θ) * (𝔥 E - 𝔥 B + δ * (rk B - rk E)) + μ * d + t * (loss e C B - loss e C E - θ * (rk B - rk E) - d)) := by
    induction n generalizing t E with
    | zero =>
      obtain rfl : t = μ := by simpa using q
      exact (Reach.single s b j h t0 le_rfl).mono (by linear_combination (1 - θ) * (lo E s j + δ * rk_mono j))
    | succ n ih =>
      obtain ⟨Y, y, i', j', min⟩ := exists_raise s.1 b j (-(t + δ))
      refine ((Reach.single s y i' (fun _ z i j => h z i (j.trans j')) t0 (q ▸ le_add_of_nonneg_right (by positivity))).trans
        (ih (add_nonneg t0 z) (by rw [← q]; push_cast; ring) y (i.trans i') j' fun Z z i j => by linarith [(min Z z (i'.trans i) j).1])).mono ?_
      linear_combination (1 - θ) * (min E s le_rfl j).1 + δ * wild Y (i.trans i') j'
  obtain ⟨n, n0, small⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_const_div_atTop_nhds_zero_nat ((1 - θ) * μ * (rk B - rk A))).eventually (ge_mem_nhds p))).exists
  exact (key (δ := μ / n) (by positivity) n le_rfl (by field_simp; ring) a le_rfl l (by rwa [neg_zero])).mono (by linear_combination small)

variable (e C) in
structure IsStep (R : (Fun K.k).Sub Unit) (θ : ℝ) (N : (Fun K.k).Sub Unit) : Prop where
  const : K.S.V.const N
  le : N ≤ R
  min (Z) : loss e C N - θ * rk N ≤ loss e C Z - θ * rk Z

theorem exists_isStep (r : K.S.V.const R) (c : F.S.V.const C) (l : C ≤ Fun.map e.emb R) (t1 : θ ≤ 1) : ∃ N, IsStep e C R θ N := by
  suffices ∃ N, K.S.V.const N ∧ ∀ Z, rk (C ⊓ Fun.map e.emb Z) - (1 - θ) * rk Z ≤ rk (C ⊓ Fun.map e.emb N) - (1 - θ) * rk N by
    obtain ⟨N, n, h⟩ := this
    refine ⟨R ⊓ N, K.S.V.const.inf r n, inf_le_left, fun Z => ?_⟩
    have u := sub_nonneg.2 t1
    rw [loss, loss, show C ⊓ Fun.map e.emb (R ⊓ N) = C ⊓ Fun.map e.emb N by simp [← inf_assoc, l]]
    linear_combination h Z + (1 - θ) * rk_mono (inf_le_right : R ⊓ N ≤ N)
  rw [Surf.const_eq, SitedFieldEmbedding.range_apply] at c
  obtain ⟨C, rfl⟩ := c
  have f := supermodular_meanOn (Shadow.lawSupportedIn_ind C)
  have g : Supermodular (fun Z => rk (C ⊓ e.emb Z)) 0 1 := ⟨by simp, fun X Z => by simpa using f.add_le (e.emb X) (e.emb Z),
    fun l => by simpa using f.ge (e.emb.le_iff.2 l), fun l => by simpa using f.le (e.emb.le_iff.2 l)⟩
  obtain ⟨E, h⟩ := g.exists_shadow (P := fun _ => True) (by constructor <;> simp) isClosed_const
  refine ⟨Fun.const _ (E (1 - θ)), by rw [Surf.const_eq, SitedFieldEmbedding.range_apply]; exact ⟨_, rfl⟩, fun Z => ?_⟩
  obtain ⟨Z, _, rfl⟩ := exists_ultralimit_eq Z
  have q (Z : ℕ → K.k.Sub Unit) : Fun.const _ C ⊓ Fun.map e.emb (ulim _ Z) = ulim _ fun i => C ⊓ e.emb (Z i) := by simp
  rw [q, ← ulim_const_eq_ultrapowerDiagonal (X := E _), q, rk_ultralimit_eq (X := fun _ => C ⊓ e.emb (E _)) tendsto_const_nhds]
  exact le_of_tendsto' ((tendsto_rk_ultralimit _ _).sub ((tendsto_rk_ultralimit _ Z).const_mul _)) fun i => by simpa using h.max (1 - θ) (Z := Z i) trivial

theorem IsStep.mono (h : IsStep e C R θ N) (h' : IsStep e C R θ' N') (l : θ < θ') : N ≤ N' :=
  inf_eq_left.1 <| eq_of_le_of_rk_le inf_le_left <| le_of_mul_le_mul_left
    (by linear_combination h.min (N ⊓ N') + h'.min (N ⊔ N') + loss_submodular (e := e) (C := C) N N' - θ' * rk_sup_add_inf N N') (sub_pos.2 l)

end SteinbergRankThree.Descent.Walls.Kernel
