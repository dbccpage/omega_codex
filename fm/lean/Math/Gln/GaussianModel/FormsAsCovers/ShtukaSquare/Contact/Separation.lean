import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Contact.Faithful
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Contact.FrameContinuity

noncomputable section

namespace FormsAsCovers.Blur.Contact

open Grand GaussianFoundations.Galois Maass Filter Topology Far 𝔸
open GaussianFoundations hiding red
open GaussianFoundations.Laurent (lin)
open QuaternionForms (VField)
open Grand.Sht (act)

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] {ε : ℝ} {A : Set (linearGL n)} (X Y : (Sht (matrices L) n).Sub Unit)

def overlap (g : linearGL n) : ℝ := rk (X ⊓ act _ g.1 X) / rk X

theorem overlap_mem (g) : overlap X g ∈ Set.Icc 0 1 := ⟨div_nonneg (rk_nonneg _) (rk_nonneg _), div_le_one_of_le₀ (rk_mono inf_le_left) (rk_nonneg _)⟩
theorem continuous_overlap : Continuous (overlap X) := by have := Sht.continuous_act X; unfold overlap; fun_prop

variable {X Y}

theorem exists_overlap_mul (p : 0 < rk X) (q : 0 < rk Y) : ∃ Z : (Sht (matrices L) n).Sub Unit, 0 < rk Z ∧ ∀ g, overlap Z g = overlap X g * overlap Y g := by
  obtain ⟨S, c, x, y⟩ := Site.exists_large ((eventually_on X).and (eventually_on Y))
  obtain ⟨σ, f⟩ := (eventually_isFresh (A := Unit) c).exists
  have y : On Sᶜ (perm (σ ()) Y) := On.compl (On.image y _) (f.disjoint ())
  have r {X Y : (Sht (matrices L) n).Sub Unit} (x : On S X) (y : On Sᶜ Y) : rk (X ⊓ Y) = rk X * rk Y := (On.indep_compl x y).rk_inf
  refine ⟨X ⊓ perm (σ ()) Y, by rw [r x y, Emb.rk_eq]; positivity, fun g => ?_⟩
  rw [overlap, Hom.map_inf, inf_inf_inf_comm, r x y, r (Class.inf _ x (SitedFieldEmbedding.on _ x)) (Class.inf _ y (SitedFieldEmbedding.on _ y)), SitedFieldEmbedding.map_perm, ← Hom.map_inf, Emb.rk_eq,
    Emb.rk_eq, mul_div_mul_comm]; rfl

theorem exists_overlap_lt (c : IsCompact A) (h : ∀ g ∈ A, ¬Trivial L g.1) (p : 0 < ε) : ∃ X : (Sht (matrices L) n).Sub Unit, 0 < rk X ∧ ∀ g ∈ A, overlap X g < ε := by
  refine c.induction_on ⟨⊤, by simp⟩ (fun _ _ l ⟨X, p, h⟩ => ⟨X, p, fun g m => h g (l m)⟩) (fun _ _ ⟨X, p, h⟩ ⟨Y, q, k⟩ => ?_) fun g m => ?_
  · obtain ⟨Z, z, e⟩ := exists_overlap_mul p q
    refine ⟨Z, z, fun g m => e g ▸ m.elim (fun m => lt_of_le_of_lt ?_ (h g m)) fun m => lt_of_le_of_lt ?_ (k g m)⟩
    exacts [mul_le_of_le_one_right (overlap_mem ..).1 (overlap_mem ..).2, mul_le_of_le_one_left (overlap_mem ..).1 (overlap_mem ..).2]
  obtain ⟨X, ne⟩ := not_forall.1 (h g m)
  have lt : rk (X ⊓ act _ g.1 X) < rk X := rk_strictMono (inf_lt_left.2 fun l => ne (eq_of_le_of_rk_le l (Emb.rk_eq ..).le).symm)
  have pos := (rk_nonneg _).trans_lt lt
  obtain ⟨k, l⟩ := exists_pow_lt_of_lt_one p ((div_lt_one pos).2 lt)
  obtain ⟨Y, q, le⟩ : ∃ Y : (Sht (matrices L) n).Sub Unit, 0 < rk Y ∧ overlap Y g ≤ overlap X g ^ k := k.rec ⟨X, pos, by simpa using (overlap_mem X g).2⟩
    fun k ⟨Y, q, l⟩ => (exists_overlap_mul q pos).imp fun Z ⟨z, e⟩ => ⟨z, by rw [e, pow_succ]; exact mul_le_mul_of_nonneg_right l (overlap_mem ..).1⟩
  exact ⟨_, mem_nhdsWithin_of_mem_nhds (((continuous_overlap Y).tendsto g).eventually_lt_const (le.trans_lt l)), Y, q, fun _ => id⟩

variable [NeZero n]

theorem separation (c : IsCompact A) (h : ∀ g ∈ A, ¬Trivial L g.1) (p : 0 < ε) : ∃ X : (Sht (matrices L) n).Sub Unit, 0 < rk X ∧ ∃ N ∈ 𝓝 (1 : linearGL n), ∃ θ₀,
    ∀ (E : Type) [VField E] (y x : SitedFieldEmbedding (Sht (matrices L) n) (lin E)), IsContact y x →
      (∀ g ∈ N, exc (red θ₀ (y (act _ g.1 X))) (red θ₀ (x X)) ≤ ε * rk X) ∧ ∀ g ∈ A, ∀ θ, (1 - ε) * rk X ≤ exc (red θ (y (act _ g.1 X))) (red θ (x X)) := by
  obtain ⟨X, pos, far⟩ := exists_overlap_lt c h (half_pos p)
  have q : 0 < ε / 2 * rk X := by positivity
  obtain ⟨θ₀, small⟩ := (eventually_modulus_lt X q).exists
  refine ⟨X, pos, _, (Sht.continuous_act X).tendsto' 1 X (by simp) (Metric.ball_mem_nhds _ q), θ₀, fun E _ y x k => ⟨fun g (m : dist _ _ < _) => ?_, fun g m θ => ?_⟩⟩
  · grw [excess_le_dist₂, dist_triangle _ (red θ₀ (y X)), k.left.dist_eq, k.dist_le]; linarith
  · obtain ⟨η, l, small⟩ := ((tendsto_shallow.eventually_le_const θ.2).and (eventually_modulus_lt X q)).exists
    have := excess_triangle₄ (red η (y (act _ g.1 X))) (red η (x X)) (red η (y X))
    rw [k.left η, excess_eq_rank_sub_rank_inf₂, Emb.rk_eq, inf_comm] at this
    linarith [excess_reduction_mono (y (act _ g.1 X)) (x X) (show η ≤ θ from l), (excess_le_dist₂ ..).trans (k.symm.dist_le η X), (div_lt_iff₀ pos).1 (far g m)]

theorem frame_congruence {U} (m : U ∈ (Sht.line (matrices L) n).frames) (α : Profile (FarGroup n)) (p : 0 < ε) :
    ∀ᶠ θ in shallow, ∀ (E : Type) [VField E] (y x : SitedFieldEmbedding (Sht (matrices L) n) (lin E)), IsContact y x → ∀ g u, absDet g = 1 →
      dist (red θ (y (act _ g (U.K (α.about u))))) (red θ (x (act _ g (U.K (α.about u))))) ≤ ε :=
  (modulus_frame m α p).mono fun θ l _ _ _ _ h _ u d => (h.dist_le θ _).trans ((modulus_act _ d).trans_le (l u))

theorem diagonal_congruence {U} (m : U ∈ (Sht.line (matrices L) n).frames) (α : Profile (FarGroup n)) (J : Type) [Fintype J] (p : 0 < ε) :
    ∀ᶠ θ in shallow, ∀ (E : Type) [VField E] (y x : SitedFieldEmbedding (Sht (matrices L) n) (lin E)), IsContact y x → ∀ (u : J → _) (B : J → _) D,
      (∀ i, D ≤ U.K (α.about (u i)) ⊔ B i) → exc (red θ (x D)) (Finset.univ.inf fun i => red θ (y (U.K (α.about (u i))) ⊔ x (B i))) < ε := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt p (Fintype.card J)
  refine (modulus_frame m α d).mono fun θ l E _ y x h u B D le => ((excess_inf_le_sum₂ ..).trans (Finset.sum_le_card_nsmul _ _ δ fun i _ => ?_)).trans_lt (by simpa)
  have sup := dist_eq_zero.1 (((red θ).dist_sup_eq_loss ..).trans (h.right.loss (U.K (α.about (u i))) (B i)))
  grw [(red θ).mono (x.mono (le i)), Hom.map_sup, sup, ← Lax.sup_le, excess_sup_sup, excess_self₃, add_zero, excess_le_dist₂, h.symm.dist_le, l]

end FormsAsCovers.Blur.Contact
