import Gln.GaussianModel.RankTwo.Heights.Frames.Links.NearlyAgreeingLattices

noncomputable section
namespace RankTwoForms.Heights.Space
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Set

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {N N' M : Space K P} {v : Weight P} [v.IsMean] {A : P → K.Sub Unit} {m : P → ℝ}
  {X X' : K.Mod Unit} {R : K.Sub Unit} {H η ε ζ ξ c d μ : ℝ}

theorem Carries.lenHull_le (h : N.Carries N' v A H η) (n : N'.Valid) (k : ∀ z, N.kernel z ⊔ N'.kernel z ≤ A z) (i : X ≤ N.lat) (i' : X' ≤ N'.lat)
    (p : 0 ≤ H) (o : ∀ z, m z ∈ Icc 0 H) (l : 0 ≤ μ) :
    v.lenHull μ X' (N'.vanish m) ≤ v.lenHull μ X (N.vanish m) + (len X' (X ⊔ N.null N' R H) + μ * (H * (η * N'.rank + v.share A R))) := by
  have b := Bdd.of_mem o
  have w : X' ≲ N.null N' R H := within_null' i'
  refine sub_le_iff_le_add.1 <| v.le_lenHull fun J j u => ?_
  have h₁ := v.lenHull_le_inf μ X' (N'.vanish m) (J ⊔ N.null N' R H)
  have h₂ := h.lenShare_le n k (j.trans i) (inf_le_left.trans i') (inf_le_right : X' ⊓ (J ⊔ N.null N' R H) ≤ _) p o
  linarith [mul_le_mul_of_nonneg_left h₂ l, len_triangle X' (X ⊔ N.null N' R H) (J ⊔ N.null N' R H), len_sup_right X J (N.null N' R H)]

theorem Carries.fills (h : N'.Carries N v A H η) (n : N.Valid) (k : ∀ z, N'.kernel z ⊔ N.kernel z ≤ A z) (e : N.rank = N'.rank) (p : 0 ≤ H) (l : 0 ≤ μ)
    (b : v.lengthDeficit μ N.lat (N.vanish fun _ => H) ≤ H * ζ * μ * N.rank) (r : v.share A R ≤ ε * N.rank)
    (x : exc (N.source ⊔ N'.source) R ≤ d * N.rank) (le : H * (d - μ + μ * (ζ + η + ε)) ≤ c) : N.Fills N' R H c := by
  have w : N.lat ≲ N.null N' R H := within_null le_rfl
  have w' : N'.lat ≲ N.null N' R H := within_null' le_rfl
  have h₁ : len (N'.lat ⊔ N.lat) (N.null N' R H) = H * exc (N.source ⊔ N'.source) R := by rw [sup_comm, null, len_target _ _ p]; simp
  have h₂ := v.lenHull_le_inf μ N.lat (N.vanish fun _ => H) (N.null N' R H)
  have h₃ := h.lenShare_le (R := R) (m := fun _ => H) n k bot_le (inf_le_left : N.lat ⊓ N.null N' R H ≤ _) (by simp [null_comm N]) p fun _ => ⟨p, le_rfl⟩
  rw [len_sup_eq _ _ _] at h₁
  rw [Weight.lengthDeficit, v.lenShare_vanish_const _ _ p, Weight.share] at b
  simp only [span_lat, n.rank_eq, Weight.const, Weight.IsMean.mass_eq] at b
  grw [Weight.lenShare_bot, r] at h₃
  grw [h₃] at h₂
  rw [Fills, ← sup_null p, ← e]
  linarith [mul_le_mul_of_nonneg_left x p, mul_le_mul_of_nonneg_right le n.rank_pos.le]

theorem Fills.carries (h : N'.Fills N R H c) (n : N'.Valid) (k : ∀ z, N.kernel z ⊔ N'.kernel z ≤ A z) (e : N.rank = N'.rank) (p : 0 ≤ H) (l : 0 < μ)
    (b : v.lengthDeficit μ N.lat (N.vanish fun _ => H) ≤ H * ζ * μ * N.rank) (r : v.share A R ≤ ε * N.rank)
    (g : (1 - ξ) * N.rank ≤ v.share A N'.source) (le : c ≤ μ * H * (η - ζ - ε - ξ)) : N.Carries N' v A H η := by
  set X := N'.carry N R H N'.lat
  have i : X ≤ N.lat := carry_le
  have w : N.lat ≲ X := ⟨H, twist_le_carry p⟩
  have h₁ := v.mul_lenShare_quot_le μ N.lat X (N.vanish fun _ => H)
  have h₂ := h.len_carry_le p (Within.refl N'.lat)
  have h₃ := v.lenShare_sup (ValuedField.vanish (N.lat ⊔ N'.lat) A fun _ => H) N.lat (X ⊔ N'.lat)
  have h₄ := lenShare_null_le (v := v) (m := fun _ => H) (R := R) A (by simp) (le_sup_right : _ ≤ N.lat ⊔ N'.lat) (sup_le_sup_right i _)
    (sup_le (inf_le_right.trans (by rw [null_comm]; rfl)) le_sup_left) p fun _ => ⟨p, le_rfl⟩
  have h₅ : v.lenShare (fun z => ValuedField.vanish (N.lat ⊔ N'.lat) A (fun _ => H) z ⊔ (X ⊔ N'.lat)) N.lat ≤
      v.lenShare (fun z => N.vanish (fun _ => H) z ⊔ X) N.lat :=
    v.lenShare_mono (fun z => sup_le_sup (vanish_mono le_sup_left (fun z => le_sup_left.trans (k z)) fun _ => le_rfl) le_sup_left) le_rfl
  have h₆ : (1 - ξ) * N.rank ≤ v.share A (span (N.lat ⊔ N'.lat)) := g.trans (by gcongr; simp)
  rw [← sup_assoc, sup_of_le_left i, v.lenShare_vanish_const _ _ p] at h₃
  rw [len_self] at h₂
  have h₇ : v.lenShare (fun z => N.vanish (fun _ => H) z ⊔ X) N.lat ≤ H * (η - ε - ξ) * N.rank :=
    le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_right le (e ▸ n.rank_pos).le]) l
  rw [carries_iff n (fun z => le_sup_right.trans (k z)) p, ← e]
  linarith [mul_le_mul_of_nonneg_left h₆ p, mul_le_mul_of_nonneg_left r p]

omit [v.IsMean] in
theorem Fills.mul (h : N.Fills N' R H c) (m : M.Valid) (n : On M.sitesᶜ N.source) (n' : On M.sitesᶜ N'.source) (r : On M.sitesᶜ R) (p : 0 ≤ H) :
    (M * N).Fills (M * N') (M.source ⊓ R) H (rk M.source / M.rank * c) := by
  have s := m.source_on
  have w : N'.lat ≲ N.null N' R H := within_null' le_rfl
  have z : Lies M.sitesᶜ (N.null N' R H) := by unfold null lat; sites
  rw [Fills, ← sup_null p] at h ⊢
  rw [← m.mul_null n n' r, m.lat_mul_lat n, m.lat_mul_lat n', ← mul_sup_eq (by unfold lat; sites) (by unfold lat; sites),
    len_mul_right _ _ _ (by within) (by unfold lat; sites) (by unfold lat; sites), fibreRank_lat]
  have := m.rank_pos
  exact (mul_le_mul_of_nonneg_left h (rk_nonneg _)).trans_eq (by simp; field_simp)

end RankTwoForms.Heights.Space
