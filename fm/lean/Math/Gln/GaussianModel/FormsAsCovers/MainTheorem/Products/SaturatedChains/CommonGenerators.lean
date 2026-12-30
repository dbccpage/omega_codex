import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SaturatedChains.ChainHulls

namespace FormsAsCovers.Summit.Products.Lat

open Grand.Limit Finset Stage

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {W : Stage F} {𝒟 : Family W} {g e : Point} {η : ℝ} {K k : ℕ}

local notation "𝐞" => Dir.by Dir.one 1

theorem Stage.exists_cover_sum (g e) (I J : ℕ → W.Part) (h : ∑ j ∈ range K, exc (g + e) (span e (I j)) (J j) < k * η) :
    ∃ (s : Finset (W.Scalar e)) (z : W.Scalar e), #s < k ∧ ∑ j ∈ range K, exc g (I j) (z.endo.comap (s.sup (·.endo.map (I j)) ⊔ J j)) ≤ η ∧
      ∀ j < K, Sits (g + e) (span e (I j ⊓ z.endo.comap (s.sup (·.endo.map (I j)) ⊔ J j))) (z.endo.map (I j) ⊔ (s.sup (·.endo.map (I j)) ⊔ J j)) := by
  classical
  induction k generalizing J with
  | zero => rw [Nat.cast_zero, zero_mul] at h; exact (h.not_ge (sum_nonneg fun _ _ => excess_nonneg₃ ..)).elim
  | succ k ih =>
    obtain ⟨z, gen⟩ := exists_general (κ := Fin K) e (fun _ => g) (I ·) (J ·)
    obtain small | big := le_total (∑ j ∈ range K, exc g (I j) (z.endo.comap (J j))) η
    · refine ⟨∅, z, k.succ_pos, ?_⟩
      simp only [sup_empty, bot_sup_eq]; exact ⟨small, fun j l => (gen ⟨j, l⟩).le⟩
    obtain ⟨s, x, card, key⟩ := ih (fun j => z.endo.map (I j) ⊔ J j) <| by
      have split j := excess_sup_left₂ (g + e) (span e (I j)) (z.endo.map (I j)) (J j)
      simp only [sup_of_le_left (map_le_span z _), z.scalar_excess_map_eq_comap] at split
      simp only [split, sum_add_distrib] at h; push_cast at h; linarith
    refine ⟨insert z s, x, (card_insert_le ..).trans_lt (Nat.succ_lt_succ card), ?_⟩
    have eq j : (insert z s).sup (·.endo.map (I j)) ⊔ J j = s.sup (·.endo.map (I j)) ⊔ (z.endo.map (I j) ⊔ J j) := by rw [sup_insert, sup_assoc, sup_left_comm]
    simpa only [eq] using key

namespace Family

variable (fine : 𝒟.IsFine)
include fine

theorem exists_trim {I Y : ℕ → W.Part} (i : ∀ j, 𝒟.Def g (I j)) (y : ∀ j, 𝒟.Def g (Y j)) (le : ∀ j, I j ≤ Y j) (T : Finset ℚ≥0)
    (h : ∀ t ∈ T, ∑ j ∈ range K, exc (g + Dir.one.by t) (𝒟.span (Dir.one.by t) (Y j)) (𝒟.span (Dir.one.by t) (I j)) < k * η) :
    ∃ V : ℕ → W.Part, (∀ j, 𝒟.Def g (V j) ∧ I j ≤ V j ∧ V j ≤ Y j) ∧ ∑ j ∈ range K, exc g (Y j) (V j) ≤ #T * η ∧ ∀ t ∈ T, ∃ s : Finset (W.Scalar (Dir.one.by t)),
      #s ≤ k ∧ ∀ j < K, Sits (g + Dir.one.by t) (𝒟.span (Dir.one.by t) (V j)) (s.sup (·.endo.map (Y j)) ⊔ 𝒟.span (Dir.one.by t) (I j)) := by
  classical
  induction T using Finset.cons_induction with
  | empty => exact ⟨Y, fun j => ⟨y j, le j, le_rfl⟩, by simp, nofun⟩
  | cons t T _ ih =>
    rw [forall_mem_cons] at h
    obtain ⟨V, v, loss, gen⟩ := ih h.2
    obtain ⟨s, z, card, small, sits⟩ := exists_cover_sum g (Dir.one.by t) Y (fun j => 𝒟.span (Dir.one.by t) (I j))
      (h.1.trans_le' (sum_le_sum fun j _ => excess_mono₂ le_sup_left le_rfl _))
    have flat : Dir.one.by t .slow = 0 := by simp
    have isDef j (s : Finset (W.Scalar (Dir.one.by t))) : 𝒟.Def (g + Dir.one.by t) (s.sup (·.endo.map (Y j)) ⊔ 𝒟.span (Dir.one.by t) (I j)) := by
      induction s using Finset.cons_induction with
      | empty => rw [sup_empty, bot_sup_eq]; exact (i j).span fine flat
      | cons z s _ ih => rw [sup_cons, sup_assoc]; exact (y j).map_sup fine flat (fine.scalar z) ih
    refine ⟨fun j => V j ⊓ z.endo.comap (s.sup (·.endo.map (Y j)) ⊔ 𝒟.span (Dir.one.by t) (I j)), fun j => ⟨(v j).1.inf ((isDef j s).comap flat (fine.scalar z) (i j).has),
      le_inf (v j).2.1 (z.endo.gc.le_u (le_sup_of_le_right (le_sup_of_le_left (map_le_span z _)))), inf_le_left.trans (v j).2.2⟩, ?_,
        (forall_mem_cons ..).2 ⟨⟨insert z s, (card_insert_le ..).trans card, fun j l => ?_⟩,
          fun t m => (gen t m).imp fun s x => ⟨x.1, fun j l => (x.2 j l).mono (𝒟.span_mono _ inf_le_left) le_rfl⟩⟩⟩
    · refine (sum_le_sum fun j _ => excess_inf_right_le₂ ..).trans ?_
      rw [sum_add_distrib, card_cons]; push_cast; linarith
    · rw [sup_insert, sup_assoc]
      exact ((sits j l).mono (Stage.span_mono _ (inf_le_inf_right _ (v j).2.2)) le_rfl).sup_le (.of_le (le_sup_of_le_right (le_sup_of_le_right le_sup_right)))

theorem Reg.excess_span_le_of_saturated {x u C D t} {I J : W.Part} (R : 𝒟.Reg x u C D) (h : 𝒟.Def g I) (k : 𝒟.Def g J) (l : I ≤ J) (m : t ≤ u) :
    exc (g + x.i.by t) (𝒟.span (x.i.by t) J) (𝒟.span (x.i.by t) I) ≤
      |C| * (exc g J I + exc (g + x.i.by u) (𝒟.span (x.i.by u) J) (𝒟.span (x.i.by u) I) + |C| * (exc g J I + 𝒟.kernel g (x.i.by u) J ⊤)) := by
  have ker (I : W.Part) : 𝒟.kernel g (x.i.by u) I J ≤ exc g J I := (𝒟.kernel_le g I J ∅).trans (excess_mono₂ inf_le_left le_rfl g)
  have irr := R.chain (g := g) (Y := fun j => if j = 0 then I else J) 2 m (monotone_nat_of_le_succ fun j => by cases j <;> simp [l]) fun j => by split_ifs <;> assumption
  simp only [sum_range_succ, sum_range_zero, ite_true, zero_add, one_ne_zero, Nat.add_one_ne_zero, ite_false] at irr
  replace irr := irr.trans (mul_le_mul (le_abs_self C) (d := exc g J I + 𝒟.kernel g (x.i.by u) J ⊤) (by linarith [ker I, ker J, excess_self₂ g J])
    (add_nonneg (add_nonneg (kernel_nonneg ..) (kernel_nonneg ..)) (kernel_nonneg ..)) (abs_nonneg C))
  have main := R.compare rfl (fine.scalar (.one W)) h k ((add_zero g).symm ▸ k) ((add_zero g).symm ▸ k) l le_rfl ((Scalar.map_le ..).trans l) (Scalar.map_le ..) m
  simp only [defect_one, skew, inf_idem, sup_idem, excess_self₂, add_zero, h.span_zero fine, k.span_zero fine] at main
  exact main.trans (mul_le_mul (le_abs_self C) (by linarith)
    (add_nonneg (add_nonneg (add_nonneg (excess_nonneg₃ ..) (excess_nonneg₃ ..)) (R.nonneg ..)) (R.nonneg ..)) (abs_nonneg C))

end Family

def trimmingCostConstant (C : ℝ) : ℝ := max 1 (2 * |C| * (1 + |C|))

theorem exists_trimmed [NeZero d] (U : Setup F) : letI C := trimmingCostConstant (U.C 1)
    ∀ T : Finset ℚ≥0, ∀ δ > (0 : ℝ), ∃ k : ℕ, ∀ {W : Stage F} {𝒟 : Family W} [U.Fits 𝒟] {g K} {I Y J : ℕ → W.Part}, ∀ τ > 0, ∀ m > 0,
    (∀ j, 𝒟.Def g (I j) ∧ 𝒟.Def g (Y j) ∧ 𝒟.Def g (J j) ∧ 𝒟.NoLowSlopeAbove g (I j) τ ∧ 𝒟.NoLowSlopeAbove g (J j) τ) → I ≤ Y → Y ≤ J →
    (∀ t ∈ T, t ≤ 1 ∧ ∑ j ∈ range K, exc (g + Dir.one.by t) (𝒟.span (Dir.one.by t) (J j)) (𝒟.span (Dir.one.by t) (I j)) ≤ m) →
    ∃ S, I ≤ S ∧ S ≤ J ∧ (∀ j, 𝒟.Def g (S j) ∧ 𝒟.NoLowSlopeAbove g (S j) (2 * τ)) ∧ ∑ j ∈ range K, exc g (Y j) (S j) ≤ δ * m ∧
      ∀ t ∈ T, ∃ s : Finset (W.Scalar (Dir.one.by t)), #s ≤ k ∧
        ∑ j ∈ range K, exc (g + Dir.one.by t) (𝒟.span (Dir.one.by t) (S j)) (s.sup (·.endo.map (Y j)) ⊔ 𝒟.span (Dir.one.by t) (I j)) ≤
          (if t = 1 then (4 * (d + 1) : ℝ)⁻¹ else C) * ∑ j ∈ range K, exc g (S j) (Y j) + C * (δ * m + K * τ) := by
  have c0 := abs_nonneg (U.C 1)
  obtain ⟨one, big⟩ := max_le_iff.1 (le_refl (trimmingCostConstant (U.C 1)))
  generalize trimmingCostConstant (U.C 1) = C at one big ⊢
  intro T δ δ0
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt δ0 #T
  obtain ⟨k, many⟩ := exists_lt_nsmul η0 1
  rw [nsmul_eq_mul] at many
  refine ⟨k, fun {W 𝒟} fits g K I Y J τ τ0 m m0 all iy yj size => ?_⟩
  choose hI hY hJ _ firm using all
  obtain ⟨V, v, loss, gen⟩ := Family.exists_trim (K := K) (k := k) (η := η * m) fits.fine hI hY iy T fun t mem =>
    ((sum_le_sum fun j _ => excess_mono₂ (𝒟.span_mono _ (yj j)) le_rfl _).trans (size t mem).2).trans_lt (by linarith [mul_lt_mul_of_pos_right many m0])
  replace loss := loss.trans (show _ ≤ δ * m by linarith [mul_lt_mul_of_pos_right small m0])
  choose S hS vs sj good price using fun j => (firm j).exists_between (v j).1 (hJ j) ((v j).2.2.trans (yj j)) τ0
  refine ⟨S, fun j => (v j).2.1.trans (vs j), sj, fun j => ⟨hS j, (good j).mono (two_mul τ).ge⟩, (sum_le_sum fun j _ => excess_mono₂ le_rfl (vs j) g).trans loss,
    fun t mem => (gen t mem).imp fun s x => ⟨x.1, ?_⟩⟩
  have μ1 : (4 * (d + 1) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [d.cast_nonneg (α := ℝ)])
  have row j : exc (g + Dir.one.by t) (𝒟.span (Dir.one.by t) (S j)) (𝒟.span (Dir.one.by t) (V j)) ≤ (if t = 1 then (4 * (d + 1) : ℝ)⁻¹ else C) * exc g (S j) (V j) + C * τ := by
    have last : exc (g + 𝐞) (𝒟.span 𝐞 (S j)) (𝒟.span 𝐞 (V j)) ≤ (4 * (d + 1) : ℝ)⁻¹ * exc g (S j) (V j) :=
      (le_inv_mul_iff₀ (by positivity)).2 (by linarith [price j, 𝒟.price_spanFunctional_sub (vs j) g])
    have z := excess_nonneg₃ g (S j) (V j)
    split_ifs with eq
    · subst eq; exact last.trans (le_add_of_nonneg_right (by positivity))
    · grw [(fits.reg.reg one_pos le_rfl).some.excess_span_le_of_saturated fits.fine (v j).1 (hS j) (vs j) (size t mem).1, ← big]
      linarith [mul_le_mul_of_nonneg_left (last.trans (mul_le_of_le_one_left z μ1)) c0, mul_le_mul_of_nonneg_left ((good j).lack_le fits.fine (hS j)) (mul_nonneg c0 c0),
        mul_nonneg (mul_nonneg c0 c0) z, mul_nonneg c0 τ0.le]
  generalize hc : (if t = 1 then (4 * (d + 1) : ℝ)⁻¹ else C) = c at row ⊢
  have pos : 0 ≤ c := by rw [← hc]; split <;> positivity
  have le : c ≤ C := by rw [← hc]; split <;> linarith
  refine (sum_le_sum (g := fun j => c * (exc g (S j) (Y j) + exc g (Y j) (V j)) + C * τ) fun j l => ?_).trans ?_
  · grw [← excess_triangle₃, ← row]; exact (Sits.of_le le_rfl).excess_le_excess₂ (x.2 j (mem_range.1 l))
  · rw [sum_add_distrib, ← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
    linarith [mul_le_mul le loss (sum_nonneg fun _ _ => excess_nonneg₃ ..) (pos.trans le)]

end FormsAsCovers.Summit.Products.Lat
