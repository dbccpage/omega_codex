import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DoubleAveraging.Defs

namespace FormsAsCovers.Blur.ModuleRanks.Fixed.IsCut

open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Image Diagonal Square
open Grand.Variety (ev od)
open scoped ENNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {ι : Type} [Fintype ι] {S : Square L n} {β : Set (Label n)} {A : ι → Set (Label n)} {C : ℝ}
  (h : IsCut S β A C) (pure : S.IsPure) (solves : S.Solves)
include h pure solves

set_option maxHeartbeats 600000

theorem exists_even {s : ℝ} (lt : C + C < s) {𝓔 : Set (ℝ × ℝ)} (fin : 𝓔.Finite) {Δ} (small : ∀ D ∈ 𝓔, s < D.1 ∧ s < D.2 ∧ S.colength β ((C, C) + D) < S.colength β (D - (s, s)) + Δ) :
    ∃ (σ : S.R) (χ : ι → S.R), ev σ ∈ S.sec (s, s) ∧ (∀ i, IsPart S A i (s, s) (ev σ) (ev (χ i))) ∧ ∀ D ∈ 𝓔,
      S.space₂.excess {(0, 1)} ({((s, s), ev σ)} ∪ S.rels β) D ≤ Δ ∧ ∑ i, S.space₂.excess {(0, 1)} ({((s, s), ev σ)} ∪ S.rels (A i)) D ≤ Δ := by
  let loss (D : ℝ × ℝ) (e : ℝ) := ENNReal.ofReal (S.vol * ((e + (D.1 - s)) * (e + (D.2 - s))) ^ S.d - (1 - e) * (S.vol * ((D.1 - s) * (D.2 - s)) ^ S.d))
  obtain ⟨e, e0, le, tiny⟩ := ((eventually_lt_nhds (sub_pos.2 lt)).and (fin.eventually_all.2 fun D m =>
    ((ENNReal.Tendsto.const_mul (a := Fintype.card ι) ((show Continuous (loss D) from ENNReal.continuous_ofReal.comp (by fun_prop)).tendsto 0) (by simp)).const_add
      (S.colength β ((C, C) + D))).eventually_le_const (u := S.colength β (D - (s, s)) + Δ) (by simpa [loss] using (small D m).2.2))).exists_gt
  obtain ⟨τ, m, large, parts⟩ := h.exists_parts pure solves .univ e0 e0
  choose χ part using fun i => parts i (Finset.mem_univ i)
  have := h.nonneg; have := h.nonempty
  have θ := IsDenom.theta (S := S) (D := (s - e, s - e)) ⟨by simp; linarith, by simp; linarith⟩
  have mτ : ev τ ∈ S.sec (e, e) := Square.move_mem m _
  have eq : ev (S.theta (s - e, s - e) * τ) = S.theta (s - e, s - e) * ev τ := by rw [map_mul, ev, theta_move]
  refine ⟨S.theta (s - e, s - e) * τ, fun i => S.theta (s - (C + C) - e, s - (C + C) - e) * χ i, by rw [eq]; simpa using S.mul_mem θ.mem mτ, fun i => .move ?_ _, fun D mD => ?_⟩
  · convert (part i).mul_left (IsDenom.theta (D := (s - (C + C) - e, s - (C + C) - e)) ⟨(sub_pos.2 le).le, (sub_pos.2 le).le⟩).mem using 1
    · ext <;> simp <;> ring
    rw [← mul_assoc, theta_mul]; congr 2; ext <;> simp <;> ring
  obtain ⟨p₁, p₂, -⟩ := small D mD
  have q₁ := sub_pos.2 p₁; have q₂ := sub_pos.2 p₂; have := S.vol_pos
  have key (A) : S.space₂.excess {(0, 1)} ({((s, s), S.theta (s - e, s - e) * ev τ)} ∪ S.rels A) D + S.colength A (D - (s, s)) ≤ S.colength A D + loss D e := by
    have deg : (s - e, s - e) + ((e, e) + (D - (s, s))) = D := by ext <;> simp <;> ring
    have a : S.G (S.Γ ((e, e) + (D - (s, s)))) (S.im (ev τ) (D - (s, s))) ≤ loss D e := by
      refine (ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top ((add_le_add le_rfl (solves.rank (ev τ) q₁ q₂)).trans
        ((S.G.add_of_le (im_le mτ (D - (s, s))) bot_le).trans (S.len_eq (add_pos e0 q₁) (add_pos e0 q₂))).le)).trans ?_
      rw [← ENNReal.ofReal_sub _ (by positivity), Variety.norm_hom]; simp only [loss, Prod.fst_sub, Prod.snd_sub]; gcongr
    have b := pure θ A ((e, e) + (D - (s, s)))
    have c := im_le θ.mem ((e, e) + (D - (s, s)))
    rw [Space₂.excess, Space₂.ideal_singleton, add_sub_cancel_left, deg] at b
    rw [deg] at c
    grw [pure.mono A (le_add_of_nonneg_left (a := D - (s, s)) (b := (e, e)) ⟨e0.le, e0.le⟩), ← b, colength_eq, ← a]
    conv_rhs => rw [← sup_eq_right.2 c, S.G.sup_left, add_assoc, add_comm]
    refine add_le_add ((S.G.triangle _ (S.im (S.theta (s - e, s - e)) ((e, e) + (D - (s, s))) ⊔ S.space₂.ideal S.Γ (S.rels A) D) _).trans
      (add_le_add (S.G.mono_left (S.space₂.isSub_Γ.ideal_le (Set.singleton_subset_iff.2 S.one_mem))) ?_)) le_rfl
    rw [Space₂.ideal_union, Space₂.ideal_singleton]
    refine (S.G.sup_sup ..).trans ((add_le_add (le_trans (S.G.anti_right ?_) (S.G.map_le (DistribSMul.toLinearMap _ _ (S.theta (s - e, s - e))) ..)) (S.G.self _).le).trans_eq (add_zero _))
    rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩; exact ⟨ξ, m, mul_smul ..⟩
  have up := h.sum_le pure (D := D) ⟨by simp; linarith, by simp; linarith⟩
  have ne : S.colength β (D - (s, s)) ≠ ∞ := colength_eq.trans_ne (Square.ne_top le_rfl)
  rw [eq]; constructor <;> refine ENNReal.le_of_add_le_add_left ne (le_trans ?_ (tiny D mD)) <;> rw [add_comm]
  · exact (key β).trans (add_le_add ((h.le_sum pure D).trans up) (le_mul_of_one_le_left' (Nat.one_le_cast.2 Fintype.card_pos)))
  grw [h.le_sum pure, ← Finset.sum_add_distrib, Finset.sum_le_sum fun i _ => key (A i), Finset.sum_add_distrib, up]; simp

theorem exists_spread (dim : S.d ≠ 0) {s T : ℚ} {𝓓 : Finset ℚ} {Δ 𝔣} (lt : C + C < s) (fine : ∀ t ∈ 𝓓, IsFine S β C s Δ 𝔣 (t, T)) :
    ∃ χ : ι → S.R, (∀ i, ev (χ i) ∈ S.graded.sec (s, s)) ∧ ∀ t ∈ 𝓓, letI f i (p : (ℚ × ℚ) × S.R) := ((s, s) + p.1, ev (χ i) * p.2)
      S.G (mult S {(0, 1)} (t, T)) (mult S ((⋃ i, f i '' {(0, 1)}) ∪ 𝔣) (t, T)) ≤ Δ + Δ ∧
        ∀ E : ι → Set _, (∀ i, E i ⊆ S.eqs S.graded (A i)) → S.G (mult S (⋃ i, f i '' E i) (t, T)) (mult S 𝔣 (t, T)) ≤ Δ := by
  classical
  obtain ⟨σ, χ, mσ, part, tiny⟩ := h.exists_even pure solves lt (𝓓.finite_toSet.image fun t => realDeg (t, T)) (Δ := Δ) (Set.forall_mem_image.2 fun t m => (fine t m).thin)
  have mχ (i) : ev (χ i) ∈ S.graded.sec (s, s) := (part i).mem
  have all {f} (k : ∀ i, S.Nearly (A i) 1 0 f) : S.Nearly β 1 0 f := h.union ▸ nearly_iUnion k
  refine ⟨χ, mχ, fun t m => ⟨?_, fun E sub => (S.G.mono_left (mult_mono (Set.iUnion_subset fun i => Set.image_subset_iff.2 fun p k => ?_))).trans (fine t m).le⟩⟩; swap
  · exact ⟨S.graded.mul_mem (mχ i) (sub i k).1, all fun j => (eq_or_ne j i).elim (· ▸ (sub i k).2.mul_left (S.poly_mem (part i).mem))
      fun ne => ((part i).other ne).mul_right (S.poly_mem (sub i k).1)⟩
  have sum : ((s, s), ev σ - ∑ i, ev (χ i)) ∈ S.eqs S.graded β := ⟨(S.graded.sec (s, s)).sub_mem mσ (sum_mem fun i _ => mχ i), all fun i => by
    simpa using (part i).self.sub (Finset.sum_induction (s := Finset.univ.erase i) (ev <| χ ·) (S.Nearly (A i) 1 0) (fun _ _ a b => by simpa using a.add b)
      (.of_norm (by simp)) fun j m => (part j).other (Finset.ne_of_mem_erase m).symm)⟩
  refine (S.G.triangle ..).trans (add_le_add ((coker_le (s := s) (σ := ev σ) (rational dim β (t, T))).trans (tiny _ ⟨t, m, rfl⟩).1) ?_)
  simp only [Set.image_singleton, add_zero, mul_one, Set.iUnion_singleton_eq_range]
  refine le_trans (S.G.mono (X' := mult S (.range fun i => ((s, s), ev (χ i))) (t, T) ⊔ mult S (S.eqs S.graded β) (t, T)) (iSup_union.trans_le (sup_le ?_ le_sup_right)) iSup_union.ge)
    ((S.G.sup_sup ..).trans ((add_le_add (S.G.self _).le (fine t m).le).trans_eq (zero_add _)))
  rw [iSup_singleton]
  rintro _ ⟨ξ, k, rfl⟩
  have mem {𝔞 : Set _} {f} (i : ((s, s), f) ∈ 𝔞) : f • ξ ∈ mult S 𝔞 (t, T) := Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem i ⟨ξ, k, rfl⟩)
  refine Set.mem_of_eq_of_mem ?_ (Submodule.add_mem_sup (sum_mem (t := .univ) fun i _ => mem (f := ev (χ i)) (Set.mem_range_self i)) (mem sum))
  rw [← Finset.sum_smul, ← add_smul, add_sub_cancel]; rfl

end FormsAsCovers.Blur.ModuleRanks.Fixed.IsCut
