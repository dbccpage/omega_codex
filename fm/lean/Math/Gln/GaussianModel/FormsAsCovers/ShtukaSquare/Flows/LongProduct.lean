import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flows.Bogomolov
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flows.Combinations

noncomputable section

namespace FormsAsCovers.Blur.Flows
open GaussianFoundations.Laurent QuaternionForms Set Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True
open scoped Pointwise ENNReal
open FormsAsCovers.Blur.Long (IsRow HasVolumes)
open Model (slow along)

variable {K F σ : Type} [OpField K] [OpField F] [Consts K F] [Fintype σ] {d : ℕ} {X : Tower K F late σ d}
local notation "R" => UltraPower F late
local notation "𝕜" => UltraPower K late

def Flow.Shrinks (φ : Flow X) (Y Q : Set R) : Prop :=
  ∀ u : ℕ → R, (∀ k, u k ∈ AddSubgroup.closure (power Y k * range (emb 𝕜 R))) → ∀ᶠ κ in slow, along κ (fun k => φ.root k (u k)) ∈ Q

variable [NeZero d] [Serves K F] {φ : Flow X} {M N P Q Q' Y : Set (UltraPower F late)} {D D' t : σ → ℝ} {q : σ → ℚ}

theorem Flow.Shrinks.le_size (h : φ.Shrinks Y Q) (y : Y ⊆ X.𝒜 D) (graded : Graded X Q) (ideal : IsIdeal X P) (sub : M ⊆ Y) (fin : M.Finite) {t'} (p : Pos (t - t')) {v : ℝ}
    (large : ∀ᶠ k in late, v ≤ Flows.size X (φ.root k '' power M k * P) t') : v ≤ Flows.size X (Q * P) t := by
  obtain ⟨r, combos⟩ := exists_combos X D p
  have this (k : ℕ) : ∃ u : Fin r → R, (∀ l, u l ∈ AddSubgroup.closure (power Y k * range (emb 𝕜 R))) ∧ (∀ l, φ.root k (u l) ∈ X.𝒜 D) ∧
      (k ≠ 0 → Flows.size X (φ.root k '' power M k * P) t' ≤ Flows.size X (range (fun l => φ.root k (u l)) * P) t) := by
    obtain rfl | ne := eq_or_ne k 0
    · exact ⟨0, by simp⟩
    obtain ⟨N, e⟩ := ((power_finite fin k).image (φ.root k)).exists_finset_coe
    have sec : ↑N ⊆ (X.𝒜 D : Set R) := e ▸ image_subset_iff.2 fun _ m => (φ.mem ne).2 (power_sec (sub.trans y) k m)
    obtain ⟨c, le⟩ := combos N sec
    have this (l) : combo N (c l) ∈ (AddSubgroup.closure (power Y k * range (emb 𝕜 R))).map (φ.root k).toAddMonoidHom := sum_mem fun x m => by
      obtain ⟨b, eq⟩ := φ.const ne (c l x)
      obtain ⟨z, mz, rfl⟩ := e.le m
      exact ⟨_, AddSubgroup.subset_closure (mul_mem_mul (power_mono sub k mz) (mem_range_self b)), (map_mul (φ.root k) ..).trans (congrArg _ eq)⟩
    choose u m eq using this
    replace eq (l) : φ.root k (u l) = combo N (c l) := eq l
    exact ⟨u, m, fun l => eq l ▸ combo_mem sec _, fun _ => by simpa only [eq, e] using le P ideal⟩
  choose u mem sec le using this
  suffices ∀ ε > 0, v - r * ε ≤ Flows.size X (Q * P) t by simpa using le_of_small this
  intro ε pos
  obtain ⟨N, inside, f, near⟩ := ideal.1.exists_finite (sub_lt_self (Flows.size X P t) pos)
  obtain ⟨D', sec'⟩ := ideal.1
  have := f.fintype
  obtain ⟨κ, lim, e, m⟩ := ((X.tendsto_len (x := fun (j : Fin r × N) k => φ.root k (u k j.1) * j.2) (a := D + D' + t) (t := fun _ => t) fun j k => by
    simpa using X.mul_mem (sec k j.1) (sec' (inside j.2.2))).and ((eventually_all.2 fun j : Fin r × N =>
      (Model.along_mul (fun k => φ.root k (u k j.1)) fun _ => j.2.1).and (Model.along_const j.2.1)).and (eventually_all.2 fun l => h _ (mem · l)))).exists
  simp only [← size_range] at lim
  refine (ge_of_tendsto lim ?_).trans ((graded.mul ideal.1).size_le (range_subset_iff.2 fun j => ⟨_, m j.1, _, inside j.2.2, ((e j).1.trans (congrArg _ (e j).2)).symm⟩))
  filter_upwards [large, Nat.hyperfilter_le_atTop (eventually_ne_atTop 0)] with k large ne
  have x := (large.trans (le k ne)).trans (size_mul_le ⟨D, range_subset_iff.2 (sec k)⟩ (finite_range _) ideal.1 inside)
  have few : ((range fun l => φ.root k (u k l)).ncard : ℝ) ≤ r := by simpa using ncard_image_le (f := fun l => φ.root k (u k l)) finite_univ
  rw [show (range fun j : Fin r × N => φ.root k (u k j.1) * j.2) = range (fun l => φ.root k (u k l)) * N by ext; simp [Set.mem_mul]]
  nlinarith [ideal.1.size_le (t := t) inside, r.cast_nonneg (α := ℝ)]

theorem Flow.Shrinks.volume_le (h : φ.Shrinks Y Q) (H : HasVolumes X) (y : Y ⊆ X.𝒜 D) (graded : Graded X Q) (full : φ.IsFull P) (pos : Pos q) (p : Pos (t - real q))
    (sub : N ⊆ Y * P) (row : IsRow X N) : volume X q N ≤ Flows.size X (Q * P) t := le_of_forall_lt_imp_le_of_dense fun v l => by
  choose! a ma b mb e using show ∀ x ∈ N, ∃ a ∈ Y, ∃ b ∈ P, a * b = x from sub
  have le : a '' N ⊆ Y := image_subset_iff.2 ma
  refine h.le_size y graded full.1 le (row.finite.image a) p (Nat.hyperfilter_le_atTop ?_)
  filter_upwards [(φ.tendsto H row pos).eventually_const_le l, eventually_ne_atTop 0] with k l ne
  refine l.trans ((Graded.mul ⟨D, image_subset_iff.2 fun _ m => (φ.mem ne).2 (power_sec (le.trans y) k m)⟩ full.graded).size_le ?_)
  refine (image_mono ((power_mono (N := a '' N * P) (fun x m => ⟨_, mem_image_of_mem a m, _, mb x m, e x m⟩) k).trans (power_mul k))).trans ?_
  exact (image_mul _).trans_le (mul_subset_mul_left (full.long ne))

theorem IsIdeal.size_union_le (p : IsIdeal X P) (q : IsIdeal X Q) (sec : P ⊆ X.𝒜 D) (y : Y ⊆ X.𝒜 D') (sub : Q ⊆ Y) (m : M ⊆ Y * P) : size X (M ∪ P * Q) t ≤ size X (Y * P) t := by
  obtain ⟨_, both⟩ := p.1.mul q.1
  have le : size X (P * Q) t ≤ size X (P * Q ∩ (Y * P)) t := le_of_forall_lt fun c l => by
    obtain ⟨M, m, fin, l⟩ := exists_factors p.1 q.1 l
    obtain ⟨N, n, e, l⟩ := q.exists_apart (p.1.mono m) fin fin l
    exact l.trans_le (Graded.size_le ⟨_, inter_subset_left.trans both⟩ (subset_inter (mul_subset_mul m n) (e M le_rfl ▸ mul_subset_mul (n.trans sub) m)))
  have fin := ne_top (W := ⊥) (spread_le (t := t) (M := P * Q ∩ (Y * P)) (inter_subset_left.trans both) le_rfl)
  replace le := (ENNReal.toReal_le_toReal (ne_top (spread_le both le_rfl)) fin).1 le
  rw [← Rk.add_of_le (spread_mono (M := P * Q ∩ (Y * P)) inter_subset_left le_rfl) bot_le] at le
  refine length_le (spread_le (mul_sec y sec) le_rfl) (Rk.iSup_eq_zero.2 fun f => Rk.iSup_eq_zero.2 fun k => k.elim (fun k => Rk.eq_zero (le_spread (m k))) fun k => ?_)
  exact nonpos_iff_eq_zero.1 ((Rk.mono (le_spread k) (spread_mono inter_subset_right le_rfl)).trans ((ENNReal.add_le_add_iff_right fin).1 (le.trans_eq (zero_add _).symm)))

theorem Flow.Shrinks.bogomolov (h : φ.Shrinks Y Q') (H : HasVolumes X) (y : Y ⊆ X.𝒜 D') (graded : Graded X Q') (full : φ.IsFull P) (sec : P ⊆ X.𝒜 D) (full' : φ.IsFull Q)
    (sub : Q ⊆ Y) (p : Pos t) : (Flows.size X (Y * P) t - Flows.size X (Q * P) t) * Flows.size X (Q * P) t ≤ X.len (D' + D + t) * (Flows.size X (Q' * P) t - Flows.size X (Q * P) t) := by
  have z := full'.mul full
  have lim := z.graded.tendsto_size (t := t)
  refine le_of_tendsto_of_tendsto_of_frequently (((Graded.tendsto_size ⟨_, mul_sec y sec⟩).sub lim).mul lim)
    ((((X.continuous_len.comp (continuous_const_add (D' + D))).tendsto t).mono_left nhdsWithin_le_nhds).mul (lim.const_sub _)) fun no => ?_
  obtain ⟨q, ⟨no, pos⟩, lt⟩ := exists_below ((eventually_nhdsWithin_iff.1 no).and (isOpen_pos.mem_nhds p))
  replace pos : Pos q := fun j => Rat.cast_pos.1 (pos j)
  exact no lt (z.closure_le H pos (mul_subset_mul_right sub) (mul_sec y sec) (fun _ => h.volume_le H y graded full pos lt) (z.mem_closure H pos))

end FormsAsCovers.Blur.Flows
