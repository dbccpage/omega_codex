import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Isolation.Sum
import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.Plateau
import Gln.GaussianModel.SteinbergRankThree.Frames.Conjugates

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Real Isolation

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] {s : Finset Φ} {γ : Profile G} {A : Ω.Sub Unit} {ε : ℝ}

namespace Isolation
variable (R : v.Symmetries Φ)

theorem excess_top_act (a : R.field A) (φ) : exc ⊤ (R.act φ A) = exc ⊤ A := by simpa using (R.act φ).toPartialRankEmbedding.exc_apply_apply R.field.top a

theorem exists_has (h : R.HasFractions) (e : ∀ φ ∈ s, S.IsCell ((R.scaling φ).app γ)) (p : 0 < ε) : ∃ B, R.field B ∧ 0 < exc ⊤ B ∧
    ∀ φ ∈ s, ∀ r, ∃ w, v.Has ε w (exp r • (R.scaling φ).app γ) (R.conj (R.Fr r * φ) (sys ⊤ B)) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨⊥, R.field.bot, by simp, by simp⟩
  | cons φ s _ ih =>
    simp only [Finset.forall_mem_cons] at e ⊢
    obtain ⟨A, a, q, H⟩ := ih e.2
    obtain ⟨B, ⟨b, -⟩, K⟩ := h e.1.ne_zero e.1.small le_rfl ε p
    have c := R.act.mem φ⁻¹ b
    have x : (sys ⊤ A).Over R.const R.field := Sys.over_sys.2 ⟨R.const.top, a, q⟩
    have y : (sys ⊤ (R.act φ⁻¹ B)).Over R.const R.field :=
      Sys.over_sys.2 ⟨R.const.top, c, by simpa [excess_top_act R b] using (K 0).over.pos⟩
    obtain ⟨g, i⟩ := exists_indep A (R.act φ⁻¹ B)
    have eq : sys ⊤ (A ⊔ perm g (R.act φ⁻¹ B)) = sys ⊤ A * sys ⊤ (R.act φ⁻¹ B) := by
      obtain ⟨U, o, o'⟩ := i
      rw [← sys_perm g ⊤ (R.act φ⁻¹ B), sys_mul (by simp) o (by simp) o']; simp
    refine ⟨_, R.field.sup a (R.field.perm_mem g c), by simpa [← eq] using (x.mul y).pos, ?_⟩
    simp only [eq, R.conj_mul _ x y]
    refine ⟨fun r => ⟨_, Has.mul_left (w := exp r * (S.bound * ((R.scaling φ).app γ).peak)) ?_ (R.over_conj _ x)⟩,
      fun χ m r => (H χ m r).imp fun _ h => h.mul_right (R.over_conj _ y)⟩
    rw [R.conj_sys _ R.const.top c, ← R.act.mul_apply _ _ b, R.Fr_comm, inv_mul_cancel_left]; simpa using K r

theorem exists_profiles (s : Finset Φ) : ∃ γ Ψ : Profile G, Margin γ.star γ Ψ ∧ ∀ φ ∈ s,
    S.IsCell ((R.scaling φ).app γ) ∧ tsupport ((R.scaling φ).app γ.star) ⊆ S.nhd ∧ tsupport ((R.scaling φ).app Ψ) ⊆ S.nhd := by
  obtain ⟨Ψ, one, l, -⟩ := exists_profile_nhds ((eventually_all_finset s).2 fun φ _ =>
    ((map_continuous (R.scaling φ).aut).tendsto' 1 1 (map_one _)).eventually_mem S.nhd_mem)
  have c := R.thin_all (t := s) fun _ _ => S.thin_isCell
  obtain ⟨γ, a, le, b, m⟩ := (c.and ((thin_le_profile (ψ := Ψ.lower 2⁻¹) (by norm_num [one.self_of_nhds])).and
    (tendsto_star_thin.eventually (c.and (Ψ.inside_lower (inv_pos.2 two_pos)).margin_left)))).exists
  refine ⟨γ, Ψ, margin_mono m le_rfl le le_rfl, fun φ i => ⟨a φ i, (b φ i).small, ?_⟩⟩
  rw [Scaling.tsupport_app, Set.image_subset_iff]
  exact closure_minimal (fun g n => l n φ i) (S.compact_nhd.isClosed.preimage (map_continuous _))

end Isolation

theorem Setting.hasIsolation (R : v.Setting Φ) (e : R.HasEquations) (f : R.HasFractions) : R.HasIsolation := fun s t p δ d => by
  have q : 0 < δ / 4 := by positivity
  obtain ⟨γ, Ψ, mar, small⟩ := exists_profiles R.toSymmetries s
  obtain ⟨B, b, pos, has⟩ := exists_has R.toSymmetries f (fun φ m => (small φ m).1) (show 0 < δ / 9 by positivity)
  obtain ⟨θ, z, still⟩ := R.still b _ (mul_pos q pos)
  choose V n still using still
  obtain ⟨r, rfl⟩ : ∃ r, θ * exp r = t := ⟨log (t / θ), by rw [exp_log (by positivity)]; field_simp⟩
  have flow {φ α} (h : tsupport ((R.scaling φ).app α) ⊆ S.nhd) : tsupport ((R.scaling (R.Fr r * φ)).app α) ⊆ S.nhd :=
    R.app_Fr_mul .. ▸ (Divisor.tsupport_smul_subset ..).trans h
  filter_upwards [e s ((R.scaling (R.Fr r)).app Ψ) (fun φ m => R.app_mul .. ▸ flow (small φ m).2.2) _ p _ q, plateau_peak, plateau_ne_zero,
    (eventually_all_finset s).2 fun φ _ => (R.scaling φ).tendsto_app_plateau.eventually (plateau_support (inter_mem S.nhd_mem (n (R.Fr r * φ))))]
    with ψ ⟨Y, A, y, a, eq⟩ peak ne tiny
  obtain ⟨U, c, oY, oA⟩ := Site.exists_large ((eventually_on Y).and (eventually_on A))
  obtain ⟨g, o⟩ := exists_on_compl c (R.act (R.Fr r) B)
  have k := R.field.perm_mem g (R.act.mem (R.Fr r) b)
  have conj φ : R.act φ (perm g (R.act (R.Fr r) B)) = perm g (R.act (R.Fr r * φ) B) := by
    rw [R.act.mul_apply _ _ b, (R.act φ).map_perm g (R.act.mem _ b)]
  generalize perm g (R.act (R.Fr r) B) = K at o k conj
  have rank φ : exc ⊤ (R.act φ K) = exc ⊤ B := by rw [conj, excess_top_perm, excess_top_act _ b]
  have mem φ {X : Ω.Sub Unit} (x : R.field X) := R.field_le (R.act.mem φ x)
  have total : exc ⊤ (K ⊔ A) = exc ⊤ B * exc ⊤ A := by
    rw [excess_sup_of_indep₂ .top_left (On.indep_compl oA o).symm, ← rank 1, excess_top_act _ k]
  obtain rfl | ⟨χ, i⟩ := s.eq_empty_or_nonempty
  · exact ⟨B, B, 0, b, b, pos, by simp⟩
  obtain ⟨w, H⟩ := ((eventually_all_finset s).2 fun φ m => show ∀ᶠ w in atTop, ∀ᶠ β in thin G,
      v.Isolates δ w ((R.scaling φ).app ψ) β (R.act φ (K ⊔ Y)) (R.act φ (K ⊔ A)) by
    obtain ⟨w, h⟩ := has φ m r
    rw [R.conj_sys _ R.const.top b, ← sys_perm g, ← conj, ← R.app_Fr_mul] at h
    obtain ⟨w, h⟩ := isolates_sum (R.app_mul .. ▸ eq φ m)
      (exists_kills (Scaling.app_star .. ▸ flow (small φ m).2.1) (Scaling.app_star .. ▸ (R.scaling (R.Fr r * φ)).margin_app.2 mar)
        (by simpa using h) (by linarith : 2 * (δ / 9) < δ / 4))
      (flow (small φ m).2.2) (R.app_ne_zero φ ne) q (rank φ ▸ pos) (mem φ k) (mem φ a) (mem φ y) c ((R.act φ).on k o) ((R.act φ).on a oA)
      ((R.act φ).on y oY)
    rw [(R.act φ).map_sup k y, (R.act φ).map_sup k a]
    exact (eventually_ge_atTop w).mono fun _ l => h.mono fun _ h => h.mono (by linarith) l).exists
  refine ⟨_, _, w, R.field.sup k y, R.field.sup k a, total ▸ mul_pos pos (excess_top_act _ a χ ▸ (eq χ i).pos), fun φ m => ?_, R.thin_all H⟩
  obtain ⟨u, l⟩ := Set.subset_inter_iff.1 (tiny φ m)
  have cell : S.IsCell _ := ⟨u, R.app_ne_zero φ ne⟩
  have x := still _ _ l (by rw [Scaling.peak_app, peak, R.scale_Fr_mul]; exact le_of_eq (by ring))
  rw [← v.acts_perm cell (mem _ b) g, ← conj] at x
  have := exc_nonneg ⊤ (R.act φ A); have := exc_nonneg ⊤ (R.act φ K)
  grw [(R.act φ).map_sup k y, (R.act φ).map_sup k a, acts_sum cell (mem φ k) (mem φ a) ((R.act φ).on k o) ((R.act φ).on a oA) ((R.act φ).on y oY), x,
    (eq φ m).holds, rank, excess_top_act _ a, total]
  nlinarith [mul_nonneg pos.le (exc_nonneg ⊤ A)]

end SteinbergRankThree.Surface.Var
