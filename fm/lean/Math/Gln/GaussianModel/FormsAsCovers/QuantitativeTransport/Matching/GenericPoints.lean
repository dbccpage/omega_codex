import Gln.GaussianModel.AllRanks.Transport.GenericPoints

noncomputable section
namespace FormsAsCovers.Rate.Match
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology MulOpposite Grand.Variety

variable {K F R κ : Type} [OpField K] [OpField F] [OpField R] [Consts K F] [Fintype κ]

theorem rowRank_insert_le {v : κ → R} {C} {z : R} (h : ∀ x ∈ annihilatorSubmodule C, z ∣ ∑ a, v a * x a) : rowRank (insert v C) ≤ rowRank C + ‖z‖ := by
  rw [rowRank_insert]; gcongr
  refine ENNReal.toReal_le_of_le_ofReal (norm_nonneg _) (le_trans (Rk.mono_left ?_) (Rk_smul_le z (1 : R) ⊥))
  rintro _ ⟨x, m, rfl⟩
  obtain ⟨c, e⟩ := h x m
  exact Submodule.mem_span_singleton.2 ⟨op c, by simpa using e.symm⟩

variable (F) in
theorem exists_points [HasPoints K F] (j : K →ₒ R) : ∃ (I : Type) (W : Ultrafilter I) (_ : GaussianFoundations.Unbounded (W : Filter I)) (p : ℕ → F →ₒ Power R W),
    IsGeneric ((Power.diag W).comp j) p ∧ ∀ (κ : Type) [Fintype κ] (V : κ → F) (u : κ → R) (δ ε : ℝ), ∀ n > 0, excess K (n : ℕ) (range V) ∅ < δ →
      (∀ (A : Matrix (Fin n) κ K) (y : F), ‖y‖ ≤ δ → (∀ c : κ → K, (∀ v, ∑ a, A v a * c a = 0) → y ∣ ∑ a, V a * emb K F (c a)) →
        ∃ z : R, ‖z‖ ≤ ε ∧ ∀ x : κ → R, (∀ v, ∑ a, ev (j (A v a)) * x a = 0) → z ∣ ∑ a, u a * x a) →
      ∃ z, ‖z‖ ≤ ε ∧ ∀ x : κ → Power R W, (∀ k < n, ∑ a, ev (p k (V a)) * x a = 0) → z ∣ ∑ a, Power.diag W (u a) * x a := by
  obtain ⟨I, U, p, ⟨u, top⟩, h⟩ : ∃ (I : Type) (U : Ultrafilter I) (p : I → F → K), GaussianFoundations.Unbounded (U : Filter I) ∧ IsPoints U p :=
    let ⟨I, V, _, h⟩ := HasPoints.points (K := K) (F := F)
    ⟨I × ℕ, .of (↑V ×ˢ atTop), _, ⟨_, tendsto_snd.mono_left (Ultrafilter.of_le _)⟩, h.comp (tendsto_fst.mono_left (Ultrafilter.of_le _))⟩
  obtain ⟨W, fresh⟩ := exists_iterate U
  choose P rep const using fun k => (h.comp (W := W) (f := (· k)) fun S m => (fresh ∅ k (by simp) fun _ x => x ∈ S).2 (.of_forall fun _ => m)).exists_hom j
  have same (B : Finset ℕ) (Φ : Set I → Prop) : (∀ᶠ ω : ℕ → I in W, Φ (ω '' B)) ↔ (fun Φ S => ∀ᶠ x in U, Φ (insert x S))^[B.card] Φ ∅ := by
    induction B using Finset.induction_on_max generalizing Φ with
    | empty => simp
    | insert k B l i =>
      rw [Finset.card_insert_of_notMem fun m => (l k m).false, iterate_succ_apply, ← i, ← fresh B k l fun S x => Φ (insert x S)]
      simp [image_insert_eq]
  have lim {κ : Type} [Fintype κ] (V : κ → F) (B : Finset ℕ) :
      Tendsto (fun ω : ℕ → I => rowRank ((fun x a => p x (V a)) '' (ω '' B))) W (𝓝 (rankAt P B (range V))) :=
    rankAt_range P B V ▸ (tendsto_rowRank (fun k a => rep k (V a)) B.finite_toSet).congr fun ω => by
      rw [← rowRank_map j.toRingHom (toFinite _)]; simp only [image_image]; rfl
  have even {B B' : Finset ℕ} {V : Set F} (f : V.Finite) (e : B.card = B'.card) : rankAt P B V = rankAt P B' V := by
    obtain ⟨n, V, -, rfl⟩ := f.fin_param
    refine tendsto_nhds_unique (lim V B) fun S m => ?_
    have k B := same B fun T => rowRank ((fun x a => p x (V a)) '' T) ∈ S
    exact (k B).2 (e ▸ (k B').1 (lim V B' m))
  have next {κ : Type} [Fintype κ] (V : κ → F) n : Tendsto (fun ω : ℕ → I => rowRank (insert V ((fun x a => emb K F (p x (V a))) '' (ω '' Finset.range n)))) W
      (𝓝 (rankAt P (.range (n + 1)) (range V))) := by
    obtain ⟨φ, r, c⟩ := h.exists_hom (.id K)
    refine (closed_nhds_basis _).tendsto_right_iff.2 fun S ⟨m, cl⟩ => ?_
    refine ((fresh (.range n) n (by simp) fun T x => rowRank ((fun x a => p x (V a)) '' insert x T) ∈ S).1
      (by simpa only [Finset.range_add_one, Finset.coe_insert, image_insert_eq] using (lim V _).eventually_mem m)).mono fun ω => cl.mem_of_tendsto ?_
    rw [← rowRank_map φ.toRingHom (toFinite _)]
    simpa [image_insert_eq, image_image, c] using
      tendsto_rowRank_insert (fun x a => Rep.const (p x (V a))) (fun a => r (V a)) (toFinite (ω '' Finset.range n))
  have generic : IsGeneric ((Power.diag W).comp j) P := ⟨const, even, fun {B V Λ} n f l => by
    rw [even f (Finset.card_range _).symm]
    obtain ⟨_, V, -, rfl⟩ := f.fin_param
    have step k : excess K Λ (range V) ∅ ≤ rankAt P (.range k) (range V) / Λ + (rankAt P (.range (k + 1)) (range V) - rankAt P (.range k) (range V)) := by
      refine ge_of_tendsto' (((lim V _).div_const Λ).add ((next V k).sub (lim V _))) fun ω => ?_
      obtain ⟨y, e, d⟩ := exists_rowRank_insert V ((fun x a => emb K F (p x (V a))) '' (ω '' Finset.range k))
      rw [e, ← image_image (fun (r : _ → K) a => emb K F (r a))]
      erw [rowRank_map (emb K F).toRingHom (toFinite _), add_sub_cancel_left]
      refine excess_le (div_nonneg ENNReal.toReal_nonneg l.le) ?_
      rw [mul_div_cancel₀ _ l.ne', rowRank, ENNReal.ofReal_toReal (by simp), ← range_comb, Rk.range_left]
      refine Rk.anti_right fun c m => Submodule.mem_sup_right (d (fun a => emb K F (c a)) (mem_nullSpace.2 (forall_mem_image.2 fun x i => ?_)))
      simpa using congrArg (emb K F) (mem_nullSpace.1 m _ ⟨x, i, rfl⟩)
    have := Finset.card_nsmul_le_sum (.range B.card) (fun k => rankAt P (.range (k + 1)) (range V) - rankAt P (.range k) (range V))
      (excess K Λ (range V) ∅ - rankAt P (.range B.card) (range V) / Λ) fun k m => sub_le_iff_le_add'.2 <| (step k).trans <| by
        gcongr; simp only [rankAt_range]; exact rowRank_mono (image_mono (by simpa using (Finset.mem_range.1 m).le))
    rw [Finset.sum_range_sub fun k => rankAt P (.range k) (range V), Finset.card_range, nsmul_eq_mul] at this
    replace := (le_div_iff₀' (by simpa)).2 (this.trans (sub_le_self _ ENNReal.toReal_nonneg))
    rw [add_mul, inv_mul_eq_div, inv_mul_eq_div]; linarith⟩
  refine ⟨_, W, ⟨fun ω => u (ω 0), top.comp (f := fun ω : ℕ → I => ω 0) fun S m => (fresh ∅ 0 (by simp) fun _ x => x ∈ S).2 (.of_forall fun _ => m)⟩, P, generic, fun κ _ V u δ ε n z few small => ?_⟩
  have step : rankAt P (.range (n + 1)) (range V) - rankAt P (.range n) (range V) < δ := by
    refine lt_of_le_of_lt (le_of_mul_le_mul_left (a := (n : ℝ)) (le_trans ?_ (by simpa using generic.rankAt_le (B := .range n) (V := range V))) (by simpa)) few
    refine le_trans (by simp) ((Finset.card_nsmul_le_sum (.range n) _ (rankAt P (.range (n + 1)) (range V) - rankAt P (.range n) (range V)) fun k m => ?_).trans
      ((Finset.sum_range_sub (fun k => rankAt P (.range k) (range V)) n).trans_le (sub_le_self _ ENNReal.toReal_nonneg)))
    replace m := (Finset.mem_range.1 m).le
    rw [even (B := .range (k + 1)) (B' := insert n (.range k)) (finite_range V) (by simp [m]), Finset.range_add_one]
    simp only [rankAt_range, Finset.coe_insert, image_insert_eq, rowRank_insert, add_sub_cancel_left]
    exact ENNReal.toReal_mono (by simp) (Rk.mono_left (Submodule.map_mono (biInf_mono (image_mono (by simpa)))))
  obtain ⟨y, e, d⟩ := exists_rowRank_insert (fun a => Power.diag W (u a)) ((fun k a => ev (P k (V a))) '' Finset.range n)
  refine ⟨y, ?_, fun x k => d x (by simpa)⟩
  have r k a := (rep k (V a)).move GaussianFoundations.TestsBoundedBy.even
  rw [← sub_eq_of_eq_add' e]
  refine le_of_tendsto ((tendsto_rowRank_insert (s := fun k a => ev (P k (V a))) r (fun a => .const (u a)) (Finset.range n).finite_toSet).sub
    (tendsto_rowRank (s := fun k a => ev (P k (V a))) r (Finset.range n).finite_toSet)) ((((next V n).sub (lim V _)).eventually_le_const step).mono fun ω l => ?_)
  obtain ⟨y, e, d⟩ := exists_rowRank_insert V ((fun x a => emb K F (p x (V a))) '' (ω '' Finset.range n))
  rw [e, ← image_image (fun (r : _ → K) a => emb K F (r a))] at l
  erw [rowRank_map (emb K F).toRingHom (toFinite _), add_sub_cancel_left] at l
  obtain ⟨z, le, k⟩ := small (fun v a => p (ω v) (V a)) y l fun c m => d _ (mem_nullSpace.2 (forall_mem_image.2 (forall_mem_image.2 fun v i => by
    simpa using congrArg (emb K F) (m ⟨v, by simpa using i⟩))))
  exact sub_le_iff_le_add'.2 (le_add_of_le_add_left (rowRank_insert_le fun x m => k x fun v => by exact mem_nullSpace.1 m _ ⟨v, by simp, rfl⟩) le)

end FormsAsCovers.Rate.Match
