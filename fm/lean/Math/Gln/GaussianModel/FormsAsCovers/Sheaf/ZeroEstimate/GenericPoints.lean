import Gln.GaussianModel.FormsAsCovers.Sheaf.ZeroEstimate.Defs

noncomputable section

namespace FormsAsCovers.Sheaf.Zero
open GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Set Function

variable {K F : Type} [OpField K] [OpField F] [Consts K F]

theorem exists_points {I : Type} {V : Ultrafilter I} {p : I → F → K} (h : IsPoints V p) : ∃ P : Points K F, ∀ v ω, P.val v ω ∈ range p := by
  generalize e : range p = A
  obtain ⟨I, U, p, ⟨u, top⟩, h, sub⟩ : ∃ (I : Type) (U : Ultrafilter I) (p : I → F → K), GaussianFoundations.Unbounded (U : Filter I) ∧ IsPoints U p ∧ ∀ i, p i ∈ A :=
    ⟨I × ℕ, .of (↑V ×ˢ atTop), _, ⟨_, tendsto_snd.mono_left (Ultrafilter.of_le _)⟩, h.comp (tendsto_fst.mono_left (Ultrafilter.of_le _)), fun _ => e ▸ mem_range_self _⟩
  obtain ⟨W, fresh⟩ := exists_iterate U
  have proj k : Tendsto (fun ω : ℕ → I => ω k) W U := fun S m => (fresh ∅ k (by simp) fun _ x => x ∈ S).2 (.of_forall fun _ => m)
  have : GaussianFoundations.Unbounded (W : Filter (ℕ → I)) := ⟨_, top.comp (proj 0)⟩
  choose P rep const using fun k => (h.comp (proj k)).exists_hom (.id K)
  let N (Φ : Set I → Prop) S := ∀ᶠ x in U, Φ (insert x S)
  have same (B : Finset ℕ) (Φ : Set I → Prop) S : (∀ᶠ ω : ℕ → I in W, Φ (ω '' B ∪ S)) ↔ N^[B.card] Φ S := by
    induction B using Finset.induction_on_max generalizing Φ with
    | empty => simp
    | insert k B l i =>
      rw [Finset.card_insert_of_notMem fun m => (l k m).false, iterate_succ_apply, ← i]
      refine .trans ?_ (fresh B k l fun T x => Φ (insert x (T ∪ S)))
      simp [image_insert_eq, insert_union]
  have lim {κ : Type} [Fintype κ] (V : κ → F) (B : Finset ℕ) :
      Tendsto (fun ω : ℕ → I => rowRank ((fun x a => p x (V a)) '' (ω '' B))) W (𝓝 (rankAt P B (range V))) :=
    rankAt_range P B V ▸ (tendsto_rowRank (fun k a => rep k (V a)) B.finite_toSet).congr fun ω => by simp only [image_image]; rfl
  have iter {κ : Type} [Fintype κ] (V : κ → F) (B : Finset ℕ) {S} (m : S ∈ 𝓝 (rankAt P B (range V))) :
      N^[B.card] (fun T => rowRank ((fun x a => p x (V a)) '' T) ∈ S) ∅ := (same ..).1 (by simpa only [union_empty] using (lim V B).eventually_mem m)
  have even {B B' : Finset ℕ} {V : Set F} (f : V.Finite) (e : B.card = B'.card) : rankAt P B V = rankAt P B' V := by
    obtain ⟨n, V, -, rfl⟩ := f.fin_param
    refine tendsto_nhds_unique (lim V B) fun S m => ((same B _ _).2 (e ▸ iter V B' m)).mono ?_
    simp
  have next {κ : Type} [Fintype κ] (V : κ → F) n : Tendsto (fun ω : ℕ → I => rowRank (insert V ((fun x a => emb K F (p x (V a))) '' (ω '' Finset.range n)))) W
      (𝓝 (rankAt P (.range (n + 1)) (range V))) := by
    obtain ⟨φ, r, c⟩ := h.exists_hom (.id K)
    refine (closed_nhds_basis _).tendsto_right_iff.2 fun S ⟨m, cl⟩ => ?_
    refine ((fresh (.range n) n (by simp) fun T x => rowRank ((fun x a => p x (V a)) '' insert x T) ∈ S).1
      (by simpa only [Finset.range_add_one, Finset.coe_insert, image_insert_eq] using (lim V _).eventually_mem m)).mono fun ω => cl.mem_of_tendsto ?_
    rw [← rowRank_map φ.toRingHom (toFinite _)]
    simpa [image_insert_eq, image_image, c] using
      tendsto_rowRank_insert (fun x a => Rep.const (p x (V a))) (fun a => r (V a)) (toFinite (ω '' Finset.range n))
  have generic : Grand.Variety.IsGeneric (Power.diag W) P := ⟨const, even, fun {B V Λ} n f l => by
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
  let W₂ := W.bind fun ω => W.map (ω, ·)
  have proj₂ k : Tendsto (fun ω : (ℕ → I) × (ℕ → I) => Sum.elim ω.1 ω.2 k) W₂ U := fun S m => by
    change ∀ᶠ ω : ℕ → I in W, ∀ᶠ ω' : ℕ → I in W, Sum.elim ω ω' k ∈ S
    cases k <;> simpa using (proj _).eventually_mem m
  choose Q rep₂ const₂ using fun k => (h.comp (proj₂ k)).exists_hom (.id K)
  have eq {B : Finset (ℕ ⊕ ℕ)} {V : Set F} (f : V.Finite) : rankAt Q B V = rankAt P (.range B.card) V := by
    obtain ⟨n, V, -, rfl⟩ := f.fin_param
    refine (rankAt_range ..).trans (tendsto_nhds_unique (tendsto_rowRank (fun k a => rep₂ k (V a)) B.finite_toSet) fun S m => ?_)
    have := iter V _ m
    rw [Finset.card_range, ← B.card_toLeft_add_card_toRight, iterate_add_apply, ← same] at this
    refine this.mono fun ω k => ((same ..).2 k).mono fun ω' k => ?_
    change rowRank _ ∈ S
    convert k using 2
    ext r; simp [or_comm, or_and_right, exists_or]
  exact ⟨⟨_, W, P, generic, _, fun k => h.comp (proj k), rep, Q, ⟨const₂, fun f e => by rw [eq f, eq f, e], fun {B V Λ} n f l => by
    simpa [eq f] using generic.le (B := .range B.card) (by simpa using n.ne_empty) f l⟩, fun v => rep₂ (.inl v), fun v => rep₂ (.inr v)⟩, fun _ _ => sub _⟩

instance [h : HasPoints K F] : Nonempty (Points K F) := let ⟨_, _, _, h⟩ := h.points; (exists_points h).nonempty

end FormsAsCovers.Sheaf.Zero
