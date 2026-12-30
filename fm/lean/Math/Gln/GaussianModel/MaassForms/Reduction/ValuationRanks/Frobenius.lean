import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.SoundPlaces
import Gln.GaussianModel.MaassForms.Reduction.ValuationRanks.Reductions
import Gln.GaussianModel.Foundations.Galois.EmbeddingExtension

namespace Maass.Reduction.ValuationRanks.Valuations
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Lin.Sub Filter Topology
noncomputable section

theorem eq_one_of_growth {q C : ℝ} (p : 0 < q) (h : ∀ j : ℤ, q ^ j ≤ C * (1 + j ^ 2)) : q = 1 := by
  have le {q : ℝ} (h : ∀ n : ℕ, q ^ n ≤ C * (1 + n ^ 2)) : q ≤ 1 := le_of_not_gt fun l => by
    have := ge_of_tendsto' (b := 1) (((tendsto_pow_const_div_const_pow_of_one_lt 0 l).add (tendsto_pow_const_div_const_pow_of_one_lt 2 l)).const_mul C)
      fun n => by rw [← add_div, ← mul_div_assoc, one_le_div (by positivity)]; simpa using h n
    linarith
  exact (le fun n => mod_cast h n).antisymm ((inv_le_one₀ p).1 (le fun n => by simpa using h (-n)))

variable {L k : Lin} [World L] [HasCopies L] [Sheaves L] [Places L] [Tensor k] {Θ : Integers.Theta L} {p : ℕ} {ι κ : Type} [Finite ι] [Finite κ]
  {v : L.Place} (ϖ : Powers v) {l : Filter ℝ} {x : Galois.Point L k} {A B : L.Sub ι}

def Powers.Reduces (l : Filter ℝ) (x : Galois.Point L k) : Prop :=
  ∀ ⦃ι κ : Type⦄ [Finite ι] [Finite κ] (f : Mat ι κ) (A : L.Sub ι), Tendsto (ϖ.rOn · A (.ofMat f)) l (𝓝 (rk ((x A).map f)))

theorem Powers.exists_reduces (e : IsEnd l) : ∃ (k : Lin) (_ : Tensor k) (_ : Complete k) (x : Galois.Point L k), ϖ.Reduces l x := by
  obtain ⟨k, _, x, h⟩ := ϖ.depths.exists_isReduction e Nat.hyperfilter_le_atTop
  obtain ⟨Ω, _, _, ⟨j⟩⟩ := Galois.exists_complete k
  exact ⟨Ω, ‹_›, ‹_›, ⟨⟨j.toLax.comp (x.after (udiag _ L)).toLax, by simp⟩, by simp⟩, fun _ _ _ _ f A => by
    simpa [-Hom.map_map, ← j.map_map] using h.tendsto_ultrapowerDiagonal f A⟩

def Powers.Agree (A B : L.Sub ι) : Prop := rk A = rk B ∧ Tendsto (ϖ.rOn · (A.prod B) (.ofMat (.fst + .snd))) (𝓝[>] 0) (𝓝 (rk B))

theorem eq_iff_rk {X Y : k.Sub ι} : X = Y ↔ rk X = rk Y ∧ rk ((X.prod Y).map (.fst + .snd)) ≤ rk Y := by
  rw [← Lin.Sub.sup_eq_map]
  exact ⟨by simp +contextual, fun h => eq_of_le_of_rk_le (le_sup_left.trans (eq_of_le_of_rk_le le_sup_right h.2).ge) h.1.ge⟩

variable {ϖ}

theorem Powers.Reduces.eq_iff (h : ϖ.Reduces (𝓝[>] 0) x) : x A = x B ↔ ϖ.Agree A B :=
  ⟨fun e => ⟨by simpa using congrArg rk e, by simpa [e, ← Lin.Sub.sup_eq_map] using h (.fst + .snd) (A.prod B)⟩,
    fun e => eq_iff_rk.2 (by simpa [e.1] using (tendsto_nhds_unique (h _ _) e.2).le)⟩

theorem Powers.Agree.val_eq (h : ϖ.Agree A B) : val v A = val v B := eq_iff_rk.2 <| by
  simpa [h.1] using ge_of_tendsto h.2 (eventually_nhdsWithin_of_forall fun _ p => ϖ.rk_le_rOn _ (.ofMat _) p)

theorem Powers.Multiplies.rk_map_ulim_eq {N} {θ : PartialFieldEmb N L} {t} (h : ϖ.Multiplies ϖ θ t) (pos : 0 < t) (const : constants L ≤ N) (same : SameValues v v θ)
    {𝒰 : Ultrafilter ℕ} {x : Galois.Point (FieldUltrapower 𝒰 L) k} (r : ϖ.depths.IsReduction l x) (f : Mat ι κ) {A : ℕ → L.Sub ι} (m : ∀ n, N (A n)) :
    rk ((x (ulim 𝒰 fun n => θ (A n))).map f) = rk ((x (ulim 𝒰 A)).map f) := by
  have := r.isEnd.neBot
  have lim (s) (A : ℕ → L.Sub ι) := Remote.tendsto_limUnder_of_mem (𝒱 := 𝒰) (u := fun n => ϖ.rOn s (A n) (.ofMat f)) fun n => ⟨ϖ.r_nonneg .., ϖ.r_le_card ..⟩
  have a := r.tendsto_rk f A; have b := r.tendsto_rk f fun n => θ (A n); simp only [mul_one] at a b
  refine tendsto_nhds_unique (ScalesPos.tendsto (fun s s' p l => ?_) pos r.isEnd b) a
  have k (n) := h.rOn const same f (m n) p l
  exact ⟨le_of_tendsto_of_tendsto' (lim s A) (lim (t * s') _) (k · |>.1), le_of_tendsto_of_tendsto' (lim (t * s) _) (lim s' A) (k · |>.2)⟩

namespace Sound
variable (h : Sound Θ p ϖ) {N : SubField L} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (E : GalExt Θ.field N G)
include h E

theorem tendsto_atTop (f : Mat ι κ) (m : N A) : Tendsto (ϖ.rOn · A (.ofMat f)) atTop (𝓝 (rk (A.map f))) := by
  obtain ⟨k, _, _, x, r⟩ := ϖ.exists_reduces (.inr rfl)
  obtain ⟨Ω, _, _, j, τ, e⟩ := E.isGaloisExt.extend (Integers.rich Θ.constants_le) ((x.toPPoint Θ.field).toPartialFieldEmb fun _ _ X Y a b => by
    simpa [Lin.Sub.sup_eq_map] using (tendsto_nhds_unique (h.general (.fst + .snd) (Θ.field.prod a b)).large (r _ _)).le)
  obtain ⟨g, e⟩ := E.action.conjugate τ.toSitedFieldEmbedding.toPoint ((x.toPPoint N).push j).toPoint fun _ _ X m => (e (E.fixed_action.le m)).symm
  obtain ⟨A, rfl⟩ := N.exists_incl m
  have := congrArg (fun X => rk (X.map f)) (show τ (E g (N.incl A)) = j (x (N.incl A)) by simpa using (e A).symm)
  rw [← τ.map_map f (E.mem g m), τ.rk_eq (N.map (E.mem g m)), ← (E g).map_map f m, (E g).rk_eq (N.map m), ← j.map_map, j.rk_eq] at this
  rw [this]; exact r f _

theorem finite {a : L.Map ι κ} (m : N.HasMap a) (b : Function.Bijective a) : Tendsto (ϖ.r · a) atTop (𝓝 (Nat.card κ)) ∧ Tendsto (ϖ.r · a) atBot (𝓝 0) := by
  have top {ι κ : Type} [Finite ι] [Finite κ] {a : L.Map ι κ} (m : N.HasMap a) (b : Function.Surjective a) : Tendsto (ϖ.r · a) atTop (𝓝 (Nat.card κ)) := by
    rw [← rk_top (L := L), ← a.surjective_iff.1 b, Lin.Map.range, Lin.Map.image, relImage_top]
    exact (h.tendsto_atTop E .snd m).congr' ((eventually_gt_atTop 0).mono fun _ => ϖ.rOn_graph a)
  refine ⟨top m b.2, squeeze_zero (by simp) (fun s => le_sub_iff_add_le.2 (ϖ.r_add_inverse (a.inv_comp b) (a.comp_inv b) s)) ?_⟩
  simpa using ((top (m.inv b) fun u => ⟨a u, by simp⟩).comp tendsto_neg_atBot_atTop).const_sub (Nat.card ι : ℝ)

omit [T2Space G]

theorem exists_frobenius (β : PartialFieldEmb N L) (e : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Θ.field X → β X = Fr Θ (Real.log p) X) :
    ∃ g, ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N X → ϖ.Agree (β (E g X)) X := by
  obtain ⟨k, _, _, x, r⟩ := ϖ.exists_reduces (.inl rfl)
  refine (E.conjugate_point β (.refl N) x x fun ι _ X m => .symm (r.eq_iff.2 ?_)).imp fun g k _ _ _ m => r.eq_iff.1 (k m).symm
  rw [e m]
  exact ⟨(Fr ..).rk_eq m, by simpa [h.period m, ← Lin.Sub.sup_eq_map] using (h.general (.fst + .snd) (Θ.field.prod (X := Fr Θ (Real.log p) X) (Θ.cover.act.mem _ m) m)).small⟩

omit E in
theorem multiplies (l : 1 < p) (le : Θ.field ≤ N) (θ : PartialFieldEmb N L) (e : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Θ.field X → θ X = Fr Θ (Real.log p) X)
    (k : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N X → ϖ.Agree (θ X) X) : SameValues v v θ ∧ ϖ.Multiplies ϖ θ p := by
  have same : SameValues v v θ := fun _ _ X Y x y => by rw [(k x).val_eq, (k y).val_eq]
  obtain ⟨τ, m, i⟩ := h.scale one_lt_two
  obtain ⟨t, pos, mul⟩ := Powers.HasScale.of_general (ϖ' := ϖ) (fun _ _ l => (h.scale l).imp fun _ k => ⟨le k.1, k.2⟩) same (le m) i
    (e m ▸ h.general _ (Θ.cover.act.mem _ m))
  refine ⟨same, (show t = p from ?_) ▸ mul⟩
  have step (j) : ϖ.mean (.fst + .snd) (terms Θ p (j + 1)) = t * ϖ.mean (.fst + .snd) (terms Θ p j) := by
    have m : Θ.field (terms Θ p j) := Θ.field.prod (Θ.mem _) (Θ.mem _)
    rw [show terms Θ p (j + 1) = θ (terms Θ p j) by rw [e m]; simp [terms, add_mul], Powers.mean, ← θ.map_map _ (le m), θ.rk_eq (N.map (le m))]
    exact (mul.rOn (Θ.constants_le.trans le) same _ (le m)).integral_eq (ϖ.monotone_rOn _ _) pos _
  have all (j : ℤ) : ϖ.mean (.fst + .snd) (terms Θ p j) = t ^ j * ϖ.mean (.fst + .snd) (terms Θ p 0) := by
    induction j with
    | zero => simp
    | succ n ih => rw [step, ih, zpow_add_one₀ pos.ne']; ring
    | pred n ih => rw [← mul_right_inj' pos.ne', ← step, sub_add_cancel, ih, zpow_sub_one₀ pos.ne']; field_simp
  obtain ⟨C, g⟩ := h.growth
  refine eq_of_div_eq_one (eq_one_of_growth (C := C / ϖ.mean (.fst + .snd) (terms Θ p 0)) (by positivity) fun j => ?_)
  rw [div_zpow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (g 0).1]; linarith [all j, (g j).2]

end Sound
end
end Maass.Reduction.ValuationRanks.Valuations
