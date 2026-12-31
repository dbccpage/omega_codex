import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.GeneralSection
import Gln.GaussianModel.SteinbergForms.Cycles.Splitting.ApproximateDiagramChase
import Gln.GaussianModel.SteinbergForms.Cycles.Basic
import Gln.GaussianModel.SteinbergForms.Minors.Modules.Flat.DiagonalSums
import Gln.GaussianModel.MaassForms.RichFields.Hall

noncomputable section
namespace SteinbergForms.Cycle.Good
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Lin.Sub Maass Maass.Hall Filter Topology Set
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} {F : S.Ground} {k : SubField Ω} {U R : Set Site}
  {N : Ω.Sub Unit} {r ε : ℝ} {T M : Frame Ω G P} {ψ : Cell G}

private theorem inf_sup_le_of_indep {A A' B : Ω.Sub Unit} (a : Indep A B) (b : Indep A' B) : A ⊓ (A' ⊔ B) ≤ A ⊓ A' ⊔ B := by
  have := inf_sup_pow a b
  rw [Lin.Sub.pow_unit] at this; exact this ▸ inf_le_inf_right _ le_sup_left

theorem exists_isHall_emb {ι : Type} [Finite ι] {J : Ω.Sub ι} (h : k.Rich) (s : U.Countable) (cR : R.Countable) (n : k N) (oN : On U N) (lo : 0 ≤ r) (hi : r ≤ rk N)
    (e : 0 < ε) (j : k J) : ∃ (Q A C : _) (φ : Emb Ω Ω), k A ∧ rk A = r ∧ Disjoint R Q ∧ IsHall U Q N A ε C ∧ dist N (φ N) + dist J (φ J) < ε ∧
      ∀ X : Ω.Sub Unit, (On Qᶜ X → C (φ X)) ∧ (On (U ∪ Q)ᶜ X → φ X = X) ∧ (On U X → On (U ∪ Q) (φ X)) := by
  obtain ⟨σ, d, fix⟩ := exists_exchange s cR
  obtain ⟨A, a, off, p, near⟩ := swaps_baseConstants h.swaps σ (R \ U) (cR.mono sdiff_subset) (fun x _ => fix x (by grind))
    ((old k).perm_mem σ⁻¹ (Class.prod _ (le_baseConstantPart n) (le_baseConstantPart j))) ε e
  obtain ⟨φ, same⟩ := exists_emb p
  obtain ⟨T, l, c, oA⟩ := On.exists_countable off
  simp only [same, perm_perm_inv, Lax.map_prod, dist_prod] at near
  obtain ⟨Q, B, C, g, rG, -, dQ, hall, mem⟩ := exists_isHall_of_turn (T := T \ U ∪ σ ⁻¹' U) (N' := perm σ⁻¹ N) (ε := ε) h s
    ((c.mono sdiff_subset).union (s.preimage σ.injective)) (by venn d) cR (le_baseConstantPart a) p (On.mono oA (by venn)) n oN
    (On.inr (on_perm.1 (by simpa))) (by rw [same, dist_comm]; exact near.trans_le' (le_add_of_nonneg_right dist_nonneg)) lo hi
  refine ⟨_, B, C, φ.comp (perm σ⁻¹), g, rG, by venn d l dQ, hall, by rwa [dist_comm N, dist_comm J], fun X => ⟨fun o => ?_, fun o => ?_, fun o => ?_⟩⟩ <;>
    rw [show φ.comp (perm σ⁻¹) X = φ (perm σ⁻¹ X) from rfl, ← same]
  · refine mem (On.mono (S := σ ⁻¹' (T \ U ∪ σ ⁻¹' U ∪ Q)ᶜ) (on_perm.1 (by rwa [perm_perm_inv])) fun x => ?_)
    have a := fix x; have b := fun h => σ.injective (fix (σ x) h); have c := hall.disjoint
    venn a b c d dQ
  · rw [show perm σ⁻¹ X = X from On.fixed o fun x m => σ.symm_apply_eq.2 (fix x (by grind)).symm]; exact p.pack_left (On.indep o oA (by venn))
  · exact Class.pack _ (Class.packAlong _ (On.mono oA (by venn))) (Class.left _ (On.mono (S := σ ⁻¹' U) (on_perm.1 (by rwa [perm_perm_inv])) (by venn)))

theorem exists_near_kernels (m : S.Fits M ψ) (t : S.Fits T ψ) (d : Disjoint M.sites T.sites) (e : 0 < ε) : ∃ δ > 0, ∀ φ : Emb Ω Ω, (∀ x χ, φ (M.K x χ) = M.K x χ) →
    (∀ x χ, On M.sitesᶜ (φ (T.K x χ))) → dist (M.D T ψ) (φ (M.D T ψ)) ≤ δ → ∀ x, dist (T.K x ψ) (φ (T.K x ψ)) ≤ ε := by
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt (div_pos e (show 0 < 6 by simp)) T.unit
  obtain ⟨a, q, lo⟩ := ψ.exists_lower_area p; obtain ⟨χ, i, -, -, hi⟩ := ψ.exists_outside univ_mem p
  obtain ⟨C, n, c, margin, graphs⟩ := (Cell.thin_ne_zero.and ((S.thin_fits m.mem).and (i.margin_right.and (ψ.thin_inGraphs q)))).exists
  have pos := mul_pos M.unit_pos (Cell.area_pos.2 n)
  refine ⟨M.unit * C.area * (ε / 6), by positivity, fun φ fix off near x => ?_⟩
  have l := φ.mono ((S.le_D_sup (A := 0) m t d c x (by simpa using margin)).trans (sup_le_sup_left inf_le_left _))
  rw [φ.map_inf, φ.map_sup, fix, fix, M.K_zero] at l
  have b := (excess_mono₃ l (sup_le ((M.D_le_box T x graphs).trans (sup_le_sup inf_le_left inf_le_right)) le_sup_left)).trans (excess_sup_right_le ..)
  rw [Split.excess_inf_sup_eq_mul₅ M.on_space (M.on_K ..) (off ..) (On.mono (T.on_K ..) d.subset_compl_left), S.exc_K c] at b
  rw [dist_eq_excess_add_excess] at near ⊢
  have b : exc (φ (T.K x χ)) (T.K x (ψ.lower a)) ≤ ε / 6 := le_of_mul_le_mul_left (by linarith [exc_nonneg (M.D T ψ) (φ (M.D T ψ))]) pos
  have u := T.exc_le x i.le; have v := T.exc_le x (ψ.lower_le_self a); rw [← φ.excess_hom_eq] at u
  have s : exc (T.K x ψ) (φ (T.K x ψ)) = exc (φ (T.K x ψ)) (T.K x ψ) := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, φ.rk_eq, inf_comm]
  nlinarith [excess_triangle₄ (φ (T.K x ψ)) (φ (T.K x χ)) (T.K x ψ), excess_triangle₄ (φ (T.K x χ)) (T.K x (ψ.lower a)) (T.K x ψ), T.unit_pos]

theorem dist_box {X Z K K' : Ω.Sub Unit} (x : On Uᶜ X) (z : On Uᶜ Z) (a : On U K) (b : On U K') : dist (X ⊓ (Z ⊔ K)) (X ⊓ (Z ⊔ K')) = exc X Z * dist K K' := by
  have e {K K' : Ω.Sub Unit} (a : On U K) (b : On U K') : exc (X ⊓ (Z ⊔ K)) (X ⊓ (Z ⊔ K')) = exc X Z * exc K K' := by
    rw [← Split.excess_inf_sup_eq_mul₅ x z (by simpa) (by simpa), excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_eq_left.2 (inf_le_left (a := X)), ← excess_eq_rank_sub_rank_inf₂]
    refine (excess_mono₃ (inf_le_inf_left _ le_sup_right) le_rfl).antisymm' ?_
    refine (excess_mono₃ ((le_inf (inf_sup_le_of_indep (On.indep_compl a x).symm (On.indep_compl a z).symm) inf_le_left).trans_eq
      (sup_inf_assoc_of_le K inf_le_left)) le_rfl).trans ?_
    grw [excess_sup_le₂, excess_eq_zero₂.2 (le_sup_of_le_left inf_le_right : X ⊓ Z ≤ Z ⊔ K'), zero_add, inf_comm]
  rw [dist_eq_excess_add_excess, dist_eq_excess_add_excess, e a b, e b a, mul_add]

variable (F T ψ U ε) in
structure Best (A : Ω.Sub Unit) : Prop where
  const : F.const A
  subset : T.sites ⊆ U
  on_sub : On U A
  le : A ≤ T.space
  crowd {κ : Type} [Fintype κ] (y : κ → P) {W X Y : Ω.Sub Unit} {Z : κ → Ω.Sub Unit} : On Uᶜ W → On Uᶜ X → On Uᶜ Y → (∀ j, On Uᶜ (Z j)) →
    letI K := W ⊓ (Y ⊔ X ⊓ Finset.univ.inf fun j => X ⊓ (Z j ⊔ T.K (y j) ψ)) ⊓ T.space
    ∃ C, (∀ V, On V K → On (V \ T.sites) C) ∧ rk (K ⊓ A) + (rk T.space - rk A) * rk C ≤ rk (K ⊓ C) + ε * (rk W + ∑ j, exc X (Z j))

theorem Best.mono {A δ} (h : Best F U ε T ψ A) (l : U ⊆ R) (e : ε ≤ δ) : Best F R δ T ψ A :=
  have m {X : Ω.Sub Unit} (o : On Rᶜ X) := On.mono o (compl_subset_compl.2 l)
  ⟨h.const, h.subset.trans l, On.mono h.on_sub l, h.le, fun y _ _ _ _ a b c d => (h.crowd y (m a) (m b) (m c) (m <| d ·)).imp fun _ => .imp_right
    (·.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right e (add_nonneg (rk_nonneg _) (Finset.sum_nonneg fun _ _ => exc_nonneg ..)))))⟩

theorem Best.exists_le {A δ} (h : Best F U δ T ψ A) (m : T ∈ F.frames) (t : S.Fits T ψ) (u : U.Countable) (pos : 0 ≤ δ) (lo : 0 ≤ r) (hi : r ≤ rk A) (e : 0 < ε) :
    ∃ V B, V.Countable ∧ U ⊆ V ∧ B ≤ A ∧ rk B = r ∧ Best F V (δ + 2 * ε) T ψ B := by
  obtain ⟨M, n, w, d⟩ := F.exists_frame_off u T.width_pos
  have f := t.of_width_le (F.subset n) w.ge
  obtain ⟨η, p, near⟩ := exists_near_kernels f t (d.mono_right h.subset) e
  obtain ⟨Q, B, C, φ, b, rank, far, H, small, props⟩ := exists_isHall_emb F.rich u M.countable h.const h.on_sub lo hi (lt_min e p) (F.const_D n m (d.mono_right h.subset) f t)
  rw [lt_min_iff] at small
  have ker (x χ) := On.mono (T.on_K x χ) h.subset
  replace near := near φ (fun _ _ => (props _).2.1 (On.mono (M.on_K ..) (d.union_right far).subset_compl_right))
    (fun _ _ => On.mono ((props _).2.2 (ker ..)) (d.union_right far).subset_compl_left) ((le_add_of_nonneg_left dist_nonneg).trans small.2.le)
  refine ⟨U ∪ Q, B, u.union H.countable, subset_union_left, H.le, rank, b, h.subset.trans subset_union_left, H.on_sites, H.le.trans h.le, fun y W X Y Z ow ox oy oz => ?_⟩
  have m {X : Ω.Sub Unit} (o : On (U ∪ Q)ᶜ X) : On Uᶜ X ∧ On Qᶜ X := ⟨On.mono o fun _ m a => m (.inl a), On.mono o fun _ m a => m (.inr a)⟩
  have q := H.disjoint.subset_compl_right
  set J := Y ⊔ X ⊓ Finset.univ.inf fun j => X ⊓ (Z j ⊔ T.K (y j) ψ) with hJ
  have j : dist J (φ J) ≤ (∑ j, exc X (Z j)) * ε := by
    simp only [hJ, φ.map_sup, φ.map_inf, φ.map_finsetInf, (props _).2.1 ox, (props _).2.1 oy, (props _).2.1 (oz _)]
    grw [dist_sup_sup, dist_inf_inf, dist_finsetInf]; rw [dist_self, dist_self, zero_add, zero_add, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => (dist_box ox (oz j) (On.inl (ker ..)) ((props _).2.2 (ker ..))).trans_le (mul_le_mul_of_nonneg_left (near _) (exc_nonneg ..))
  have close : dist (W ⊓ A ⊓ J) (φ (W ⊓ A ⊓ J)) ≤ rk W * ε + (∑ j, exc X (Z j)) * ε := by
    rw [φ.map_inf, φ.map_inf, (props _).2.1 ow]; refine (dist_inf_inf ..).trans (add_le_add ?_ j)
    have := dist_inf_pow_right (On.indep_compl (On.inl h.on_sub) ow).symm (On.indep_compl ((props _).2.2 h.on_sub) ow).symm
    rw [pow_unit, pow_unit] at this; exact this.trans_le (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right dist_nonneg).trans small.1.le) (rk_nonneg _))
  obtain ⟨C₁, o₁, k₁⟩ := Scalar.exists_crowd (κ := Unit) (K := W ⊓ A ⊓ J) H (lt_min e p).le ow (.pull id) (fun _ m => ⟨m.1.1, by simpa using m.1.2⟩) ((props (W ⊓ A ⊓ J)).1 (Class.inf _ (Class.inf _ (m ow).2 (On.mono h.on_sub q))
    (Class.sup _ (m oy).2 (Class.inf _ (m ox).2 (Class.finsetInf _ fun j _ => Class.inf _ (m ox).2 (Class.sup _ (m (oz j)).2 (On.mono (ker ..) q)))))))
  obtain ⟨C₂, o₂, k₂⟩ := h.crowd y (W := W ⊓ C₁) (Class.inf _ (m ow).1 (On.mono (o₁ _ (on_univ _)) fun _ m => m.2)) (m ox).1 (m oy).1 fun j => (m (oz j)).1
  rw [← hJ, show W ⊓ C₁ ⊓ J ⊓ T.space = W ⊓ J ⊓ T.space ⊓ C₁ by ac_rfl] at o₂ k₂
  have := rk_nonneg W
  grw [close, min_le_left] at k₁
  rw [show W ⊓ A ⊓ J = W ⊓ J ⊓ T.space ⊓ A by rw [inf_assoc _ T.space, inf_eq_right.2 h.le, inf_right_comm]] at o₁ k₁
  generalize W ⊓ J ⊓ T.space = K at o₁ k₁ o₂ k₂ ⊢
  refine ⟨C₁ ⊓ C₂, fun V o => ?_, ?_⟩
  · have y : On (V \ T.sites) C₁ := On.mono (o₁ _ (Class.inf _ (On.inl o) (On.inr h.on_sub))) fun _ m => ⟨m.1.resolve_right m.2, (m.2 <| h.subset ·)⟩
    exact Class.inf _ y (o₂ V (Class.inf _ o (On.mono y sdiff_subset)))
  have one (X : Ω.Sub Unit) : X.comap (.pull id) = X := by ext; simp
  simp only [pow_unit, one] at k₁
  rw [inf_assoc K A B, inf_eq_right.2 H.le, inf_right_comm K A] at k₁; rw [← inf_assoc]
  nlinarith [rk_mono (inf_le_left : C₁ ⊓ C₂ ≤ C₁), rk_mono (inf_le_right : C₁ ⊓ C₂ ≤ C₂), rk_mono h.le, rk_mono H.le, rk_mono (inf_le_left : W ⊓ C₁ ≤ W),
    Finset.sum_nonneg (s := .univ) fun j _ => exc_nonneg X (Z j)]

theorem exists_chain (m : T ∈ F.frames) (t : S.Fits T ψ) (lo : 0 ≤ r) (n : ℕ) (hi : n * r ≤ rk T.space) (e : 0 < ε) :
    ∃ (U : _) (A : ℕ → _), Set.Countable U ∧ Monotone A ∧ (∀ j, Best F U ε T ψ (A j)) ∧ ∀ j ≤ n, rk (A j) = j * r := by
  have key (n : ℕ) : ∀ {U B δ}, Set.Countable U → 0 ≤ δ → δ < ε → Best F U δ T ψ B → (∀ j < n, j * r ≤ rk B) →
      ∃ (V : _) (A : ℕ → _), Set.Countable V ∧ U ⊆ V ∧ Monotone A ∧ (∀ j, A j ≤ B ∧ Best F V ε T ψ (A j)) ∧ ∀ j < n, rk (A j) = j * r := by
    induction n with
    | zero => exact fun u _ l h _ => ⟨_, fun _ => _, u, le_rfl, monotone_const, fun _ => ⟨le_rfl, h.mono le_rfl l.le⟩, by simp⟩
    | succ n i =>
      intro U B δ u p l h k
      obtain ⟨V, C, v, s, le, e, b⟩ := h.exists_le (ε := (ε - δ) / 4) m t u p (by positivity) (k n n.lt_add_one) (by linarith)
      obtain ⟨W, A, w, s', mono, a, f⟩ := i v (by linarith) (by linarith) b fun j l => by rw [e]; gcongr
      refine ⟨W, fun j => if j < n then A j else C, w, s.trans s', fun x y l => ?_, fun j => ?_, fun j l => ?_⟩ <;> dsimp only <;> split_ifs with z
      exacts [mono l, (a _).1, by omega, le_rfl, (a j).imp_left (·.trans le), ⟨le, b.mono s' (by linarith)⟩, f j z, by rw [e, show j = n by omega]]
  obtain ⟨V, A, v, -, mono, a, f⟩ := key (n + 1) T.countable le_rfl e ⟨F.const_space m, le_rfl, T.on_space, le_rfl, fun _ _ _ _ _ _ _ _ _ => ⟨⊤, fun _ _ => Class.top _, by simp⟩⟩
    fun j l => hi.trans' (by gcongr; omega)
  exact ⟨V, A, v, mono, (a · |>.2), fun j l => f j (by omega)⟩

end SteinbergForms.Cycle.Good
