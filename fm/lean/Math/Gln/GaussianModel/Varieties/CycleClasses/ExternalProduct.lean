import Gln.GaussianModel.Varieties.CycleClasses.ExternalProductSolutions
import Gln.GaussianModel.Varieties.CycleClasses.PairingInvariance
import Gln.GaussianModel.Varieties.CycleClasses.BaseChange

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

noncomputable section

namespace GaussianVarieties
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Function CategoryTheory GaussianVarieties.Class GaussianVarieties.Class.Family
open scoped GaussianCohomology.ClassSpace

variable {F R α β : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {S T : Blocks} [Fintype α] [Fintype β] {X Y : Variety Qbar} [e : Embedded X S]
  [e' : Embedded Y T] {γ : Germs F R} {W : Problem S F α} {W' : Problem T F β}

namespace Class
variable {M : Family X R ℕ} {M' : Family Y R ℕ} {w w' : ℕ → ℝ}

variable (γ M w) in
def Uniform : Prop := ∀ j ≥ (0 : ℤ), ∃ C ≥ 0, ∀ i, dim (M i) (j • (axesAt X γ id i).deg) / (w i * S.volAt (γ.n i)) ≤ C

variable [IsHard (lin R)] [AlgClosed R] {x : Λ X γ} {y : Λ Y γ}

theorem Has.weight (h : Has M w x) (p : ∀ i, 0 < w' i) (q : w =ᶠ[γ.filter] w') : Has M w' x := by
  refine ⟨p, fun j l => ?_, fun j l => ?_, fun m => (h.tendsto m).congr' (q.mono fun i e => by simp only [e])⟩
  · exact (Order.times_iff _ p).2 ((nul_iff_tendsto fun i => div_nonneg (defect_nonneg ..) (p i).le).2 (((nul_iff_tendsto fun i => div_nonneg (defect_nonneg ..) (h.pos i).le).1
      ((Order.times_iff _ h.pos).1 (h.regular j l))).congr' (q.mono fun i e => by simp only [e])))
  · have := h.small j l
    simp only [Order.times_iff _ p, Order.times_iff _ h.pos, bdd, Order.times_iff _ (γ.volAt_pos S)] at this ⊢
    exact this.imp fun _ h => (h.and q).mono fun _ h => by simpa only [h.2] using h.1

theorem Has.uniform (h : Has M w x) (good : ∀ i, ∀ j ≥ (0 : ℤ), (M i).Good (j • (axesAt X γ id i).deg)) : ∃ v, (∀ i, 0 < v i) ∧ w =ᶠ[γ.filter] v ∧ Uniform γ M v := by
  obtain ⟨ε, b, le⟩ := ((bdd S γ).times w).window (.Iic S.width) (fun _ _ => dim_nonneg ..) fun (j : ℕ) _ => h.small j (by omega)
  obtain ⟨C, b⟩ := (Order.times_iff _ (γ.volAt_pos S)).1 ((Order.times_iff _ h.pos).1 b)
  refine ⟨fun i => max (w i) (ε i / S.volAt (γ.n i) / max C 1), fun i => lt_max_of_lt_left (h.pos i), b.mono fun i l => (max_eq_left ?_).symm,
    fun j l => ⟨((S.width + 1) * 2 ^ (S.width + 1) + 1) ^ (j.natAbs + 1) * max C 1, by positivity, fun i => ?_⟩⟩
  · grw [div_le_comm₀ (by positivity) (h.pos i), div_right_comm]; exact le_max_of_le_left l
  have s := EventuallyRegularSections.isSheaf (γ.stages S).ample (M := M) (eventually_atTop.2 ⟨0, fun j l i => good i j l⟩) i
  have k (j) (l : 0 ≤ j) : |ClassSpace.chi (ClassSpace.twist (0 + j • (axesAt X γ id i).deg) (M i).cl)| = dim (M i) ((j : ℤ) • (axesAt X γ id i).deg) := by
    rw [zero_add, ClassSpace.chi_twist_cl s, (Rep.Fine.of_good (good i j l) inferInstance inferInstance).chi, abs_of_nonneg (Rep.dimH_nonneg ..)]; exact Rep.dimH_of_good (good i j l)
  have := γ.volAt_pos S i
  have := h.pos i
  rw [div_le_iff₀ (by positivity), ← k j l, mul_assoc]
  refine (window_le ((normSeminorm ℝ ℝ).comp ClassSpace.chi.toLinearMap) s (generated_unit X _) (fun j l => natCast_zsmul (axesAt X γ id i).deg j ▸
    (k j (by omega)).trans_le (le i j (by simpa))) j).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  beta_reduce
  grw [← le_max_right (w i)]; exact le_of_eq (by field)

variable (X Y γ) in
theorem exists_has_box : ∃ n : ℤ, 0 ≤ n ∧ ∀ (M : Family X R ℕ) (M' : Family Y R ℕ) w w' (x : Λ X γ) y, Has M w x → Has M' w' y → Uniform γ M' w' →
    Has (Family.twist (axesAt (X.prod Y) γ id) ⟨fun i => (Pairing.sites Qbar R).box (M i) (M' i)⟩ n) (w' * w) (ray _ γ n * Λ.box x y) := by
  obtain ⟨n, C, C0, H⟩ := exists_defect_box X Y R
  let P := Pairing.sites Qbar R
  have p {X Y : Variety Qbar} {m} (A : X.Rep R) (M : Y.Rep R) (z : Fin m → _) (a b) := mul_nonneg (defect_nonneg A z a) (dim_nonneg M b)
  have dims (A : X.Rep R) (M : Y.Rep R) (i) (j : ℤ) : dim ((P.box A M).twist ((n : ℤ) • (axesAt (X.prod Y) γ id i).deg)) (j • (axesAt (X.prod Y) γ id i).deg) =
      dim A ((j + n) • (axesAt X γ id i).deg) * dim M ((j + n) • (axesAt Y γ id i).deg) := by rw [dim_twist, ← add_smul]; exact Boxes.dim (boxes P A M) ..
  have reg {J : Type 1} (o : Order J) (f) (A : Family X R J) (M : Family Y R J) (h : ∀ a ≥ (0 : ℤ), ∀ b ≥ (0 : ℤ), o fun i =>
      defect (A i) (axesAt X γ f i).form (a • (axesAt X γ f i).deg) * dim (M i) (b • (axesAt Y γ f i).deg) +
        defect (M i) (axesAt Y γ f i).form (b • (axesAt Y γ f i).deg) * dim (A i) (a • (axesAt X γ f i).deg)) :
      (Family.twist (axesAt (X.prod Y) γ f) ⟨fun i => P.box (A i) (M i)⟩ n).RegularFrom o 0 (axesAt (X.prod Y) γ f) := fun j l => by
    obtain ⟨ε, small, le⟩ := o.window (.Icc (-n : ℤ) n ×ˢ .Icc (-n : ℤ) n) (fun _ _ => add_nonneg (p ..) (p ..)) fun a m =>
      h (j + n + a.1) (by simp at m; omega) (j + n + a.2) (by simp at m; omega)
    simp only [defect_twist, ← add_smul]
    refine o.le (o.mul C0 small) fun i => H (boxes ..) _ ((j + n) • (axesAt X γ f i).deg) ((j + n) • (axesAt Y γ f i).deg) _ fun a b x y => ?_
    have := le i (a, b) (by simp only [Finset.mem_product, Finset.mem_Icc, ← abs_le, x, y, and_self])
    simp only [add_smul (j + n)] at this
    exact ⟨(le_add_of_nonneg_right (p ..)).trans this, (le_add_of_nonneg_left (p ..)).trans this⟩
  have big {X S} [Embedded X S] {M : Family X R ℕ} {w} {x : Λ X γ} (h : Has M w x) (u : Uniform γ M w) {J : Type 1} {o : Order J} (f : J → ℕ) {g} (k : o g) (g0 : ∀ i, 0 ≤ g i) (j : ℤ) (l : 0 ≤ j) :
      o.times (fun i => w (f i) * S.volAt (γ.n (f i))) fun i => g i * dim (M (f i)) (j • (axesAt X γ f i).deg) :=
    have ⟨_, C0, u⟩ := u j l
    ⟨_, o.mul C0 k, fun i => (mul_le_mul_of_nonneg_left ((div_le_iff₀ (mul_pos (h.pos _) (γ.volAt_pos S _))).1 (u (f i))) (g0 i)).trans_eq (by ring)⟩
  have null {X S} [Embedded X S] {M : Family X R ℕ} {w} {x : Λ X γ} (h : Has M w x) {J : Type 1} {o b : Order J} {f} (a : Absorbs γ o b f) {g} (k : b g) (j : ℤ) (l : 0 ≤ j) :
      o.times (fun i => w (f i) * S.volAt (γ.n (f i))) fun i => defect (M (f i)) (axesAt X γ f i).form (j • (axesAt X γ f i).deg) * g i :=
    have q (i) := div_nonneg (defect_nonneg (M i) (axesAt X γ id i).form (j • (axesAt X γ id i).deg)) (h.pos i).le
    (o.times_iff fun _ => mul_pos (h.pos _) (γ.volAt_pos S _)).2 <| o.le (a ((nul_iff_tendsto q).1 ((Order.times_iff _ h.pos).1 (h.regular j l)))
      (fun i => div_nonneg (q i) (γ.volAt_pos S i).le) k) fun _ => by rw [div_div, div_mul_eq_mul_div]; rfl
  refine ⟨n, by omega, fun M M' w w' x y h h' u => ?_⟩
  have pos (i) := mul_pos (h'.pos i) (γ.volAt_pos T i)
  have t : Mild γ (fun i => boxLeft (X := X) P (M' i) ⋙ Cut.twistF R ((n : ℤ) • (axesAt (X.prod Y) γ id i).deg)) _ :=
    ⟨pos, fun _ => inferInstance, fun _ A _ => inferInstanceAs (Spaced ((P.box A _).twist _)), fun _ _ _ _ t => (t.boxLeft P).twist,
      fun o s j l => (o.times_iff fun _ => pos _).1 (Order.le _ (big h' u Case.stage (s (j + n) (by omega)) (fun _ => dim_nonneg ..) (j + n) (by omega)) fun _ => (dims ..).le),
      fun o b k r s j l => (o.times_iff fun _ => pos _).1 (reg _ Case.stage ⟨Case.B⟩ ⟨fun c => M' c.stage⟩ (fun a p b q =>
        Order.add _ (big h' u Case.stage (r a p) (fun _ => defect_nonneg ..) b q) (null h' k (s a p) b q)) j l)⟩
  refine h.map t (c := w') (fun _ => by rw [Blocks.volAt_prod]; ring) (.mulLeft ℝ (ray _ γ n) ∘ₗ (Λ.box.flip y).1) fun E w x good h l _ => ?_
  obtain ⟨v, v0, eq, u⟩ := h.uniform good
  refine Has.weight (w := v * w') ?_ (fun i => mul_pos (h'.pos i) (h.pos i)) (eq.mono fun i e => by simp [e, mul_comm])
  replace h := h.weight v0 eq
  have pos (i) := mul_pos (v0 i) (γ.volAt_pos S i)
  have t : Mild γ (fun i => boxRight (Y := Y) P (E i) ⋙ Cut.twistF R ((n : ℤ) • (axesAt (X.prod Y) γ id i).deg)) _ :=
    ⟨pos, fun _ => inferInstance, fun _ A _ => inferInstanceAs (Spaced ((P.box _ A).twist _)), fun _ _ _ _ t => (t.boxRight P).twist,
      fun o s j l => (o.times_iff fun _ => pos _).1 (Order.le _ (big h u Case.stage (s (j + n) (by omega)) (fun _ => dim_nonneg ..) (j + n) (by omega)) fun _ =>
        ((dims ..).trans (mul_comm ..)).le),
      fun o b k r s j l => (o.times_iff fun _ => pos _).1 (reg _ Case.stage ⟨fun c => E c.stage⟩ ⟨Case.B⟩ (fun a p b q =>
        Order.add _ (null h k (s b q) a p) (big h u Case.stage (r b q) (fun _ => defect_nonneg ..) a p)) j l)⟩
  refine h'.map t (c := v) (fun _ => by rw [Blocks.volAt_prod]; ring) (.mulLeft ℝ (ray _ γ n) ∘ₗ (Λ.box x).1) fun E' w' y good' h' l' s => ?_
  refine has_of_good (fun i => mul_pos (v0 i) (h'.pos i)) (fun i j k => Mod.good_twist.2 ?_) s ((limCl_ray (l.box l') n).congr' (eq.mono fun i e => ?_))
  · erw [← add_smul]
    exact good_box P (S.units_pos (γ.pos i)) (T.units_pos (γ.pos i)) (fun m => by have := good i (j + n + m) (by omega); rwa [add_smul, natCast_zsmul] at this)
      fun m => by have := good' i (j + n + m) (by omega); rwa [add_smul, natCast_zsmul] at this
  · simp only [map_smul, smul_apply, smul_smul, e, Pi.mul_apply, mul_inv_rev]
    rw [ClassSpace.box_cl _ (EventuallyRegularSections.isSheaf (γ.stages S).ample (M := E) (eventually_atTop.2 ⟨0, fun j l i => good i j l⟩) i)
      (EventuallyRegularSections.isSheaf (γ.stages T).ample (M := E') (eventually_atTop.2 ⟨0, fun j l i => good' i j l⟩) i), ClassSpace.twist_cl]; rfl

end Class

namespace Germs

theorem mk_copy (g) {x : ℕ → R} {c} (h : ultraMk Qbar R γ.filter x = γ.emb c) : ultraMk Qbar R γ.filter (fun i => copyAlong g (x i)) = γ.emb (copyAlong g c) :=
  HasGerm.copy h g

theorem mk_ite (p : Prop) [Decidable p] {x : ℕ → R} {c} (h : ultraMk Qbar R γ.filter x = γ.emb c) :
    ultraMk Qbar R γ.filter (fun i => if p then x i else 0) = γ.emb (if p then c else 0) := by by_cases k : p <;> simp [k, ← h, ← Pi.zero_def]

theorem tendsto_box {J : Type} [Fintype J] {f} {b : J → (S.prod T).ι → ℝ} (t : Problem.Tame f b) (h : W.Finite) (h' : W'.Finite) :
    Tendsto (fun i => γ.scaled f ((W.map (γ.lift · i)).box (W'.map (γ.lift · i))) i) γ.filter (𝓝 (γ.limit f (W.box W'))) := by
  classical
  have := h.to_subtype; have := h'.to_subtype
  let m : W × β ⊕ W' × α → (S.prod T).Mark := Sum.elim (·.1.1.1.inl T) (·.1.1.1.inr S)
  let c {K : Type} [OpField K] [Algebra Qbar K] (φ : F → K) : W × β ⊕ W' × α → α × β → K := Sum.elim
    (fun k p => if p.2 = k.2 then (Pairing.sites Qbar K).left (φ (k.1.1.2 p.1)) else 0) fun k p => if p.1 = k.2 then (Pairing.sites Qbar K).right (φ (k.1.1.2 p.2)) else 0
  have eq {K : Type} [OpField K] [Algebra Qbar K] (φ : F → K) : (W.map φ).box (W'.map φ) = .range fun k => (m k, c φ k) := by
    simp only [Sum.range_eq, Problem.box, Problem.outer, Problem.map, Set.image2_image_left]
    exact congrArg₂ _ (by conv_lhs => rw [← Subtype.range_coe (s := W), ← Set.range_id, Set.image2_range]
                          rfl) (by conv_lhs => rw [← Subtype.range_coe (s := W'), ← Set.range_id, Set.image2_range]
                                   rfl)
  simpa only [← eq, show W.map id = W from Set.image_id _, show W'.map id = W' from Set.image_id _] using γ.tendsto_limit t m (c id) (fun k a i => c (γ.lift · i) k a)
    (by rintro (k | k) a <;> exact mk_ite _ (mk_copy _ (γ.mk_lift _)))

omit [Fintype α] [Fintype β] in
theorem box_mono {V : Problem S F α} {V' : Problem T F β} (h : V ⊆ W) (h' : V' ⊆ W') : V.box V' ⊆ W.box W' :=
  Set.union_subset_union (Set.image2_subset_right (Set.image_mono h)) (Set.image2_subset_right (Set.image_mono h'))

variable (γ W W') in
theorem tendsto_parts {J : Type} [Fintype J] {f} {b : J → (S.prod T).ι → ℝ} (t : Problem.Tame f b) :
    Tendsto (fun s : Finset W × Finset W' => γ.limit f ((W.part s.1).box (W'.part s.2))) (atTop ×ˢ atTop) (𝓝 (γ.limit f (W.box W'))) := by
  refine γ.tendsto_limit_of_subset t (fun _ => box_mono (W.part_subset _) (W'.part_subset _)) ?_
  rintro _ (⟨_, ⟨c, m, rfl⟩, b, t, rfl⟩ | ⟨_, ⟨c, m, rfl⟩, b, t, rfl⟩)
  · exact ((eventually_finset_mem_atTop (⟨c, m⟩ : W)).prod_inl _).mono fun s h => .inl ⟨_, ⟨c, ⟨_, h, rfl⟩, rfl⟩, b, t, rfl⟩
  · exact ((eventually_finset_mem_atTop (⟨c, m⟩ : W')).prod_inr _).mono fun s h => .inr ⟨_, ⟨c, ⟨_, h, rfl⟩, rfl⟩, b, t, rfl⟩

theorem size_box {P : Problem S R α} {P' : Problem T R β} (h : P.Finite) (h' : P'.Finite) (a i) :
    γ.scaled (Problem.size a) (P.box P') i = γ.scaled (Problem.size (a ∘ .inl)) P i * γ.scaled (Problem.size (a ∘ .inr)) P' i := by
  obtain ⟨_, B⟩ := exists_outer (S.var Qbar) (T.var Qbar) (.sites Qbar R) ((S.prod T).units_pos (γ.pos i)) h h'
  refine Eq.trans (congrArg₂ (· / ·) ?_ (S.volAt_prod T (γ.n i))) (mul_div_mul_comm ..)
  exact ((realises_rep ((S.var Qbar).prod (T.var Qbar)) _ (finite_outer (h.image _) (h'.image _))).choose_spec.dim _).symm.trans ((Boxes.dim B ..).trans
    (congrArg₂ (· * ·) ((realises_rep _ _ h).choose_spec.dim _) ((realises_rep _ _ h').choose_spec.dim _)))

variable (γ W W') in
theorem dim_box (a) : γ.dim (W.box W') a = γ.dim W (a ∘ .inl) * γ.dim W' (a ∘ .inr) := by
  have : Tendsto (fun s : Finset W × Finset W' => γ.dim ((W.part s.1).box (W'.part s.2)) a) _ (𝓝 (γ.dim (W.box W') a)) := γ.tendsto_parts W W' (Problem.tame_size a)
  refine tendsto_nhds_unique this ((((γ.tendsto_dim_part W (a ∘ .inl)).comp tendsto_fst).mul ((γ.tendsto_dim_part W' (a ∘ .inr)).comp Filter.tendsto_snd)).congr fun s => ?_)
  have := (tendsto_box (γ := γ) (Problem.tame_size a) (W.part_finite s.1) (W'.part_finite s.2)).congr fun i =>
    size_box (γ := γ) (P := (W.part s.1).map (γ.lift · i)) (P' := (W'.part s.2).map (γ.lift · i)) ((W.part_finite _).image _) ((W'.part_finite _).image _) a i
  exact tendsto_nhds_unique ((γ.tendsto_dim_lift (W.part_finite s.1) (a ∘ .inl)).mul (γ.tendsto_dim_lift (W'.part_finite s.2) (a ∘ .inr))) this

variable (γ S T) in
theorem exists_defect_box : ∃ n : ℝ, ∀ {α β : Type} [Fintype α] [Fintype β] {W : Problem S F α} {W' : Problem T F β} {a₀ b₀},
    (∀ a ≥ a₀, γ.defect W a = 0) → (∀ b ≥ b₀, γ.defect W' b = 0) → ∀ a, (∀ j, Sum.elim a₀ b₀ j + n ≤ a j) → γ.defect (W.box W') a = 0 := by
  obtain ⟨n, C, C0, H⟩ := Class.exists_defect_box (S.var Qbar) (T.var Qbar) R
  refine ⟨n, fun {α β _ _ W W' a₀ b₀} h h' a l => ?_⟩
  have k {S T α β} [Fintype α] [Fintype β] {W : Problem S F α} (W' : Problem T F β) {a} (z : γ.defect W a = 0) (b) {D : Type} {l : Filter D} {p q} (s : Tendsto p l atTop) (t : Tendsto q l atTop) :
      ∀ ε > 0, ∀ᶠ d in l, ∀ᶠ i in γ.filter, γ.scaled (fun W u => W.homology u fun k => ⌈a k * u k⌉) ((W.part (p d)).map (γ.lift · i)) i *
        γ.scaled (Problem.size b) ((W'.part (q d)).map (γ.lift · i)) i ≤ ε := fun ε pos =>
    ((((γ.tendsto_defect_part W a).comp s).mul ((γ.tendsto_dim_part W' b).comp t)).eventually_lt_const (by rwa [z, zero_mul])).mono fun _ l =>
      ((γ.tendsto_lift (Problem.tame_homology a) (W.part_finite _)).mul (γ.tendsto_dim_lift (W'.part_finite _) b)).eventually_le_const (u := ε) l
  refine le_antisymm (ge_of_tendsto (((continuous_const_mul C).tendsto' 0 0 (mul_zero C)).mono_left (nhdsWithin_le_nhds (s := .Ioi 0))) <|
    eventually_nhdsWithin_of_forall fun ε pos => le_of_tendsto (γ.tendsto_parts W W' (Problem.tame_homology a)) ?_) γ.defect_nonneg
  have le (j) {p : ℤ} (m : p ∈ Finset.Icc (-n : ℤ) n) : Sum.elim a₀ b₀ j ≤ a j + p := by linarith [l j, show (-n : ℝ) ≤ p from mod_cast (Finset.mem_Icc.1 m).1]
  filter_upwards [(eventually_all_finset (.Icc (-n : ℤ) n ×ˢ .Icc (-n : ℤ) n)).2 fun p m =>
    (k W' (h (fun j => a (.inl j) + p.1) fun j => le (.inl j) (Finset.mem_product.1 m).1) (fun j => a (.inr j) + p.2) tendsto_fst Filter.tendsto_snd ε pos).and
      (k W (h' (fun j => a (.inr j) + p.2) fun j => le (.inr j) (Finset.mem_product.1 m).2) (fun j => a (.inl j) + p.1) Filter.tendsto_snd tendsto_fst ε pos)] with s small
  refine le_of_tendsto (tendsto_box (Problem.tame_homology a) (W.part_finite _) (W'.part_finite _)) (((eventually_all_finset _).2 fun p m => (small p m).1.and (small p m).2).mono fun i small => ?_)
  have f := (W.part_finite s.1).image (Prod.map id ((γ.lift · i) ∘ ·))
  have f' := (W'.part_finite s.2).image (Prod.map id ((γ.lift · i) ∘ ·))
  obtain ⟨_, B⟩ := exists_outer (S.var Qbar) (T.var Qbar) (.sites Qbar R) ((S.prod T).units_pos (γ.pos i)) f f'
  rw [scaled, div_le_iff₀ (γ.vol_pos _ i), mul_assoc]
  refine (defect_rep (X := (S.var Qbar).prod (T.var Qbar)) _ (finite_outer (f.image _) (f'.image _)) _).ge.trans (H B _ _ _ _ fun p q x y => ?_)
  have d {S : Blocks} (a : S.ι → ℝ) (u : S.ι → ℕ) (p : ℤ) : (S.embedded Qbar).degree (fun k => ⌈a k * u k⌉) + p • (S.embedded Qbar).unit u =
      (S.embedded Qbar).degree fun k => ⌈(a k + p) * u k⌉ := funext fun k => (Int.ceil_add_intCast (a k * u k) (p * u k)).symm.trans (congrArg Int.ceil (by push_cast; ring))
  erw [d (a ∘ .inl), d (a ∘ .inr), defect_rep _ f, defect_rep _ f', (realises_rep _ _ f).choose_spec.dim, (realises_rep _ _ f').choose_spec.dim, show (S.prod T).vol _ = _ from S.volAt_prod T _]
  have := small (p, q) (by simp only [Finset.mem_product, Finset.mem_Icc, ← abs_le, x, y, and_self])
  simp only [scaled, div_mul_div_comm, mul_comm (T.vol _), div_le_iff₀ (mul_pos (γ.vol_pos S i) (γ.vol_pos T i))] at this
  exact this

theorem IsCycle.box (h : γ.IsCycle W) (h' : γ.IsCycle W') : γ.IsCycle (W.box W') :=
  eventually_atTop.2 ⟨_, (γ.exists_defect_box S T).choose_spec (eventually_atTop.1 h).choose_spec (eventually_atTop.1 h').choose_spec⟩

variable [IsHard (lin R)] [AlgClosed R]

variable (X Y) in
theorem IsCycle.cl_box (h : γ.IsCycle W) (h' : γ.IsCycle W') : γ.cl (X.prod Y) (W.box W') = Λ.box (γ.cl X W) (γ.cl Y W') := by
  obtain ⟨V, s, c, d⟩ := γ.exists_countable W
  obtain ⟨V', s', c', d'⟩ := γ.exists_countable W'
  obtain ⟨k, eq⟩ := h.subset (X := X) s d
  obtain ⟨k', eq'⟩ := h'.subset (X := Y) s' d'
  rw [eq, eq', ((h.box h').subset (box_mono s s') fun a p => by rw [dim_box, dim_box, d (a ∘ .inl) fun _ => p _, d' (a ∘ .inr) fun _ => p _]).2]
  obtain ⟨a, P, f⟩ := k.exists_follows X c
  obtain ⟨a', P', f'⟩ := k'.exists_follows Y c'
  obtain ⟨a₀, z⟩ := (k.box k').exists_nat
  have F : Follows (X := X.prod Y) γ (a ⊔ a' ⊔ a₀) (V.box V') fun i => (P i).box (P' i) := by
    classical
    refine ⟨fun i => finite_outer ((f.finite i).image _) ((f'.finite i).image _), ?_, fun j l => ?_, fun j l => z _ fun _ => mod_cast by omega⟩
    · rintro _ (⟨_, ⟨c, m, rfl⟩, b, t, rfl⟩ | ⟨_, ⟨c, m, rfl⟩, b, t, rfl⟩)
      · obtain ⟨x, p, q⟩ := f.mem c m
        exact ⟨_, fun a => mk_ite _ (mk_copy _ (p a.1)), q.mono fun _ m => .inl ⟨_, ⟨_, m, rfl⟩, b, t, rfl⟩⟩
      · obtain ⟨x, p, q⟩ := f'.mem c m
        exact ⟨_, fun a => mk_ite _ (mk_copy _ (p a.2)), q.mono fun _ m => .inr ⟨_, ⟨_, m, rfl⟩, b, t, rfl⟩⟩
    rw [dim_box]
    refine ((f.tendsto j (by omega)).mul (f'.tendsto j (by omega))).congr fun i => ?_
    erw [dim_rep _ (f.finite i), dim_rep _ (f'.finite i), dim_rep _ (finite_outer ((f.finite i).image _) ((f'.finite i).image _))]
    exact (size_box (f.finite i) (f'.finite i) (fun _ => j) i).symm
  obtain ⟨n, n0, H⟩ := exists_has_box X Y γ
  obtain ⟨g, p, q, r⟩ := ((f.hasClass k).and ((f'.hasClass k').and (F.hasClass (k.box k')))).exists
  refine (fun this => ?_ : _ = _ → _) (((r.twist n0).congr fun i => ?_).unique (one_mul (1 : ℕ → ℝ) ▸ H _ _ _ _ _ _ p q fun j _ => ?_))
  · rw [((limCl_ray (γ.cl X V).lim g).box (limCl_ray (γ.cl Y V').lim g)).unique (limCl_ray ((γ.cl X V).lim.box (γ.cl Y V').lim) g) fun _ => (ClassSpace.twist_box ..).symm] at this
    simpa only [ray_ray, neg_add_cancel, ray_zero, one_mul] using congrArg (ray _ γ (-(n + g)) * ·) this
  · have B := (exists_outer X Y (.sites Qbar R) ((S.prod T).units_pos (γ.pos i)) (f.finite i) (f'.finite i)).choose_spec.twist (g • (axesAt X γ id i).deg) (g • (axesAt Y γ id i).deg)
    obtain ⟨u, h⟩ := exists_boxIso (boxes ..) B
    exact ⟨Rep.twistMap u _, h⟩
  · obtain ⟨C, C0, l⟩ := γ.exists_finrank_le (S := T) fun _ => (j + g : ℤ)
    refine ⟨Fintype.card β * C, by positivity, fun i => ?_⟩
    erw [dim_twist, ← add_smul, dim_rep _ (f'.finite i), one_mul]
    exact (div_le_div_of_nonneg_right Problem.rdim_sol_le_card_mul (γ.volAt_pos T i).le).trans ((mul_div_assoc ..).trans_le (mul_le_mul_of_nonneg_left (l i) (Nat.cast_nonneg _)))

end Germs

end GaussianVarieties
