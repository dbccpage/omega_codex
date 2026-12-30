import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.Currents.TropicalClasses
import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.KernelsCurrents

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Vertex Function Filter Topology

theorem finite_of_ultrafilters {α β : Type*} {C : Set α} (Z : β → Set α) (h : ∀ u : Ultrafilter α, C ∈ u → ∃ i, Z i ∈ u) :
    ∃ s : Finset β, ∀ g ∈ C, ∃ i ∈ s, g ∈ Z i :=
  ((ultrafilter_isClosed_basic C).isCompact.elim_finite_subcover _ (fun i => ultrafilter_isOpen_basic (Z i))
    fun u m => Set.mem_iUnion.2 (h u m)).imp fun s k g m => by simpa using @k (pure g) m

theorem exists_limits {α : Type*} (C : Set α) : ∃ L : ∀ u : Ultrafilter α, C ∈ u → (α → ℝ) →ₗ[ℝ] ℝ, (∀ f, ∃ t, ∀ u m, |L u m f| ≤ t) ∧
    ∀ {f : α → ℝ} {t}, (∀ g ∈ C, |f g| ≤ t) → ∀ (u : Ultrafilter α) m, Tendsto f u (𝓝 (L u m f)) := by
  let W : Submodule ℝ (α → ℝ) := {
    carrier := {f | ∃ t, ∀ g ∈ C, |f g| ≤ t}
    zero_mem' := ⟨0, by simp⟩
    add_mem' := fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, fun g m => (abs_add_le ..).trans (add_le_add (a g m) (b g m))⟩
    smul_mem' := fun c _ ⟨t, a⟩ => ⟨|c| * t, fun g m => by grw [← a g m]; simp⟩ }
  obtain ⟨π, e⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  have (u : Ultrafilter α) (m : C ∈ u) (f : W) : ∃ l, Tendsto f.1 u (𝓝 l) := let ⟨t, h⟩ := f.2
    ((isCompact_Icc (a := -t) (b := t)).ultrafilter_le_nhds' (u.map f.1) (mem_of_superset (f := u.1) m fun g m => abs_le.1 (h g m))).imp fun _ => And.right
  choose L h using this
  refine ⟨fun u m => (⟨⟨L u m, fun f g => tendsto_nhds_unique (h ..) ((h u m f).add (h u m g))⟩,
    fun c f => tendsto_nhds_unique (h ..) ((h u m f).const_mul c)⟩ : W →ₗ[ℝ] ℝ) ∘ₗ π,
    fun f => (π f).2.imp fun t b u m => le_of_tendsto (h ..).abs (mem_of_superset m b), fun {f t} b u m => ?_⟩
  convert h u m ⟨f, t, b⟩ using 2; exact congrArg (L u m) congr($e ⟨f, t, b⟩)

variable [Datum] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {χ : Poly ι →ₗ[ℝ] ℝ} {T : Finset (Poly ι)} {s t : ℝ}

theorem Piece.ideal_le {p q : Piece ι} (e : q.v = p.v) (s : q.Z ⊆ p.Z) : p.ideal ≤ q.ideal := Ideal.span_mono fun _ h => by
  cases h with
  | add => exact .add ..
  | apart μ ν f a b h => exact .apart μ ν f a b fun g m => e ▸ h g (s m)

namespace Germ

variable (o : Germ ι)

theorem exists_piece_of_res {x} (h : o.res x = 0) : ∃ q : Piece ι, (q.v = o.v ∧ x ∈ q.ideal) ∧ q.Z ∈ o.𝒰 := by
  rw [res_eq_zero] at h
  induction h using Submodule.span_induction with
  | mem _ h => exact h.imp fun _ h => ⟨⟨h.1, Ideal.subset_span h.2.2⟩, h.2.1⟩
  | zero => simpa using o.exists_piece (eventually_true _)
  | add _ _ _ _ a b =>
    obtain ⟨p, ⟨e, a⟩, m⟩ := a; obtain ⟨q, ⟨f, b⟩, n⟩ := b
    exact ⟨⟨p.Z ∩ q.Z, o.v, p.measurable.inter q.measurable, p.bounded.closure_of_subset (Set.inter_subset_left.trans subset_closure)⟩,
      ⟨rfl, add_mem (Piece.ideal_le (by exact e.symm) Set.inter_subset_left a) (Piece.ideal_le (by exact f.symm) Set.inter_subset_right b)⟩, inter_mem m n⟩
  | smul c _ _ a => exact a.imp fun _ => .imp_left (.imp_right (Ideal.mul_mem_left _ c))

def Sized (T : Finset (Poly ι)) (t : ℝ) (y : o.R) : Prop := ∃ c : Poly ι → ℝ, (∀ p, |c p| ≤ t) ∧ y = ∑ p ∈ T, c p • o.res p

namespace Sized

variable {o} {x y : o.R}

theorem zero : o.Sized T 0 0 := ⟨0, by simp⟩

theorem add : o.Sized T s x → o.Sized T t y → o.Sized T (s + t) (x + y) := fun ⟨c, a, e⟩ ⟨d, b, f⟩ =>
  ⟨c + d, fun p => (abs_add_le ..).trans (add_le_add (a p) (b p)), by simp [e, f, add_smul, Finset.sum_add_distrib]⟩

theorem smul {r : ℝ} (h : |r| ≤ s) : o.Sized T t y → o.Sized T (s * t) (r • y) := fun ⟨c, a, e⟩ =>
  ⟨r • c, fun p => norm_mul_le_of_le (a₁ := r) (a₂ := c p) h (a p), by simp [e, mul_smul, Finset.smul_sum]⟩

theorem of_mem {p} (h : p ∈ T) : o.Sized T 1 (o.res p) := by
  classical exact ⟨fun q => if q = p then 1 else 0, by grind, by simp [h]⟩

theorem sum {α : Type} {S : Finset α} {y : α → o.R} (h : ∀ a ∈ S, o.Sized T t (y a)) : o.Sized T (S.card * t) (∑ a ∈ S, y a) := by
  induction S using Finset.cons_induction with
  | empty => simpa using zero
  | cons a S _ k => rw [Finset.forall_mem_cons] at h; simpa [add_mul, add_comm] using h.1.add (k h.2)

theorem mono (h : o.Sized T s y) (l : s ≤ t) : o.Sized T t y := h.imp fun _ => .imp_left fun h p => (h p).trans l

end Sized

end Germ

theorem Bounded.germs (h : Bounded χ) : ∃ (C : Set (ι → G)) (V : Finset (Corner ι)), IsCompact C ∧ ∀ T, ∃ c, ∀ p, ∀ t ≥ 0,
    (∀ o : Germ ι, C ∈ o.𝒰 → o.v ∈ V → o.Sized T t (o.res p)) → χ p ≤ c * t := by
  classical
  obtain ⟨C, R, cpt, cover⟩ := Bundles.exists_bounded (ι → Hs) (ι → Γ) (ι → G)
  let V := Fintype.piFinset fun _ : ι => (finite_hat R).toFinset
  refine ⟨C, V, cpt, fun T => (h T).imp fun c h p t t0 k => ?_⟩
  refine ge_of_tendsto (x := 𝓝[>] t) ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul c) (eventually_nhdsWithin_of_forall fun s (l : t < s) => ?_)
  have s0 : 0 < s := t0.trans_lt l
  choose S a using fun v : V => finite_of_ultrafilters (C := C)
    (fun q : {q : Piece ι // q.v = v ∧ ∃ c : Poly ι → ℝ, (∀ t, |c t| ≤ 1) ∧ s⁻¹ • p - ∑ t ∈ T, c t • t ∈ q.ideal} => q.1.Z) fun u m => by
      let o : Germ ι := ⟨u, ⟨C, m, cpt⟩, v⟩
      obtain ⟨c, a, e⟩ := ((k o m v.2).mono l.le).smul (abs_of_pos (inv_pos.2 s0)).le
      obtain ⟨q, b, m⟩ := o.exists_piece_of_res (x := s⁻¹ • p - ∑ t ∈ T, c t • t) (by simp [e])
      exact ⟨⟨q, b.1, c, by simpa [s0.ne'] using a, b.2⟩, m⟩
  have := le_of_abs_le <| h (s⁻¹ • p) (Finset.univ.biUnion fun v => (S v).image (↑)) (fun g v => ?_) fun q m => ?_
  · rwa [map_smul, smul_eq_mul, inv_mul_le_iff₀' s0] at this
  · obtain ⟨γ, m, r⟩ := cover g fun i => (v i).pt
    obtain ⟨q, i, j⟩ := a ⟨γ • v, Fintype.mem_piFinset.2 fun i => (Set.Finite.mem_toFinset _).2
      ⟨_, mem_region_pi.1 r i, by simp [smul_vertex, Bundles.smul_point, hat_pt]⟩⟩ _ m
    exact ⟨γ, q, Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, Finset.mem_image_of_mem _ i⟩, j, fun i => by rw [q.2.1]; rfl⟩
  · obtain ⟨v, -, m⟩ := Finset.mem_biUnion.1 m; obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 m; exact q.2.2

variable (M : Mesh ι)

omit [DecidableEq κ] in
theorem eventually_sized {C : Set (ι → G)} (c : IsCompact C) (v) (x : κ → Pt ι) :
    ∀ᶠ T in atTop, ∀ o : Germ ι, C ∈ o.𝒰 → o.v = v → o.Sized T 1 (∏ k, o.hat M (x k)) := by
  classical
  obtain ⟨n, Z, -, e, h⟩ := Bundles.exists_fine_partition (eventually_all.2 fun k => (M.isPiecewiseLinear₂ (x k)).trop.fine v) c .rfl c.measurableSet
  choose p h using fun j k => (h j).2.2 k (h j).1
  filter_upwards [eventually_ge_atTop (Finset.univ.image fun j => ∏ k, p j k)] with T l o m ov
  obtain ⟨j, m⟩ := (Ultrafilter.eventually_exists_iff (P := fun j g => g ∈ Z j)).1 (mem_of_superset m fun g m => Set.mem_iUnion.1 (e ▸ m))
  convert Germ.Sized.of_mem (l (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  rw [map_prod]; exact Finset.prod_congr rfl fun k _ => o.cl_eq (h j k o ov m)

def Mesh.Represents (p : Poly ι) (F : Kernel ι κ) : Prop := ∀ o : Germ ι, ∃ F₀, (∀ x, ∀ᶠ g in o.𝒰, F g o.v x = F₀ x) ∧ o.res p = o.kernel M F₀

theorem exists_extension {O K : Type} [AddCommGroup K] [Module ℝ K] {o : O → Germ ι} (k : ∀ i, K →ₗ[ℝ] (o i).R) {c}
    (h : ∀ p, ∀ t ≥ 0, (∀ i, (o i).Sized T t ((o i).res p)) → χ p ≤ c * t) (b : ∀ F, ∃ t ≥ 0, ∀ i, (o i).Sized T t (k i F)) :
    ∃ B : K →ₗ[ℝ] ℝ, ∀ p F, ∀ t ≥ 0, (∀ i, (o i).Sized T t ((o i).res p + k i F)) → |χ p + B F| ≤ c * t := by
  let S : PointedCone ℝ ((Poly ι × ℝ) × K) := {
    carrier := {x | 0 ≤ x.1.2 ∧ ∀ i, (o i).Sized T x.1.2 ((o i).res x.1.1 + k i x.2)}
    zero_mem' := by simp [Germ.Sized.zero]
    add_mem' a b := ⟨add_nonneg a.1 b.1, fun i => by simpa [add_add_add_comm] using (a.2 i).add (b.2 i)⟩
    smul_mem' := fun ⟨r, p⟩ _ a => ⟨mul_nonneg p a.1, fun i => by simpa using (a.2 i).smul (abs_of_nonneg p).le⟩ }
  obtain ⟨B, e, p⟩ := riesz_extension S (((-χ).coprod (c • .id) ∘ₗ .fst ℝ _ K).toPMap (LinearMap.ker (.snd ℝ _ K)))
    (fun ⟨x, (z : x.2 = 0)⟩ m => by simpa using h x.1.1 _ m.1 (by simpa [z] using m.2))
    fun y => let ⟨t, h⟩ := b y.2; ⟨⟨((0, t) - y.1, 0), rfl⟩, by simpa [S] using h⟩
  have A (x) (m : x ∈ S) : χ x.1.1 - B (0, x.2) ≤ c * x.1.2 := by
    have a : B (x.1, 0) = -χ x.1.1 + c * x.1.2 := e ⟨(x.1, 0), rfl⟩
    have := p x m; rw [← Prod.fst_add_snd x, map_add] at this; linarith
  refine ⟨-B ∘ₗ .inr .., fun p F t t0 h => abs_le'.2 ⟨A ((p, t), F) ⟨t0, h⟩, ?_⟩⟩
  rw [neg_add, ← map_neg, ← map_neg]; exact A ((-p, t), -F) ⟨t0, fun i => by simpa using (h i).smul (r := -1) le_rfl⟩

variable (κ) in
theorem Bounded.exists_map (h : Bounded χ) : ∃ B : Kernel ι κ →ₗ[ℝ] ℝ, (∀ p F, M.Represents p F → B F = χ p) ∧
    (∀ F : Kernel ι κ, (∀ g v, F g v ∈ M.null κ v) → B F = 0) ∧ ∃ (c : ℝ) (C : Set (ι → G)) (S : Finset (Corner ι × (κ → Pt ι))), IsCompact C ∧
      ∀ F : Kernel ι κ, ∀ t ≥ 0, (∀ g ∈ C, ∀ s ∈ S, |F g s.1 s.2| ≤ t) → |B F| ≤ c * t := by
  classical
  obtain ⟨C, V, cpt, h⟩ := h.germs
  obtain ⟨L, bdd, lim⟩ := exists_limits C
  let Y := V.biUnion fun v => Fintype.piFinset fun _ : κ => M.around v
  obtain ⟨T, gen⟩ := ((V ×ˢ Y).eventually_all.2 fun s _ => eventually_sized M cpt s.1 s.2).exists
  obtain ⟨c, h⟩ := h T
  let O := {o : Germ ι // C ∈ o.𝒰 ∧ o.v ∈ V}
  let k (o : O) : Kernel ι κ →ₗ[ℝ] o.1.R :=
    o.1.kernelMap κ M ∘ₗ .pi fun x => L _ o.2.1 ∘ₗ ⟨⟨fun F g => F g o.1.v x, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have e (o F) : k o F = o.1.kernel M fun x => L _ o.2.1 (F · o.1.v x) := rfl
  have size (F : Kernel ι κ) (t) (t0 : 0 ≤ t) (b : ∀ s ∈ V ×ˢ Y, ∀ u m, |L u m (F · s.1 s.2)| ≤ t) (o : O) : o.1.Sized T (Y.card * t) (k o F) := by
    have sub : _ ⊆ Y := Finset.subset_biUnion_of_mem _ o.2.2
    rw [e, Germ.kernel_eq]; refine .mono (.sum (t := t) fun x m => ?_) (by gcongr)
    have m := Finset.mk_mem_product o.2.2 (sub m)
    simpa using (gen _ m o o.2.1 rfl).smul (b _ m _ o.2.1)
  clear_value k
  obtain ⟨B, H⟩ := exists_extension k (fun p t t0 s => h p t t0 fun o a b => s ⟨o, a, b⟩) fun F => by
    obtain ⟨t, t0, b⟩ := ((eventually_ge_atTop 0).and ((V ×ˢ Y).eventually_all.2 fun s _ =>
      (bdd (F · s.1 s.2)).elim fun t b => (eventually_ge_atTop t).mono fun _ l u m => (b u m).trans l)).exists
    exact ⟨_, by positivity, size F t t0 b⟩
  have eq (p F) (e : ∀ o, k o F = o.1.res p) : B F = χ p := by
    symm; simpa [add_neg_eq_zero] using H p (-F) 0 le_rfl (by simp [e, Germ.Sized.zero])
  refine ⟨B, fun p F r => eq p F fun o => ?_, fun F n => (eq 0 F fun o => ?_).trans (map_zero _), c * Y.card, C, V ×ˢ Y, cpt, fun F t t0 b => ?_⟩
  · obtain ⟨F₀, a, b⟩ := r o
    rw [e, b]; congr 1; ext x
    obtain ⟨s, f⟩ := finite_of_ultrafilters (C := C) (fun t => {g | F g o.1.v x = t}) fun u m => let ⟨_, a, _⟩ := r ⟨u, ⟨C, m, cpt⟩, o.1.v⟩; ⟨_, a x⟩
    obtain ⟨t, l⟩ := (s.image abs).exists_le
    exact tendsto_nhds_unique (lim (t := t) (fun g m => l _ (Finset.mem_image_of_mem _ (by simpa using f g m))) ..) (tendsto_nhds_of_eventually_eq (a x))
  · rw [map_zero, e, ← Module.forall_dual_apply_eq_zero_iff ℝ]; intro φ
    have : ∑ x ∈ Fintype.piFinset fun _ : κ => M.around o.1.v, φ (∏ k, o.1.hat M (x k)) • (F · o.1.v x) = 0 := funext fun g => by
      simpa [Germ.kernel_eq, mul_comm] using congrArg φ (o.1.kernel_null M (n g _))
    simpa [Germ.kernel_eq, mul_comm] using congrArg (L _ o.2.1) this
  · simpa [mul_assoc] using H 0 F (Y.card * t) (by positivity) fun o => by
      simpa using size F t t0 (fun s i u m => le_of_tendsto (lim (b · · s i) u m).abs (mem_of_superset m (b · · s i))) o

end SteinbergRankThree.Picard.Minors
