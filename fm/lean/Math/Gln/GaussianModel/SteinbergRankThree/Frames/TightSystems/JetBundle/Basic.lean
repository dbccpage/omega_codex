import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.JetBundle.ExactInclusions
import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Composites

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory Jets

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {ι κ : Type} [Finite ι] [Finite κ]
  {S : Surface Ω G P} (v : S.Var) {T T' : Frame Ω G P} {E E' α β ψ : Profile G} {N A B C N' A' Q : Ω.Sub Unit} {X Y Z : Sys Ω} {k : SubField Ω} {ε : ℝ}

omit [IsRich Ω] in
theorem _root_.SteinbergRankThree.into_and_into_of_excess (e : exc N A = exc N B) (h : exc (N ⊓ A) B ≤ ε * exc N A) :
    Into k (2 * ε) (sys N A) (sys N B) ∧ Into k (2 * ε) (sys N B) (sys N A) := by
  have d := Including.dist_kernel N B A
  exact ⟨(Including.Maps.of_le le_rfl le_rfl).goes.into (by simpa) (by rw [Sys.rank_sys, dist_comm]; linarith),
    (Including.Maps.of_le le_rfl le_rfl).goes.into (by simp [e]) (by rw [Sys.rank_sys, ← e]; linarith)⟩

theorem jets_preimage_eq (m : T ∈ v.frames) (e : S.Fits T E) (a : v.dom T A) {f : Ω.Map Unit Unit} (c : v.const f.graph) (o : On T.sitesᶜ f.graph) :
    v.jets T E (f.preimage A) = T.space ⊓ f.preimage (v.jets T E A) := by
  have g := v.dom_const c o
  have lo := v.K_le_jets T E A
  have hi := v.jets_le T E A
  have k := v.K_le_jets T E (A.comap (.snd : Mat (Unit ⊕ Unit) _))
  have h : (f.graph ⊓ T.space.pow _ ⊓ v.jets T E (A.comap .snd)).map .fst = T.space ⊓ f.preimage (v.jets T E A) := by
    rw [v.jets_comap m e a]
    rw [Lin.Sub.pow_unit] at hi
    ext x
    constructor
    · rintro ⟨y, ⟨⟨g, t⟩, j, -⟩, rfl⟩
      have t := Lin.Sub.mem_pow.1 t (.inl ())
      have g := Lin.Map.mem_graph.1 g
      have e₁ : (Mat.fst : Mat (Unit ⊕ Unit) _).app y = fun i => y (.inl i) := by ext; simp
      have e₂ : (Mat.snd : Mat (Unit ⊕ Unit) _).app y = fun i => y (.inr i) := by ext; simp
      exact Lin.Sub.mem_inf.2 ⟨e₁ ▸ t, Lin.Map.mem_preimage.2 (e₁ ▸ g ▸ e₂ ▸ j)⟩
    · rintro ⟨t, j⟩
      have j := Lin.Map.mem_preimage.1 j
      refine Lin.Sub.mem_map.2 ⟨Sum.elim x (f x), ?_, by ext; simp⟩
      have p : Sum.elim x (f x) ∈ T.space.pow _ := Lin.Sub.mem_pow.2 (Sum.rec (fun _ => t) fun _ => hi j)
      exact ⟨⟨Lin.Map.mem_graph.2 rfl, p⟩, Lin.Sub.mem_comap.2 (by convert j; ext; simp), p⟩
  rw [Lin.Map.preimage, relPreimage, v.jets_map m e (by in_class), v.jets_inf m e (by in_class) g, v.jets_const m e c o, Frame.mark, inf_comm,
    sup_inf_assoc_of_le _ k, Lin.Sub.map_sup, h, sup_right_comm, sup_eq_right]
  refine sup_le (le_trans (map_le_iff.2 (pow_le_comap ..)) ?_) ?_ <;> rw [Lin.Sub.pow_unit] at lo ⊢ <;>
    exact le_inf (T.K_le ..) ((Including.le_preimage (Frame.off_indep_K _ _ o)).trans (f.preimage_mono lo))

theorem bundle_sys (m : T ∈ v.frames) (f : S.Fits T E) (n : On T.sitesᶜ N) (a : v.dom T A) :
    v.bundle T E (sys N A) = sys (N ⊓ T.space) (v.jets T E A) := by
  obtain ⟨g, s, k⟩ := Sys.exists_perm N A
  have o := Classical.epsilon_spec (p := fun g => On T.sitesᶜ (perm g (sys N A).source) ∧ On T.sitesᶜ (perm g (sys N A).kernel))
    ⟨g⁻¹, by simp only [s, k, ← perm_mul, inv_mul_cancel, perm_one]; exact ⟨n, a.2⟩⟩
  suffices h : ∀ g, On T.sitesᶜ (perm g N) ∧ On T.sitesᶜ (perm g A) → sys (N ⊓ T.space) (v.jets T E A) = sys (perm g N ⊓ T.space) (v.jets T E (perm g A)) by
    unfold bundle
    simp only [s, k, ← perm_mul] at o ⊢
    exact (h _ o).symm
  rintro g ⟨n', a'⟩
  rw [on_perm] at n' a'
  obtain ⟨U, c, oN, oA⟩ := Sys.exists_sites N A
  obtain ⟨u, p, q⟩ := Site.exists_glue₂ (S := U ∩ (T.sitesᶜ ∩ g ⁻¹' T.sitesᶜ)) (c.mono Set.inter_subset_left) T.countable g 1
    (Set.disjoint_left.2 fun _ h => h.2.1) (Set.disjoint_left.2 (by rintro _ ⟨_, h, rfl⟩; simpa using h.2.2))
  refine sys_eq_iff.2 ⟨u, ?_, ?_⟩
  · rw [Hom.map_inf, On.congr (On.inter oN (On.inter n n')) p, On.fixed T.on_space q]
  · rw [← v.jets_move m f a, T.move_eq_self q, On.congr (On.inter oA (On.inter a.2 a')) p]

theorem excess_inf_space_jets (m : T ∈ v.frames) (f : S.Fits T E) (a : v.dom T A) (n : v.const N) (o : On T.sitesᶜ N) :
    exc (N ⊓ T.space) (v.jets T E A) = T.unit * E.area * exc N A := by simpa using v.excess_inf_space_jets₂ m f a n o

omit [IsRich Ω] in
theorem _root_.Maass.Sys.Over.exists_copy_off {F : SubField Ω} (z : Z.Over k F) {R : Set Site} (c : R.Countable) :
    ∃ (N A : _) (U : Set Site), U.Countable ∧ Disjoint R U ∧ On U N ∧ On U A ∧ k N ∧ F A ∧ 0 < exc N A ∧ sys N A = Z := by
  obtain ⟨N, A, U, u, d, n, a, rfl⟩ := Z.exists_off c
  have z := Sys.over_sys.1 z
  exact ⟨N, A, U, u, d, n, a, z.1, z.2.1, z.2.2, rfl⟩

theorem rank_bundle (m : T ∈ v.frames) (f : S.Fits T E) (z : Z.Over v.const v.field) : (v.bundle T E Z).rank = T.unit * E.area * Z.rank := by
  obtain ⟨N, A, U, -, d, oN, oA, n, a, -, rfl⟩ := z.exists_copy_off T.countable
  rw [v.bundle_sys m f (On.compl oN d) ⟨a, On.compl oA d⟩, Sys.rank_sys, Sys.rank_sys, v.excess_inf_space_jets m f ⟨a, On.compl oA d⟩ n (On.compl oN d)]

theorem over_bundle (m : T ∈ v.frames) (f : S.Fits T E) (n : E ≠ 0) (z : Z.Over v.const v.field) :
    (v.bundle T E Z).Over v.const v.field := by
  have p := v.rank_bundle m f z ▸ mul_pos (mul_pos T.unit_pos (f.isCell n).pos) z.pos
  obtain ⟨N, A, U, -, d, oN, oA, n, a, -, rfl⟩ := z.exists_copy_off T.countable
  rw [v.bundle_sys m f (On.compl oN d) ⟨a, On.compl oA d⟩] at p ⊢
  exact Sys.over_sys.2 ⟨Class.inf _ n (v.const_space m), v.field_jets m f ⟨a, On.compl oA d⟩, by simpa using p⟩

theorem bundle_one (m : T ∈ v.frames) (f : S.Fits T E) : v.bundle T E 1 = v.pad T E := by
  simp [Sys.one_def, v.bundle_sys m f (Class.top _) (Class.bot _), v.jets_bot m f, pad]

theorem bundle_mul_const (m : T ∈ v.frames) (f : S.Fits T E) (z : Z.Over v.const v.field) (Q) :
    v.bundle T E (Z * sys Q ⊥) = v.bundle T E Z * sys Q ⊥ := by
  obtain ⟨N, A, U, u, d, oN, oA, -, a, -, rfl⟩ := z.exists_copy_off T.countable
  obtain ⟨g, -, o⟩ := exists_perm_off (T.countable.union u) (X := (⊥ : Ω.Sub Unit)) (Class.bot _) Q
  rw [← sys_perm g Q, Lax.map_bot]
  generalize perm g Q = Q at o
  have a : v.dom T A := ⟨a, On.compl oA d⟩
  rw [sys_mul (On.inr oN) (On.inr oA) o (Class.bot _), sup_bot_eq, v.bundle_sys m f (by sites) a, v.bundle_sys m f (by sites) a,
    sys_mul (by sites [T.on_space]) (v.on_jets m f a oA) o (Class.bot _), sup_bot_eq, inf_right_comm]

variable {v} in
protected theorem _root_.SteinbergRankThree.Including.Goes.bundle (h : Including.Goes v.const ε X Y) (m : T ∈ v.frames) (e : S.Fits T E)
    (x : X.Over v.const v.field) (y : Y.Over v.const v.field) : Including.Goes v.const (T.unit * E.area * ε) (v.bundle T E X) (v.bundle T E Y) := by
  obtain ⟨N, A, N', A', rfl, rfl, o, f, c, l, h⟩ : ∃ N A N' A', sys N A = X ∧ sys N' A' = Y ∧
      (On T.sitesᶜ N ∧ On T.sitesᶜ A ∧ On T.sitesᶜ N' ∧ On T.sitesᶜ A') ∧ Including.Maps v.const ε N A N' A' := by
    obtain ⟨N, A, N', A', rfl, rfl, h⟩ := h
    obtain ⟨g, -, o⟩ := exists_perm_off_family T.countable (X := fun _ : Unit => (⊥ : Ω.Sub Unit)) (fun _ => Class.bot _) ![N, A, N', A']
    exact ⟨_, _, _, _, sys_perm g .., sys_perm g .., ⟨o 0, o 1, o 2, o 3⟩, h.perm g⟩
  obtain ⟨f, c, oF, l, -, d⟩ := Including.exists_move c l T.countable o
  rw [Sys.over_sys] at x y
  have a : v.dom T A := ⟨x.2.1, o.2.1⟩
  have a' : v.dom T A' := ⟨y.2.1, o.2.2.2⟩
  have n := v.dom_const x.1 o.1
  have b : v.dom T (f.preimage A') := Class.HasMap.preimage (v.dom_const c oF) a'
  rw [v.bundle_sys m e o.1 a, v.bundle_sys m e o.2.2.1 a']
  refine Including.Maps.goes ⟨f, c, ?_, ?_⟩
  · rw [Lin.Map.image_le_iff] at l ⊢
    exact f.preimage_inf .. ▸ inf_le_inf l (Including.le_preimage (Frame.off_indep_space oF))
  · have k := dist_inf_inf N (v.jets T E (N ⊓ A)) N (v.jets T E (N ⊓ f.preimage A'))
    rw [dist_self, zero_add, v.dist_jets m e (Class.inf _ n a) (Class.inf _ n b), v.inf_jets_inf m e x.1 o.1 a, v.inf_jets_inf m e x.1 o.1 b,
      v.jets_preimage_eq m e a' c oF, d] at k
    rw [inf_assoc, inf_assoc, inf_eq_right.2 (show v.jets T E A ≤ T.space by simpa using v.jets_le T E A)]
    exact k.trans (mul_le_mul_of_nonneg_left h (mul_nonneg T.unit_pos.le E.area_nonneg))

variable {v} in
protected theorem _root_.SteinbergRankThree.Into.bundle (h : Into v.const ε X Y) (m : T ∈ v.frames) (f : S.Fits T E) (x : X.Over v.const v.field)
    (y : Y.Over v.const v.field) : Into v.const ε (v.bundle T E X) (v.bundle T E Y) := by
  obtain ⟨Q, Q', q, q', z, z', e, h⟩ := Including.into_iff.1 h
  have c {Q : Ω.Sub Unit} (q : v.const Q) (z : Q ≠ ⊥) : (sys Q ⊥).Over v.const v.field :=
    Sys.over_sys.2 ⟨q, Class.bot _, (exc_nonneg ..).lt_of_ne' (by simpa)⟩
  replace h := h.bundle m f (x.mul (c q z)) (y.mul (c q' z'))
  rw [v.bundle_mul_const m f x, v.bundle_mul_const m f y] at h
  rw [Including.into_iff, v.rank_bundle m f x, v.rank_bundle m f y]
  exact ⟨Q, Q', q, q', z, z', by linear_combination T.unit * E.area * e, h.mono (by linarith)⟩

theorem const_swaps : v.const.Swaps v.field := v.rich.swaps_iff_le_exchangeable.2 v.field_le_overfield_const

theorem into_bundle_mul (m : T ∈ v.frames) (f : S.Fits T E) (x : X.Over v.const v.field) (y : Y.Over v.const v.field) :
    Into v.const 0 (v.bundle T E X) (v.bundle T E (X * Y)) := (into_mul v.rich v.const_swaps X y).bundle m f x (x.mul y)

theorem into_bundle (m : T ∈ v.frames) (f : S.Fits T E) (_ : E ≠ 0) (z : Z.Over v.const v.field) :
    Into v.const 0 (v.pad T E) (v.bundle T E Z) := by simpa [v.bundle_one m f] using v.into_bundle_mul m f .one z

end SteinbergRankThree.Surface.Var
