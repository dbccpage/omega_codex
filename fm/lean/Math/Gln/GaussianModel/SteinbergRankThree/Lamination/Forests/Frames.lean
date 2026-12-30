import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.OrderAdditivity
import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.Lattice

namespace SteinbergRankThree.Lam

open GaussianFoundations Maass RankTwoForms Half Finset Function Filter Topology
open scoped Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

namespace Forests

@[irreducible] noncomputable def move {G : HaarGroup} (g h : G) (ψ : Profile G) : Profile G := (h • ψ).about g⁻¹

@[simp] theorem move_apply (g h : 𝔾) (ψ : Profile 𝔾) (u : 𝔾) :
    DFunLike.coe (F := no_index _) (α := no_index _) (β := no_index _) (move (G := no_index 𝔾) g h ψ) u = ψ (h⁻¹ * (u * g)) :=
  (by simp [move] : ∀ (G : HaarGroup) (g h : G) ψ u, move g h ψ u = ψ (h⁻¹ * (u * g))) 𝔾 g h ψ u

@[simp] theorem peak_move {G : HaarGroup} (g h : G) (ψ) : (move g h ψ).peak = ψ.peak := by simp [move]

theorem D_move (T T' : Frame K 𝔾 Point) (g h ψ) : (T.translate g).D (T'.translate h) ψ = T.D T' (move g h ψ) := by rw [move]; exact Frame.D_translate ..

omit [ValuedField K] in
theorem K_move (T : Frame K 𝔾 Point) (h x ψ) : (T.translate h).K x ψ = T.K x (move 1 h ψ) :=
  congrArg (T.K x) (by ext; rw [move_apply, mul_one]; rfl)

theorem sparse_move {B} {U : Set 𝔾} (s : Sparse B U) {ψ : Profile 𝔾} (l : tsupport ψ ⊆ U) (g h : 𝔾) : Sparse B (support (move g h ψ)) :=
  (s.translate h⁻¹ g).mono le_rfl fun u (m : move g h ψ u ≠ 0) => l (subset_tsupport _ (by rwa [move_apply, ← mul_assoc] at m))

theorem eventually_bound : ∀ᶠ b : ℝ in atTop, ∀ (F : Framing K) {x}, b * x ≤ rate * F.w → graphCostWidth * x < F.w / 2 := by
  have r := rate_pos
  filter_upwards [eventually_gt_atTop (2 * graphCostWidth * rate)] with b h F x l
  obtain p | p := le_or_gt x 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) p).trans_lt (half_pos F.pos)
  · exact lt_of_mul_lt_mul_left (by nlinarith) r.le

end Forests

open Forests

variable (K)

theorem eventually_mul_le_of_cover : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, ∀ {T T' ψ} {C : Profile 𝔾} (s : Finset 𝔾),
    (Frames.mk (frames K) b V).Fits T ψ → (Frames.mk (frames K) b V).Fits T' ψ → Disjoint T.sites T'.sites → tsupport C ⊆ (s : Set 𝔾) * V →
      b * (#s * C.peak) ≤ T.width → ∀ (x) {A B : Profile 𝔾}, (∀ u v, A u < C u → 0 < ψ v → C u - A u + ψ v ≤ B (v * u)) →
        T.K x A ⊓ T'.K x B ≤ T.D T' ψ ⊔ T.K x C ⊓ T'.space := by
  obtain ⟨U, n, sp⟩ := (eventually_sparse graphSpread).exists_mem_of_smallSets
  filter_upwards [eventually_smallSets_subset.2 (interior_mem_nhds.2 n)] with V sub
  filter_upwards [eventually_bound (K := K)] with b wide
  rintro _ _ ψ C s ⟨⟨F, g, rfl⟩, small, v⟩ ⟨⟨F', h, rfl⟩, -, w⟩ d cover c x A B l
  rw [D_move, K_move, K_move, K_move, Frame.translate_space]
  refine DisjointFramings.mul_le ⟨![F, F'], by simp [Pairwise, Fin.forall_fin_two]; exact ⟨d, d.symm⟩⟩ (A := move 1 g A) (B := move 1 h B) (C := move 1 g C)
    (l := s.toList.map fun a => {u | a⁻¹ * g⁻¹ * u * 1 ∈ interior U}) (List.forall_mem_map.2 fun a _ =>
      ⟨(isOpen_interior.preimage (by fun_prop)).measurableSet, (sp.mono le_rfl interior_subset).translate _ _⟩) (fun u m => ?_)
    (sparse_move sp (small.trans (sub.trans interior_subset)) g h) ?_ ?_ x fun u v a b => ?_
  · obtain ⟨a, m, y, k, e⟩ := cover (subset_tsupport C (by simpa using m : C (g⁻¹ * u) ≠ 0))
    exact ⟨_, List.mem_map_of_mem (mem_toList.2 m), by simpa [mul_assoc, ← show a * y = g⁻¹ * u from e] using sub k⟩
  · simpa [mul_add] using add_lt_add (wide F c) (wide F v)
  · simpa using (wide F' w).trans (half_lt_self F'.pos)
  · simpa [mul_assoc] using l (g⁻¹ * u) (h⁻¹ * (v * g)) (by simpa using a) (by simpa using b)

theorem eventually_triangles : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, (Frames.mk (frames K) b V).Triangles := by
  filter_upwards [eventually_sparse graphSpread] with V sp
  filter_upwards [eventually_bound (K := K)] with b wide
  rintro _ _ _ ψ φ ⟨⟨A, f, rfl⟩, s, a⟩ ⟨⟨B, g, rfl⟩, -, b⟩ ⟨-, t, b'⟩ ⟨⟨C, h, rfl⟩, -, c⟩ d d' d'' χ l
  let T : DisjointFramings K (Fin 3) := ⟨![A, B, C], by simp [Pairwise, Fin.forall_fin_succ]; exact ⟨⟨d, d'⟩, ⟨d.symm, d''⟩, d'.symm, d''.symm⟩⟩
  simp only [D_move, Frame.translate_space]
  refine le_trans (le_inf ?_ inf_le_left) ((T.triangle (χ := move f h χ) (sparse_move sp s f g) (sparse_move sp t g h) (fun v => ?_) fun u v a b => ?_).trans
    (sup_le_sup (le_inf inf_le_right (inf_le_of_left_le (T.space_eq.trans_le (iInf_le _ 2))))
      (le_inf inf_le_right (inf_le_of_left_le (T.space_eq.trans_le (iInf_le _ 0))))))
  · grw [T.space_eq, Frame.D_le]
    exact le_iInf fun v => by fin_cases v; exacts [inf_le_of_left_le inf_le_left, inf_le_right, inf_le_of_left_le inf_le_right]
  · fin_cases v <;> simp [T] <;> linarith [wide A a, wide B b, wide B b', wide C c, A.pos, C.pos]
  · simpa [mul_assoc] using l (g⁻¹ * (u * f)) (h⁻¹ * (v * g)) (by simpa using a) (by simpa using b)

theorem eventually_monomials : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, (Frames.mk (frames K) b V).Monomials := by
  classical
  filter_upwards [eventually_sparse graphSpread] with U sp
  filter_upwards [eventually_bound (K := K)] with b wide V _ _ T up ψ ⟨mem, d, ⟨depth, lt⟩, small, w⟩ A B C le h
  obtain rfl | ⟨a, a'⟩ := A.eq_empty_or_nonempty; simp
  obtain rfl | ⟨c, c'⟩ := B.eq_empty_or_nonempty; simp
  have : Nonempty C := let ⟨c, m, _⟩ := h 1 a a' c c'; ⟨c, m⟩
  choose T' g e using mem
  obtain rfl := funext e
  choose x y e using exists_place
  let T : DisjointFramings K V := ⟨T', d⟩
  let F : Forest V := ⟨fun v => (up v).map id fun p => (x p, y p), depth, fun {u v} e => lt u v (by revert e; cases up v <;> simp)⟩
  let μ (a : V → Profile 𝔾) v := move ((up v).elim g 1) (g v) (a v)
  have eq (A : Finset _) : A.sup (Frame.monomial (fun v => (T' v).frame.translate (g v)) up) = ⨆ a : A, ⨅ v, F.edge T v (μ a v) := by
    rw [Finset.sup_eq_iSup, iSup_subtype']
    refine iSup_congr fun a => iInf_congr fun v => congrArg₂ min T.space_eq.symm ?_
    simp only [F, μ]; cases up v
    · exact D_move ..
    · exact (K_move ..).trans (congrArg₂ (T' v).frame.K (e _).symm rfl)
  simp only [eq]
  refine Forest.Fits.le_iSup ⟨fun v => (μ ψ v).peak, fun v => ⟨F.cost_forest_order_bound_peak (sparse_move sp (small v) _ _) (fun c u => by simpa [μ] using le c c.2 v _) v,
    .trans (wide (T' v) (le_of_eq_of_le ?_ (w v))) (half_lt_self (T' v).pos)⟩⟩ fun ε p => ?_
  · simp only [Forest.load, μ, peak_move]
    congr 3 with u; cases h : up u <;> simp [F, h]
  obtain ⟨M, a, m⟩ := F.exists_locally T p fun a : A => μ a
  obtain ⟨N, b, n⟩ := F.exists_locally T p fun a : B => μ a
  refine ⟨M ⊓ N, (inf_le_inf a b).trans (T.source.sub_inf ..).ge, fun s k => ((m s k.1).inf (n s k.2) fun _ _ => (Divisor.continuous _).measurable).mono ?_⟩
  intro u (a, b)
  obtain ⟨c, m, l⟩ := h (fun v => (g v)⁻¹ * (u v * (up v).elim g 1)) a a.2 b b.2
  refine ⟨⟨c, m⟩, fun v => le_max_iff.2 ((le_max_iff.1 (l v)).imp ?_ ?_)⟩ <;> exact fun l => max_le_max (sub_le_sub_right (by simpa [μ] using l) _) le_rfl

end SteinbergRankThree.Lam
