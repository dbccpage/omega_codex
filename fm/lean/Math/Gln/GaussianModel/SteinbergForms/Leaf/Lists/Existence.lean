import Gln.GaussianModel.SteinbergForms.Leaf.Lists.TubePieces
import Gln.GaussianModel.SteinbergForms.Leaf.Lists.CommonUnit
import Gln.GaussianModel.SteinbergForms.Leaf.Lists.FundamentalDomains

noncomputable section

namespace SteinbergForms.Leaf.Setting

open GaussianFoundations Maass RankTwoForms Filter Topology MeasureTheory Set Grids
open SteinbergRankThree (AdicField)
open SteinbergRankThree.Datum (ℓ)
open Filling.Cells (HasMass apart)
open scoped NNReal Pointwise MatrixGroups

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] (L : Setting K (m + 1) Γ G) {v : Vertex m} {V : Finset Rim} {B Y : Set (Pt (m + 1))} {C C' : Set SL(m + 1, ℚ_[ℓ])} {r R : ℝ}

private theorem exists_grids (h : (V : Set Rim).Pairwise Rim.Apart) {T : V → Set (Pt (m + 1))} (k : ∀ c : V, T c ∈ (v.over c).generic) {b} (p : 0 < b) :
    ∃ X : Grid v V, X.count = b ∧ ∀ u : X.Node, u.class ⊆ T u.1 ∧ ∀ s > 0, (u.tube s s).Nonempty := by
  choose F f sub using fun c => exists_poly (k c)
  choose Q a b using fun c : V => (v.over c).exists_affinoid
  choose H g points using fun c : V => (v.over c).points (a c) (b c)
  refine (Grid.exists_generic v h (F := ∏ c, F c * H c) (by rw [Primitive, map_prod]; exact Finset.prod_ne_zero_iff.2 fun c _ => (f c).mul (g c)) p).imp fun X => .imp_right fun h u => ?_
  have e := unit_of_dvd u.value_le (h u).2 (Finset.dvd_prod_of_mem _ (Finset.mem_univ u.1))
  refine ⟨fun z i => sub u.1 z i.1 _ u.value_le (u.near_value i) (unit_of_dvd u.value_le e (dvd_mul_right ..)), fun s o => ?_⟩
  obtain ⟨z, ⟨i, t⟩, d, -⟩ := points u.1 u.spot u.coeff _ u.value_le (unit_of_dvd u.value_le e (dvd_mul_left ..)) (by simp [Grid.Node.value, place])
    (fun j => sharp_constant (u.coeff_mem j) (by split; exacts [Roots.unity_ne, (h u).1])) _ (negPower_pos (s + u.1.1.depth))
  replace i := (a _).bounded.log_ne i
  exact ⟨z, (u.mem_tube o o).2 ⟨i, fun k j => (t k j).trans (mul_le_mul' (by simpa using u.1.1.pos.le) ((nnnorm_form ..).trans_le (row_le v i k 0))), d⟩⟩

variable {L} in
def Listing.Movable (X : L.Listing v V) (C : Set SL(m + 1, ℚ_[ℓ])) : Prop :=
  ∀ h ∈ C, ∀ j, HasMass (h • X.piece j) (fun i z => ((X.node j).dist i z / pw (X.depth ((X.node j).2.1.1 i)) : ℝ≥0)) X.mass

private theorem of_domain (h : (V : Set Rim).Pairwise Rim.Apart) (y : Affinoid Y) (sub : B ⊆ Y)
    (bdd : ∀ c ∈ V, ∀ᶠ z in (v.over c).generic, ∃ γ : SL(m + 1, ℚ_[ℓ]), γ • z ∈ B) (k : IsCompact C) (k' : IsCompact C') (p : 0 < r) :
    ∀ᶠ a in atTop, ∀ μ, Common a Y μ → ∀ D : L.Domain (principal m a), (∀ j, D.shift j ∈ C) → ∃ᶠ X in L.long v V,
      X.unit = (patterns m).card * (∑ j, volume.real (D.leaves j)) * (L.unit * μ * simplex (Colour m)) ∧ X.Movable C' ∧
      ∀ j, (∃ i, X.leaves j = D.leaves i ∧ (X.point j).1 = D.point i) ∧ (X.point j).2 ∈ C • B ∧ ∀ z ∈ X.piece j, apart (X.point j).2 z ≤ r := by
  classical
  filter_upwards [Grid.Node.eventually_piece v V y sub (k.union (k'.mul k)) p] with a H μ common D shift
  obtain ⟨s, s₀, t, t₀, H⟩ := H μ common
  refine frequently_iff.2 fun {S} i => ?_
  obtain ⟨S, ⟨N, n, big⟩, S', i, rfl⟩ := i
  rw [mem_iInf_of_finite] at i
  obtain ⟨S', i, rfl⟩ := i
  choose A i gen using fun c => mem_comap.1 (i c)
  choose T i small using fun c => eventually_smallSets.1 (i c)
  obtain ⟨b, b₀, n⟩ := ((eventually_gt_atTop 0).and (tendsto_const_div_atTop_nhds_zero_nat ((∑ k : Option (Fin 2), (k.elim t fun _ => s) + 1 : ℕ) : ℝ) n)).exists
  obtain ⟨X, rfl, good⟩ := exists_grids h (fun c => inter_mem (i c) (bdd c c.2)) b₀
  choose P o mem tube orbit H using fun u => H u (fun z i => ((good u).1 i).2) (good u).2
  have E (k : Option (Fin 2)) : ((k.elim t fun _ => s : ℕ) : ℝ) = k.elim (t : ℝ) fun _ => s := by cases k <;> rfl
  refine ⟨{ toGrid := X
            apart := h
            depth k := k.elim t fun _ => s
            depth_pos k := k.casesOn t₀ fun _ => s₀
            J := X.Node × D.J
            node := Prod.fst
            leaves j := D.leaves j.2
            piece j := D.shift j.2 • P j.1
            point j := (D.point j.2, D.shift j.2 • o j.1)
            point_mem j := ⟨D.point_mem _, smul_mem_smul_set (mem _).2⟩
            measurable _ := D.measurable _
            leaves_subset _ := D.subset _
            affinoid _ := (H _ _ (.inl (shift _))).1
            dist_le j := by rintro _ ⟨z, i, rfl⟩; simpa only [E] using ((j.1.smul_mem_tube _).2 (tube _ i)).2
            unique u g z n l := ?_
            eq_or_disjoint := ?_
            mass := μ
            hasMass j := by simp only [E]; exact (H _ _ (.inl (shift _))).2.1
            covolume := _
            covolume_pos := D.volume_pos
            sum_volume u := by rw [Fintype.sum_prod_type, Fintype.sum_eq_single u fun _ n => by simp [n]]; simp },
    ⟨big n, mem_iInter.2 fun c => gen c (small c _ (iUnion_subset fun p _ i => ((good (c, p)).1 i).1))⟩, rfl,
    fun h i j => by simp only [E, smul_smul]; exact (H _ _ (.inr (mul_mem_mul i (shift _)))).2.1,
    fun j => ⟨⟨_, rfl, rfl⟩, Set.smul_mem_smul (shift _) (mem _).1, (H _ _ (.inl (shift _))).2.2⟩⟩
  · obtain ⟨b, e⟩ := orbit u z ⟨n, by simpa only [E] using l⟩
    obtain ⟨⟨γ, j⟩, x, y⟩ := D.unique g b
    simp only [← mul_assoc, ← e, mul_smul, ← mem_smul_set_iff_inv_smul_mem] at x y
    refine ⟨(γ, u, j), ⟨rfl, x⟩, ?_⟩
    rintro ⟨δ, _, k⟩ ⟨rfl, i⟩; cases y (δ, k) i; rfl
  rintro ⟨u, j⟩ ⟨_, j'⟩ h ⟨⟩
  refine or_iff_not_imp_right.2 fun n => ?_
  obtain ⟨z, x, y⟩ := not_disjoint_iff.1 n
  simp only [smul_smul, mem_smul_set_iff_inv_smul_mem] at x y ⊢
  obtain ⟨b, e⟩ := orbit u z ((u.smul_mem_tube _).1 (tube u y))
  ext w; simp only [mem_smul_set_iff_inv_smul_mem]
  by_cases i : w ∈ u.tube s t; swap; · constructor <;> exact fun k => (i ((u.smul_mem_tube _).1 (tube u k))).elim
  obtain ⟨c, f⟩ := orbit u w i
  rw [f, f, ← mul_mem_cancel_left (mul_mem ((e _).1 y) (inv_mem ((e _).1 x)))]; simp [mul_assoc]

variable (v V) in
theorem _root_.SteinbergForms.Leaf.Grids.generic_bounded : ∃ B, Bounded B ∧ ∀ c ∈ V, ∀ᶠ z in (v.over c).generic, ∃ γ : SL(m + 1, ℚ_[ℓ]), γ • z ∈ B := by
  choose Q a b using fun c => (v.over c).exists_affinoid
  exact ⟨V.sup Q, V.sup_induction ⟨0, one_pos, 1, by simp⟩ (fun _ a _ => a.union) fun c _ => (a c).bounded,
    fun c i => ((v.over c).transitive (a c) (b c)).mono fun _ => .imp fun _ j => Finset.le_sup (f := Q) i j⟩

private theorem entry_smul (k : IsCompact C) (l : R < 1) : ∃ R' < 1, ∀ h ∈ C, ∀ z : Pt (m + 1), ‖z.entry‖ ≤ R → ‖(h • z).entry‖ ≤ R' := by
  obtain ⟨M, b⟩ := k.exists_bound_of_continuousOn (f := fun h : SL(m + 1, ℚ_[ℓ]) => Matrix.of.symm h.1) (Continuous.continuousOn (by exact continuous_subtype_val))
  refine ⟨max R 0 ^ (max M 1)⁻¹, Real.rpow_lt_one (by simp) (by simpa) (by positivity), fun h i z d => ?_⟩
  simp only [pi_norm_le_iff_of_nonempty] at b d ⊢
  refine fun x y => (congrArg norm (z.site_apply (h.1 x) y)).trans_le (Local.sum_le (by positivity) fun j _ => ?_)
  by_cases n : h.1 x j = 0; · simp only [n, zero_smul, norm_zero]; positivity
  grw [Roots.norm_smul n, le_max_of_le_left (c := 0) (d j y)]
  exact Real.rpow_le_rpow_of_exponent_ge' (by simp) (by simp [l.le]) (by positivity) (inv_anti₀ (by simpa) (le_max_of_le_left (b h i x j)))

theorem exists_movable (two : 2 ≤ m) : ∃ κ > 0, ∀ O ⊆ L.window, IsOpen O → O.Nonempty → ∀ R < 1, ∃ R' < 1, ∀ (v : Vertex m) (V : Finset Rim),
    (V : Set Rim).Pairwise Rim.Apart → (∀ c ∈ V, ∀ᶠ z in (v.over c).generic, ∃ γ : SL(m + 1, ℚ_[ℓ]), ‖(γ • z).entry‖ ≤ R) →
    ∀ C, IsCompact C → ∀ U ∈ 𝓝 (1 : G), ∀ r > 0, ∃ᶠ X in L.long v V, X.Movable C ∧ X.unit = κ ∧ ∀ j, X.leaves j ⊆ O ∩ (X.point j).1 • U ∧
      ∀ z ∈ X.piece j, ‖z.entry‖ ≤ R' ∧ ‖z.entry - (X.point j).2.entry‖ ≤ r := by
  have w : Vertex m := ⟨1, 0, 0, 1, one_pos⟩
  obtain ⟨c, le⟩ := L.exists_unit_le_of_frequently w two
  obtain ⟨B, b, bdd⟩ := generic_bounded w {c}
  have ref {Y C} (y : Affinoid Y) (s) (k : IsCompact C) := L.of_domain (by simp) y s bdd k k one_pos
  obtain ⟨κ, f⟩ : ∃ κ, ∃ᶠ X in L.long w {c}, X.unit = κ := by
    obtain ⟨⟨Y, s, y⟩, C, k, h⟩ := And.intro (Potential.around_bounded b) (L.exists_fine .rfl L.isOpen_window L.nonempty_window)
    obtain ⟨a, ⟨μ, -, common⟩, ref⟩ := ((Filling.Cells.eventually_mass (bounded_transpose y.bounded)).and (ref y (Potential.subset_of_around s) k)).exists
    obtain ⟨D, h⟩ := h (principal m a) isClopen_principal.2 isCompact_principal _ univ_mem
    exact ⟨_, (ref μ common D fun j => (h j).1).mono fun _ => And.left⟩
  refine ⟨κ, ?_, fun O s o n R l => ?_⟩
  · obtain ⟨X, rfl⟩ := f.exists
    exact X.unit_pos (not_isEmpty_iff.1 fun _ => by simpa using X.sum_share 1).some
  obtain ⟨C, k, h⟩ := L.exists_fine s o n
  obtain ⟨R', l', move⟩ := entry_smul k l
  refine ⟨max R' 2⁻¹, max_lt l' (by norm_num), fun v V apart gen C' k' U u r p => ?_⟩
  obtain ⟨_, ⟨_, -, e, e₀, off⟩, gen'⟩ := generic_bounded v V
  obtain ⟨Y, s, y⟩ := Potential.around_bounded (b.union (show Bounded {z : Pt (m + 1) | ‖z.entry‖ ≤ R ∧ e ≤ ‖z.base.log‖} from ⟨R, l, e, e₀, fun _ => id⟩))
  obtain ⟨s, s'⟩ := union_subset_iff.1 (Potential.subset_of_around s)
  obtain ⟨a, ⟨μ, -, common⟩, ref, new⟩ := ((Filling.Cells.eventually_mass (bounded_transpose y.bounded)).and <| (ref y s k).and <|
    L.of_domain (v := v) (r := min r 2⁻¹) apart y s' (fun c i => ((gen c i).and (gen' c i)).mono fun z ⟨⟨γ, x⟩, _, y⟩ => ⟨γ, x, by simpa using (off _ y).2⟩) k k' (by positivity)).exists
  obtain ⟨D, h⟩ := h (principal m a) isClopen_principal.2 isCompact_principal U u
  replace ref := (ref μ common D fun j => (h j).1).mono fun _ => And.left
  refine (new μ common D fun j => (h j).1).mono fun X ⟨e, M, H⟩ => ⟨M, e.trans ((le _ _ ref f).antisymm (le _ _ f ref)), fun j => ?_⟩
  obtain ⟨⟨i, x, y⟩, ⟨g, c, z, b, e⟩, d⟩ := H j
  replace b := move g c z b.1
  dsimp only at e; rw [e] at b; rw [x, y]
  refine ⟨(h i).2, fun w i => ⟨?_, (d w i).trans inf_le_left⟩⟩
  have := Local.add_le (le_max_of_le_right ((d w i).trans inf_le_right)) (le_max_of_le_left b)
  rwa [sub_add_cancel] at this

end SteinbergForms.Leaf.Setting
