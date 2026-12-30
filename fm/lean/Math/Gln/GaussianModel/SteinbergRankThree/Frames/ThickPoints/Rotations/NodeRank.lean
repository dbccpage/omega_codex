import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.Ranks
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rotations.NodeRank.Coranks

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Jets

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)
  {T : Fin 5 → Frame Ω G P} {α β E : Profile G} {C U X Y Z : Ω.Sub Unit} {x : P} {ε : ℝ}

def _root_.SteinbergRankThree.Rotations.rest (T : Fin 5 → Frame Ω G P) (β : Profile G) (Z : Ω.Sub Unit) (x : P) (E : Profile G) : ℝ :=
  exc (T 0).space (Z ⊔ (T 3).space ⊓ (T 4).K x β ⊔ (T 0).D (T 3) β ⊔ (T 0).K x E)

open Rotations

variable (m : ∀ i, T i ∈ v.frames) (d : Pairwise fun i j => Disjoint (T i).sites (T j).sites) (b : S.Fits (T 3) β) (b' : S.Fits (T 4) β)
  (z : v.const Z) (oZ : On ((T 0).sites ∪ (T 1).sites ∪ (T 2).sites)ᶜ Z)
include d

section
omit [Complete Ω] [IsRich Ω]

private theorem off_K (i j x ψ) (h : i ≠ j := by decide) : On (T i).sitesᶜ ((T j).K x ψ) := On.compl ((T j).on_K x ψ) (d h)

private theorem off_space (i j) (h : i ≠ j := by decide) : On (T i).sitesᶜ (T j).space := On.compl (T j).on_space (d h)

include oZ in
private theorem off_rel (i x) (β : Profile G) (h : i ≤ 2 := by decide) : On (T i).sitesᶜ (Z ⊔ (T 3).space ⊓ (T 4).K x β) :=
  Class.sup _ (On.mono oZ (by obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := (by omega) <;> grind))
    (Class.inf _ (off_space d i 3 (by omega)) (off_K d i 4 x β (by omega)))

end

include m b oZ

theorem rest_pt (b₀ : S.Fits (T 0) β) (e : S.Fits (T 0) E) : rest T β Z v.pt E = (T 0).unit * E.area * v.sizeOn E (v.framed (T 3) (T 4) β ⊤ Z) := by
  rw [← v.excess_eq_sizeOn (m 0) e (v.field_K (m 3) β) ⟨Class.top _, off_rel d oZ 0 _ β, off_K d 0 3 _ β⟩]
  simp [rest, v.jets_K (m 0) e (m 3) (d (by decide)) b₀ b, sup_assoc]

theorem sum_rest_le (b₀ : S.Fits (T 0) β) {n : ℕ} {F : Fin n → Profile G} (h : Pairwise fun i j => Disjoint (F i) (F j))
    (f : S.Fits (T 0) (∑ j, F j)) (x E) :
    ∑ j, (rest T β Z x (F j) - rest T β Z v.pt (F j)) ≤ rest T β Z x E - rest T β Z v.pt E + 2 * (T 0).unit * (∑ j, F j).areaDist E := by
  have e (j) : S.Fits (T 0) (F j) := f.mono (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j))
  have p : ∑ j, rest T β Z x (F j) ≤ rest T β Z x (∑ j, F j) := sum_excess_sup_kernel_le (h.set_pairwise _) f _ x
  have q : rest T β Z v.pt (∑ j, F j) = ∑ j, rest T β Z v.pt (F j) := by
    simp only [v.rest_pt m d b oZ b₀, e, f, sizeOn, mul_assoc, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, framed_ker,
      v.area_mul_acts_sum (fun j _ => (e j).small) (h.set_pairwise _) (v.field_K (m 3) β)]
  have l (x) : |rest T β Z x (∑ j, F j) - rest T β Z x E| ≤ (T 0).unit * (∑ j, F j).areaDist E := by
    have k (A B) : rest T β Z x A - rest T β Z x B ≤ dist ((T 0).K x B) ((T 0).K x A) := by
      grw [sub_le_iff_le_add', rest, rest, excess_triangle₄ _ (_ ⊔ (T 0).K x B) (_ ⊔ (T 0).K x A), excess_sup_sup, excess_self₃, zero_add, ← excess_le_dist₂]
    exact (abs_sub_le_iff.2 ⟨(k ..).trans_eq (dist_comm ..), k ..⟩).trans ((T 0).dist_K_le ..)
  rw [Finset.sum_sub_distrib]; linarith [abs_le.1 (l x), abs_le.1 (l v.pt)]

include b' z

theorem corank_pt_le (e : S.Fits (T 0) E) (a : S.Fits (T 1) α) (c : C = ⊥ ∨ C = ⊤) (k : v.const X) (l : X ≤ (T 0).space) (u : G) (x) :
    exc (T 0).space (X ⊔ (T 0).K v.pt E ⊔ (C ⊓ (T 1).K (u • v.pt) α ⊔ (Z ⊔ (T 3).space ⊓ (T 4).K v.pt β))) ≤
      exc (T 0).space (X ⊔ (T 0).K x E ⊔ (C ⊓ (T 1).K (u • x) α ⊔ (Z ⊔ (T 3).space ⊓ (T 4).K x β))) := by
  replace c (K : Class Ω) : K C := by obtain rfl | rfl := c <;> in_class
  have s (i) := v.const_space (m i)
  have h (y) : exc (T 0).space (X ⊔ (T 0).K y E ⊔ (C ⊓ (T 1).K (u • y) α ⊔ (Z ⊔ (T 3).space ⊓ (T 4).K y β))) = rk (T 0).space -
      rk (Finset.univ.sup (fun i => ![⊤, C ⊓ (T 0).space, (T 3).space ⊓ (T 0).space] i ⊓ (![T 0, T 1, T 4] i).K (![1, u, 1] i • y) (![E, α, β] i)) ⊔
        (X ⊔ Z ⊓ (T 0).space)) := by
    rw [excess_eq_rank_sub_rank_inf₂, inf_comm, sup_inf_assoc_of_le _ (sup_le l ((T 0).K_le ..)),
      (Frame.off_indep_space (Class.inf _ (c _) (off_K d 0 1 _ α))).sup_inf (Frame.off_indep_space (off_rel d oZ 0 y β)),
      (Frame.off_indep_space (On.mono oZ (by grind))).sup_inf (Frame.off_indep_space (Class.inf _ (off_space d 0 3) (off_K d 0 4 y β)))]
    congr 2
    simp [Fin.univ_succ, inf_right_comm _ (T 0).space]; ac_rfl
  rw [h, h]
  refine sub_le_sub_left (v.rk_finsetSup_K_le _ _ _ _ (fun i => ?_) (Class.sup _ k (Class.inf _ z (s 0))) x) _
  fin_cases i
  · exact ⟨m 0, e, Class.top _, Class.top _⟩
  · exact ⟨m 1, a, Class.inf _ (c _) (s 0), Class.inf _ (c _) (off_space d 1 0)⟩
  · exact ⟨m 4, b', Class.inf _ (s 3) (s 0), Class.inf _ (off_space d 4 3) (off_space d 4 0)⟩

variable (b₀ : S.Fits (T 0) β)
include b₀

theorem rest_pt_le (e : S.Fits (T 0) E) (x) : rest T β Z v.pt E ≤ rest T β Z x E := by
  convert v.corank_pt_le m d b b' z oZ e (S.fits_zero (v.subset (m 1))) (.inl rfl) (v.const_D (m 0) (m 3) (d (by decide)) b₀ b) (by simp) 1 x using 1 <;>
    rw [rest, bot_inf_eq, bot_sup_eq] <;> ac_rfl

theorem node_le_of_fits (a : S.Fits (T 1) α) (a' : S.Fits (T 2) α) (a₀ : S.Fits (T 0) α) (cU : v.const U) (oU : On (T 0).sitesᶜ U) (y : v.const Y)
    (oY : On (T 0).sitesᶜ Y) (e : S.Fits (T 0) E) (u u' : G) (x) :
    exc (U ⊓ (Y ⊓ (T 0).space)) ((T 1).K (u • x) α ⊔ (T 0).D (T 2) (α.about u') ⊔ (Z ⊔ (T 3).space ⊓ (T 4).K x β ⊔ (T 0).D (T 3) β ⊔ (T 0).K x E)) ≤
      (T 0).unit * E.area * v.sizeOn E (v.equation (T 1) (T 2) α U u u' * v.framed (T 3) (T 4) β Y Z) + (rest T β Z x E - rest T β Z v.pt E) := by
  have d₂ : Disjoint (T 0).sites (T 2).sites := d (by decide)
  have d₃ : Disjoint (T 0).sites (T 3).sites := d (by decide)
  have k₂ : v.dom (T 0) ((T 2).K (u' • v.pt) α) := (T 2).K_smul .. ▸ v.dom_K (m 2) d₂ _
  have k₃ := v.dom_K (m 3) d₃ β
  have k := Class.sup _ k₂ k₃
  have o := Class.sup _ (off_K d 0 1 (u • v.pt) α) (off_rel d oZ 0 v.pt β)
  rw [← v.excess_eq_sizeOn (m 0) e k.1 ⟨Class.inf _ oU oY, o, k.2⟩, ← inf_assoc]
  set M := U ⊓ Y ⊓ (T 0).space
  set N := (T 1).K (u • x) α ⊔ (T 0).D (T 2) (α.about u') ⊔ (Z ⊔ (T 3).space ⊓ (T 4).K x β ⊔ (T 0).D (T 3) β ⊔ (T 0).K x E)
  let J := (T 1).K (u • v.pt) α ⊔ (Z ⊔ (T 3).space ⊓ (T 4).K v.pt β) ⊔ v.jets (T 0) E ((T 2).K (u' • v.pt) α ⊔ (T 3).K v.pt β)
  let c := (1 - rk ((T 1).K x α)) * (1 - rk ((T 2).K x α))
  change _ ≤ exc M J + _
  have p : exc (T 0).space (M ⊔ J) ≤ exc (T 0).space (M ⊔ N) := by
    refine le_trans (excess_mono₃ le_rfl ?_) ((v.corank_pt_le m d b b' z oZ e a (.inr rfl) (X := M ⊔ (T 0).D (T 2) (α.about u') ⊔ (T 0).D (T 3) β)
      (Class.sup _ (Class.sup _ (Class.inf _ (Class.inf _ cU y) (v.const_space (m 0))) (v.const_D_about (m 0) (m 2) d₂ a₀ a' u'))
        (v.const_D (m 0) (m 3) d₃ b₀ b)) (by simp [M]) u x).trans_eq ?_)
    · unfold J
      grw [v.jets_sup (m 0) e k₂ k₃, v.jets_K (m 0) e (m 3) d₃ b₀ b, v.D_about_le_jets (m 0) (m 2) d₂ a₀ a' e, top_inf_eq]
      exact le_of_eq (by ac_rfl)
    · unfold N; rw [top_inf_eq]; ac_rfl
  have q : exc (T 0).space N ≤ rest T β Z x E * c := by
    have t (i) (h : i = 1 ∨ i = 2) : On (T i).sitesᶜ (Z ⊔ (T 3).space ⊓ (T 4).K x β ⊔ (T 0).D (T 3) β) :=
      Class.sup _ (off_rel d oZ i x β (by omega)) (On.compl ((T 0).on_D ..) (Set.disjoint_union_right.2 ⟨d (by omega), d (by omega)⟩))
    convert excess_D_about_sup_le a₀ a' d₂ e (Class.sup _ (off_K d 2 1 (u • x) α) (t 2 (.inr rfl))) u' x using 1
    · unfold N; ac_rfl
    · rw [sup_assoc, excess_indep_sup ((T 1).on_K ..) (off_space d 1 0) (Class.sup _ (t 1 (.inl rfl)) (off_K d 1 0 x E)), S.rk_K a, ← S.rk_K a x, mul_assoc]
      rfl
  have r : exc (T 0).space J = rest T β Z v.pt E * c := by
    have h := v.excess_eq_sizeOn (p := ⟨⊤, _, _⟩) (m 0) e k.1 ⟨Class.top _, o, k.2⟩
    rw [top_inf_eq] at h
    rw [v.rest_pt m d b oZ b₀ e, h, mul_assoc _ _ c]
    obtain rfl | n := eq_or_ne E 0
    · simp
    have f := v.sizeOn_mul_rel (p := v.framed (T 3) (T 4) β ⊤ Z) (Z := (T 1).K (u • v.pt) α) (e.isCell n) k₃.1
      ⟨Class.top _, off_rel d oZ 1 _ β, off_K d 1 3 _ β⟩ (Class.top _) (by simpa using (T 1).on_K ..)
    have g {X : Ω.Sub Unit} (o : On (T 2).sitesᶜ X) :=
      v.acts_mul (e.isCell n) k₃.1 (Class.top _) k₂.1 o (off_K d 2 3 _ β) (Class.top _) (by simpa using (T 2).on_K ..)
    simp only [pow_unit, inf_top_eq, sup_comm ((T 3).K ..)] at g
    simp only [sizeOn, JetPiece.mul_src, JetPiece.mul_rel, JetPiece.mul_ker, framed, inf_idem, top_sup_eq, sup_bot_eq] at f ⊢
    rw [sup_comm ((T 1).K ..), g (Class.top _), g (Class.sup _ (off_rel d oZ 2 _ β) (off_K d 2 1 _ α)), ← sub_mul, f]
    simp [exc, c, S.rk_K a, S.rk_K a', mul_assoc]
  rw [excess_sup_right_eq_sub₃ _ M, excess_sup_right_eq_sub₃ _ M, sup_eq_left.2 inf_le_right] at p
  have l : c ≤ 1 := (mul_le_of_le_one_left (sub_nonneg.2 (rk_le_one _)) (sub_le_self _ (rk_nonneg _))).trans (sub_le_self _ (rk_nonneg _))
  nlinarith [v.rest_pt_le m d b b' z oZ b₀ e x]

theorem node_le (a : S.Fits (T 1) α) (a' : S.Fits (T 2) α) (a₀ : S.Fits (T 0) α) {τ : ℝ} (w : S.bound * τ ≤ (T 0).width)
    (cU : v.const U) (oU : On ((T 0).sites ∪ (T 3).sites)ᶜ U) (y : v.const Y) (oY : On ((T 0).sites ∪ (T 1).sites ∪ (T 2).sites)ᶜ Y)
    {𝒦 : Set G} (k : IsCompact 𝒦) (n : S.nhd ∈ 𝓝ˢ 𝒦) (u : G) (e : 0 < ε) (x) : ∀ᶠ ψ : Profile G in plateau G τ, ∀ g ∈ 𝒦,
      exc (U ⊓ (Y ⊓ (T 0).space)) ((T 1).K (u • x) α ⊔ (T 0).D (T 2) (α.about (u * g⁻¹)) ⊔
          (Z ⊔ (T 3).space ⊓ (T 4).K x β ⊔ (T 0).D (T 3) β ⊔ (T 0).K (g • x) ψ)) ≤
        (T 0).unit * ψ.area * (v.sizeOn (ψ.about g) (v.equation (T 1) (T 2) α U u (u * g⁻¹) * v.framed (T 3) (T 4) β Y Z) + ε) +
          (rest T β Z x (ψ.about g) - rest T β Z v.pt (ψ.about g)) := by
  obtain ⟨V, h, s⟩ := compact_open_separated_mul_left k isOpen_interior (subset_interior_iff_mem_nhdsSet.2 n)
  filter_upwards [plateau_support h, plateau_peak] with ψ l p g i
  have f : S.Fits (T 0) (ψ.about g) :=
    ⟨a₀.mem, fun t j => interior_subset (s ⟨t * g⁻¹, l ((ψ.tsupport_about_eq g).le j), g, i, by simp⟩), by simpa [p]⟩
  grw [(T 0).K_smul, v.node_le_of_fits m d b b' z oZ b₀ a a' a₀ cU (On.mono oU (by simp)) y (On.mono oY (by grind)) f, ψ.area_about, ← e, add_zero]
  exact mul_nonneg (T 0).unit_pos.le ψ.area_nonneg

end SteinbergRankThree.Surface.Var
