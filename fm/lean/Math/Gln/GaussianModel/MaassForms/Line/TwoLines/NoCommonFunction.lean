import Gln.GaussianModel.MaassForms.Line.Values.Count
import Gln.GaussianModel.MaassForms.Line.Interpolation.Constancy
import Gln.GaussianModel.MaassForms.Line.Frames.Main

noncomputable section
namespace Maass.Line
open GaussianFoundations GaussianFoundations.Galois Adelic Filter Topology Set
open scoped Pointwise
attribute [-simp] Matrix.GeneralLinearGroup.fin_two_smul
variable {k k' : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor k'] [Complete k'] [IsRich k'] {R : Set Site} {a δ : ℝ}

theorem Interpolable.interpolates {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve k G P} {l : Filter P} [l.NeBot] {A}
    (h : Interpolable C l A a) (f : l ≤ far G P) (o : ∀ᶠ x in l, On R (A x) ∧ rk (A x) = a) (p : 0 < δ) :
    ∃ α w, 0 < w ∧ ∀ T ∈ C.frames, T.width = w → Disjoint T.sites R → ∃ S, T.Interpolates α l A a δ S := by
  obtain ⟨α, n, z, s, m, h⟩ := h _ (half_pos p)
  refine ⟨α, _, z, fun T t w d => ?_⟩
  have g := inter_mem m o
  refine (T.exists_interpolates (A := A) (a := a) (w ▸ z) w (half_pos p).le ((Eventually.frequently g).filter_mono f)
    (fun x m => ⟨On.compl m.2.1 d, m.2.2⟩) fun x y mx my _ _ => ?_).imp fun S i => i.mono (le_inf f (le_principal_iff.2 g)) (by linarith)
  let v : Fin n ⊕ Fin n → P := Sum.elim (x ·) (y ·)
  have mem : ∀ i, v i ∈ s ∩ {x | On R (A x) ∧ rk (A x) = a} := Sum.forall.2 ⟨fun i => mx i i.2, fun i => my i i.2⟩
  have b := mul_le_mul_of_nonneg_left (h v fun i => (mem i).1) T.unit_pos.le
  rw [← w, ← rk_sol t (marksOn_range.2 fun i => On.compl (mem i).2.1 d), mul_left_comm] at b
  rw [sol_range] at b
  refine b.trans (rk_mono ?_)
  rw [inf_assoc]
  refine inf_le_inf_left _ (le_inf (Finset.le_inf fun i m => ?_) (Finset.le_inf fun i m => ?_))
  · exact Finset.inf_le_of_le (Finset.mem_univ (.inl ⟨i, Finset.mem_range.1 m⟩)) (by simp [v])
  · exact Finset.inf_le_of_le (Finset.mem_univ (.inr ⟨i, Finset.mem_range.1 m⟩)) (by simp [v])

variable {ℓ : ℕ} [Fact ℓ.Prime] {t : GL (Fin 2) (𝔸 ℓ)} {X : AddSubgroup (Plane ℓ)}

def Mixes (t : GL (Fin 2) (𝔸 ℓ)) (X : AddSubgroup (Plane ℓ)) : Prop :=
  ∀ r, ↑X ⊆ closure {u | ∃ a ∈ disc ℓ r, ∃ a' ∈ disc ℓ r, addr ℓ a ∈ X ∧ addr ℓ a - t • addr ℓ a' = u}

theorem Mixes.neBot_diagonal_of_mixes (h : Mixes t X) (o : IsOpen (X : Set (Plane ℓ))) {x y} (mx : x ∈ X) (my : y ∈ X) :
    (second x ×ˢ second (t⁻¹ • y) ⊓ map (fun u => (u, t⁻¹ • u)) (cocompact _ ⊓ 𝓟 X)).NeBot := by
  refine (((hasBasis_second x).prod (hasBasis_second _)).inf_basis_neBot_iff ((hasBasis_cocompact.inf_principal _).map _)).2 ?_
  rintro ⟨⟨V, r⟩, V', r'⟩ ⟨v, v'⟩ K c
  obtain ⟨B, b, n⟩ := exists_compact_mem_nhds (y - x)
  have e : ∀ᶠ u in 𝓝 (y - x), u ∈ X ∧ u ∈ B ∧ t⁻¹ • (u - (y - x)) ∈ V' :=
    inter_mem (o.mem_nhds (sub_mem my mx)) (inter_mem n (Continuous.tendsto' (f := fun u => t⁻¹ • (u - (y - x))) (by fun_prop) _ _ (by simp) v'))
  have line : Tendsto (fun s : ℝ => y - x + realAddr ℓ fun _ => s) (𝓝 0) (𝓝 (y - x)) :=
    Continuous.tendsto' (continuous_const.add (continuous_pi fun _ => by simp only [realAddr_apply]; fun_prop)) _ _ (add_zero _)
  obtain ⟨u, z, e⟩ : ∃ u ≠ 0, ∀ᶠ u in 𝓝 u, u ∈ X ∧ u ∈ B ∧ t⁻¹ • (u - (y - x)) ∈ V' := by
    by_cases z : y - x = 0
    · obtain ⟨s, p, e⟩ := (line.eventually e.eventually_nhds).exists_gt
      exact ⟨_, fun k => p.ne' (by simpa [z] using congr(($k 0).1)), e⟩
    · exact ⟨_, z, e⟩
  obtain ⟨s, l, l', small, small'⟩ := ((eventually_le_atBot r).and ((eventually_le_atBot r').and
    ((eventually_site_eq_zero (c.vadd (-x))).and (eventually_site_eq_zero (b.neg.smul t⁻¹))))).exists
  obtain ⟨_, ⟨⟨-, b, e⟩, z⟩, a, d, a', d', m, rfl⟩ := mem_closure_iff_nhds.1 (h s e.self_of_nhds.1) _ (e.and (eventually_ne_nhds z))
  refine ⟨(x + addr ℓ a, t⁻¹ • (x + addr ℓ a)), ⟨⟨0, mem_of_mem_nhds v, a, disc_mono l d, by simp⟩, _, e, a', disc_mono l' d', ?_⟩, _,
    ⟨fun k => ?_, add_mem mx m⟩, rfl⟩
  · simp only [smul_sub, smul_add, inv_smul_smul]; abel
  obtain rfl := small a d ⟨_, k, neg_add_cancel_left _ _⟩
  obtain rfl := small' a' d' (mem_inv_smul_set_iff.2 (by simpa using b))
  simp at z

theorem Mixes.constant {σ : Scale} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] {F : Quadratic ℓ E} {𝒜 : Adic σ E k}
    {m C} {C' : Curve k' (Shift ℓ) (Plane ℓ)} {A : Plane ℓ → k'.Sub Unit} (h : Mixes t X) (op : IsOpen (X : Set (Plane ℓ)))
    [n : (cocompact (Plane ℓ) ⊓ 𝓟 X).NeBot] (line : IsLine F 𝒜 m C) (j : SitedFieldEmbedding k k') (sub : ∀ T ∈ C.frames, T.map j ∈ C'.frames) (c : R.Countable)
    (o : ∀ᶠ u in cocompact _ ⊓ 𝓟 X, On R (A u) ∧ rk (A u) = a) (i : Interpolable C' (cocompact _ ⊓ 𝓟 X) A a)
    (i' : Interpolable C' (map (t⁻¹ • ·) (cocompact _ ⊓ 𝓟 (X : Set (Plane ℓ)))) (fun u => A (t • u)) a) :
    ∃ Y, Tendsto A (cocompact _ ⊓ 𝓟 X) (𝓝 Y) := by
  set l := cocompact (Plane ℓ) ⊓ 𝓟 X
  have f : l ≤ far (Shift ℓ) _ := inf_le_left.trans far_plane.ge
  have f' : map (t⁻¹ • ·) l ≤ far (Shift ℓ) _ := (map_mono inf_le_left).trans ((Homeomorph.smul t⁻¹).map_cocompact.trans far_plane.symm).le
  have o' : ∀ᶠ u in map (t⁻¹ • ·) l, On R (A (t • u)) ∧ rk (A (t • u)) = a := by simpa only [eventually_map, smul_inv_smul]
  have x : ∃ᶠ u in l, u ∈ X := Eventually.frequently (mem_inf_of_right (mem_principal_self _))
  refine cauchy_map_iff_exists_tendsto.1 (Metric.cauchy_iff.2 ⟨inferInstance, fun ε p => ?_⟩)
  have d : 0 < ε / 50 := by positivity
  obtain ⟨α, w, z, i⟩ := i.interpolates f o d
  obtain ⟨α', w', z', i'⟩ := i'.interpolates f' o' d
  obtain ⟨T, mem, T', mem', e, e', r, r', dd, s⟩ := line.exists_semicontinuous z z' c
  obtain ⟨S, i⟩ := i _ (sub T mem) e r.symm
  obtain ⟨S', i'⟩ := i' _ (sub T' mem') e' r'.symm
  have s : (T.map j).Semicontinuous (T'.map j) α α' second second := fun I _ => by
    have (q : I → _) : (T.map j).pairKernel (T'.map j) α α' q = j (T.pairKernel T' α α' q) := by simp [Frame.pairKernel]
    simpa only [this, j.rk_eq] using s α α' I
  obtain ⟨v, b⟩ := (i.constant (𝓕 := map (fun u => (u, t⁻¹ • u)) l) i' d dd c r.symm r'.symm (o.mono fun _ => And.left) (o'.mono fun _ => And.left) s
    (tendsto_id.prodMk tendsto_map) (by simp [d.le]) ((x.filter_mono f).mono fun u mu =>
      Frequently.filter_mono (f := map (t⁻¹ • ·) l) (x.mono fun v mv => h.neBot_diagonal_of_mixes op mu mv) f')).exists
  exact ⟨Metric.closedBall (A (t • v)) _, b, fun Y y Z z => by linarith [dist_triangle_right Y Z (A (t • v)), y.out, z.out]⟩

end Maass.Line
