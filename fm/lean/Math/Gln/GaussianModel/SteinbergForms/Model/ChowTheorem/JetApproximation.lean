import Gln.GaussianModel.SteinbergForms.FactorTheorem.UniformGeneration
import Gln.GaussianModel.SteinbergForms.Model.ChowTheorem.Defs
import Gln.GaussianModel.SteinbergForms.Variety.Stars
import Gln.GaussianModel.SteinbergForms.Frames.Shadows.Plateau

noncomputable section

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory

variable {Ω : Lin} [Tensor Ω] {G : DimGroup} {V : Set G} {w θ ε : ℝ}

theorem Sections.map_iff {Ω' : Lin} [Tensor Ω'] {N : SubField Ω} (σ : PartialFieldEmb N Ω') {K : Cell G → Ω.Sub Unit} {Y B} (k : ∀ ψ, N (K ψ)) (y : N Y) (b : N B) :
    Sections (fun ψ => σ (K ψ)) V w θ ε (σ Y) (σ B) ↔ Sections K V w θ ε Y B := by
  have e (ψ) : exc (σ Y) (σ (K ψ) ⊔ σ B) = exc Y (K ψ ⊔ B) := by rw [← σ.map_sup (k ψ) b, σ.exc_apply_apply y (N.sup (k ψ) b)]
  exact ⟨fun h => ⟨by simpa only [σ.rk_eq y, σ.rk_eq b] using h.1, fun s l p => e _ ▸ h.2 s l p⟩,
    fun h => ⟨by simpa only [σ.rk_eq y, σ.rk_eq b] using h.1, fun s l p => (e _).trans_le (h.2 s l p)⟩⟩

namespace Model

theorem dist_inter_le {R S : Set Site} {N : ℕ} {g : Fin N → Equiv.Perm Site} (c : Copies S R g) {K B : Ω.Sub Unit} (k : On R K) (b : On S B) (Y) :
    dist B (inter fun i => perm (g i) (Y ⊔ K)) ≤ rk K ^ N + N * (2 * exc Y (K ⊔ B) + (1 - rk K) * rk B - exc Y K) := by
  have o (s : Finset (Fin N)) : On Sᶜ (s.inf fun i => perm (g i) K) := Class.finsetInf _ fun i _ => On.mono (On.image k _) (c.shared i).subset_compl_left
  have e : (inter fun i => perm (g i) (K ⊔ B)) = (Finset.univ.inf fun i => perm (g i) K) ⊔ B := by
    rw [inter_eq_inf]
    induction (Finset.univ : Finset (Fin N)) using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih =>
      rw [Finset.inf_cons, Finset.inf_cons, ih, Hom.map_sup, On.fixed b (c.fix i)]
      simpa only [Finset.inf_singleton, pow_unit] using
        (inf_sup_pow (On.indep (o {i}) b disjoint_compl_left) (On.indep (o s) b disjoint_compl_left)).symm
  refine (dist_triangle _ (inter fun i => perm (g i) (K ⊔ B)) _).trans (add_le_add ?_ ((dist_inter ..).trans_eq ?_))
  · rw [e, dist_eq_excess_add_excess, excess_eq_zero₂.2 le_sup_right, zero_add, exc, sup_right_idem, ← exc]
    exact (excess_le_rk₂ ..).trans_eq ((rk_finsetInf_indep ((c.indep k k).set_pairwise _)).trans (by simp))
  simp only [Emb.dist_eq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [dist_eq_excess_add_excess, show exc (K ⊔ B) (Y ⊔ K) = exc (Y ⊔ K) (K ⊔ B) + rk (K ⊔ B) - rk (Y ⊔ K) by linarith [excess_swap₂ (K ⊔ B) (Y ⊔ K)]]
  have r := rk_sup_add_inf K B
  rw [(On.indep k b c.disjoint.symm).rk_inf] at r
  simp only [exc, sup_assoc, sup_left_idem]
  congr 1; linarith

theorem plateau_half : ∀ᶠ f in SteinbergRankThree.plateau G 1, volume.real (tsupport (f : Profile G)) ≤ 2 * (Cell.cube f).area := by
  filter_upwards [(tendsto_comap.mono_left inf_le_right : Tendsto _ (SteinbergRankThree.plateau G 1) _).eventually (lt_mem_nhds one_half_lt_one)] with f l
  have m : MeasurableSet {g | f g = 1} := (isClosed_eq f.continuous continuous_const).measurableSet
  have : volume.real {g | f g = 1} ≤ (Cell.cube f).area := by
    rw [Cell.area_cube, ← integral_indicator_one m]
    exact integral_mono_of_nonneg (.of_forall (Set.indicator_nonneg (by simp))) ((f.continuous.pow _).integrable_of_hasCompactSupport
      (f.hasCompactSupport.comp_left (g := (· ^ (2 * G.m))) (by simp [G.m_pos.ne'])))
        (.of_forall (Set.indicator_le' (fun u (e : f u = 1) => by simp [e]) fun _ _ => by simp))
  obtain z | p := (measureReal_nonneg (μ := volume) (s := tsupport f)).eq_or_lt
  · simp [← z]
  · rw [lt_div_iff₀ p] at l; linarith

theorem tendsto_cube : Tendsto (fun p : ℝ × Profile G => p.1 • Cell.cube p.2) (𝓝[>] 0 ×ˢ SteinbergRankThree.plateau G 1) G.thin := by
  have e : ∀ᶠ p : ℝ × Profile G in 𝓝[>] 0 ×ˢ SteinbergRankThree.plateau G 1, 0 < p.1 ∧ (p.1 • Cell.cube p.2).peak = fun _ => p.1 :=
    (eventually_mem_nhdsWithin.prod_mk (eventually_map.1 (plateau_peak (G := G) Width.pos_one))).mono fun p h =>
      ⟨h.1, by rw [Cell.one_scale] at h; ext; simp [h.2, h.1.out.le]⟩
  refine tendsto_inf.2 ⟨tendsto_inf.2 ⟨tendsto_comap_iff.2 (tendsto_smallSets_iff.2 fun V m => ?_), tendsto_comap_iff.2 ?_⟩,
    tendsto_principal.2 (e.mono fun p h => Cell.peak_pos.1 (h.2 ▸ fun _ => h.1))⟩
  · exact ((SteinbergRankThree.plateau_support m).prod_inr _).mono fun p => ((Cell.supp_smul_subset ..).trans (Cell.supp_cube_subset _)).trans
  · exact (tendsto_pi_nhds.2 fun _ => tendsto_fst.mono_right nhdsWithin_le_nhds).congr' (e.mono fun _ h => h.2.symm)

theorem exists_relation {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {k : SubField Ω} {C : Ω.Sub κ} (c : k C) (f : GaussianFoundations.Mat ι κ) (d : GaussianFoundations.Mat μ κ) :
    ∃ R, k R ∧ ∀ X : Ω.Sub ι, R.relImage X = (C ⊔ X.map f).comap d := by
  refine ⟨C.comap (d.comp .snd - f.comp .fst), Class.comap _ c, fun X => ?_⟩
  ext x
  simp only [mem_relImage, Lin.Sub.mem_comap, Lin.Sub.mem_sup, Lin.Sub.mem_map]
  exact ⟨fun ⟨y, a, b⟩ => ⟨_, b, _, ⟨y, a, rfl⟩, by simp⟩, fun ⟨z, b, _, ⟨y, a, r⟩, e⟩ => ⟨y, a, by simpa [Lin.Sub.Rel, ← e, r]⟩⟩

theorem copies_bound {a : ℝ} (p : 0 < a) (l : 0 ≤ 1 - a) (e : 0 < ε) (small : ε ≤ 1) : (1 - a) ^ ⌈(a * ε)⁻¹⌉₊ + ⌈(a * ε)⁻¹⌉₊ * (6 * ε ^ 2 * a) ≤ 13 * ε := by
  have : (1 - a) ^ ⌈(a * ε)⁻¹⌉₊ ≤ ε := by
    refine (pow_le_pow_left₀ l (Real.one_sub_le_exp_neg a) _).trans ?_
    rw [← Real.exp_nat_mul, mul_neg, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) e]
    grw [← Real.add_one_le_exp, ← Nat.le_ceil]; field_simp; linarith
  grw [this, Nat.ceil_lt_add_one (by positivity)]; field_simp; nlinarith

theorem exists_square {p : ℝ → Prop} (h : ∀ᶠ δ in 𝓝[>] 0, p δ) (e : 0 < ε) : ∃ δ > 0, δ ≤ 1 ∧ 13 * δ ≤ ε ∧ p (δ ^ 2) := by
  obtain ⟨r, q, h⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 h
  obtain ⟨δ, d, l⟩ := exists_between (show 0 < min r (min 1 (ε / 13)) by positivity)
  simp only [lt_min_iff] at l
  exact ⟨δ, d, l.2.1.le, by linarith, h ⟨by positivity, by nlinarith⟩⟩

end Model

namespace Variety.Var
variable [Complete Ω] [IsRich Ω] {P : Type} [MulAction G P] {S : Variety Ω G P} (v : S.Var)
  (top : ∀ w : Width, w.Pos → ∃ T ∈ v.frames, T.width = w ∧ T.space = ⊤)
include top

theorem exists_filling {J : Type} {α : J → Cell G} (thin : ∃ᶠ β in G.thin, β ∈ Set.range α) {w : Width} (p : w.Pos) (e : 0 < ε) :
    ∃ s : Finset J, ∀ t : Width, t.Pos → ∀ T ∈ v.frames, T.width = t * w → T.space = ⊤ → ∀ Y, v.const Y →
      ∃ j ∈ s, (rk Y - ε) * ((α j).area / G.vol w) ≤ exc Y (T.K v.pt (t • α j)) := by
  by_contra! h
  choose t pos T mem width space Y const h using h
  obtain ⟨R, c, room⟩ := Twin.exists_room Set.countable_empty
  choose A a o using fun s => exists_on (Y s)
  choose g _ into using fun s => room _ ((T s).countable.union (a s))
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset J))
  obtain ⟨Λ⟩ := Twin.nonempty_limit v 𝒰 top pos
  obtain ⟨U, lim, rfl, -⟩ := Frame.exists_isLim (𝒰 := 𝒰) (T := fun s => (T s).move (g s)) p width c
    (fun s => (Set.image_mono Set.subset_union_left).trans (into s)) one_pos (.of_forall fun s => by simp [space])
  have : HasLim fun s => perm (g s) (Y s) := .of_on c fun s => On.mono (On.image (o s) _) ((Set.image_mono Set.subset_union_right).trans (into s))
  have m := Λ.frames.2 ⟨_, fun s => v.move_mem (mem s) _, lim⟩
  obtain ⟨_, ⟨j, rfl⟩, z, fits, l⟩ := (thin.and_eventually (Cell.thin_ne_zero.and ((Λ.variety.thin_fits (Λ.var.subset m)).and
    (Λ.var.le_hull_pad m (mul_pos (half_pos e) (G.vol_pos p)))))).exists
  have full : U.space = ⊤ := by simp [lim.space, space, Lax.map_top]
  have : HasLim fun s => perm (g s) ((T s).K v.pt (t s • α j)) := .of_on U.countable fun s => On.mono (((T s).move (g s)).on_K ..) (lim.sites s)
  have bad := le_of_tendsto_of_tendsto (tendsto_exc_ultralimit 𝒰 (fun s => perm (g s) (Y s)) fun s => perm (g s) ((T s).K v.pt (t s • α j)))
    (((tendsto_rk_ultralimit 𝒰 fun s => perm (g s) (Y s)).sub_const ε).mul_const ((α j).area / G.vol U.width))
    (Ultrafilter.of_le _ ((eventually_ge_atTop {j}).mono fun s m => by simpa using (h s j (Finset.singleton_subset_iff.1 m)).le))
  have k : Λ.var.const (ulim 𝒰 fun s => perm (g s) (Y s)) := Λ.const.ge (SubField.uprod_ultralimit (.of_forall fun s => v.const.perm_mem _ (const s)))
  rw [show (ulim 𝒰 fun s => perm (g s) ((T s).K v.pt (t s • α j))) = U.K Λ.var.pt (α j) by simp [lim.K, Λ.pt]] at bad
  generalize (ulim 𝒰 fun s => perm (g s) (Y s)) = Z at k bad
  have a := Cell.area_pos.2 z
  have b := G.vol_pos p
  have u : U.unit = (G.vol U.width)⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [full] using U.rk_space.symm)
  rw [pad, Sys.hull_sys, Λ.variety.exc_K fits, u] at l
  grw [rawHull_le (by positivity) k, full, bad] at l
  rw [show exc ⊤ Z = 1 - rk Z by simp [exc]] at l
  field_simp at l; linarith

theorem exists_shape (n : V ∈ 𝓝 1) (p : 0 < w) (q : 0 < θ) (e : 0 < ε) (small : ε ≤ 1) : ∃ (n : ℕ) (ψ : Fin n → Cell G), ∀ t : Width, t.Pos →
    ∀ T ∈ v.frames, T.width = w • t → T.space = ⊤ → ∀ Y, v.const Y → ∀ R : Set Site, R.Countable → Disjoint R T.sites →
      ∃ A, v.field A ∧ v.NearShape (fun _ _ => w) ψ t 0 A ∧ ∀ {Ω' : Lin} [Tensor Ω'] (σ : PartialFieldEmb v.field Ω') (B), On R B →
        Sections (fun ψ => σ (T.K v.pt (t • ψ))) V w θ (ε ^ 2) (σ Y) B → dist B (σ A) ≤ 13 * ε := by
  have pos := Width.pos_const.2 p
  have := SteinbergRankThree.plateau_neBot (G := G) one_pos
  obtain ⟨T₀, m₀, w₀⟩ := S.exists_frame pos
  let J := {p : ℝ × Profile G // p.1 ∈ Set.Ioc 0 θ ∧ tsupport p.2 ⊆ V ∧ (∀ u, p.2 u ≤ 1) ∧ volume.real (tsupport p.2) ≤ 2 * (Cell.cube p.2).area ∧
    p.1 • Cell.cube p.2 ≠ 0 ∧ S.Fits T₀ (p.1 • Cell.cube p.2)}
  let α (j : J) := j.1.1 • Cell.cube j.1.2
  obtain ⟨s, fill⟩ := v.exists_filling top (α := α) (Model.tendsto_cube.frequently <| Eventually.frequently <| by
    filter_upwards [tendsto_fst (Ioc_mem_nhdsGT q), (SteinbergRankThree.plateau_support n).prod_inr _, SteinbergRankThree.plateau_bounds.prod_inr _, Model.plateau_half.prod_inr _,
      Model.tendsto_cube.eventually (Cell.thin_ne_zero.and (S.thin_fits m₀))] with p a b c d e using ⟨⟨p, a, b, c.2, d, e⟩, rfl⟩) pos (pow_pos e 2)
  let a (j : J) := (α j).area / w ^ (2 * G.m)
  obtain ⟨n, ⟨k⟩⟩ := Finite.exists_equiv_fin (Σ j : s, Fin ⌈(a j * ε)⁻¹⌉₊)
  refine ⟨n, fun i => α (k.symm i).1, fun t r T m width space Y const R c d => ?_⟩
  replace width : T.width = t * fun _ => w := width.trans (funext fun _ => mul_comm ..)
  have fits (j : J) : S.Fits T (t • α j) := ⟨v.subset m, (Cell.supp_scale_subset ..).trans j.2.2.2.2.2.2.small, by
    rw [Cell.peak_scale r, width, ← mul_smul_comm, ← w₀]; exact mul_le_mul_of_nonneg_left j.2.2.2.2.2.2.wide r.le⟩
  obtain ⟨j, mem, fill⟩ := fill t r T m width space Y const
  obtain ⟨g, copies, -⟩ := exists_copies (Fin n) c T.countable c d
  let f (i : Fin ⌈(a j * ε)⁻¹⌉₊) := k ⟨⟨j, mem⟩, i⟩
  have inj : f.Injective := k.injective.comp sigma_mk_injective
  have field := v.field.sup (v.const_le const) (v.field_K m (t • α j))
  refine ⟨inter fun i => perm (g (f i)) (Y ⊔ T.K v.pt (t • α j)), Class.inter _ fun _ => v.field.perm_mem _ field, ?_, fun σ B o h => ?_⟩
  · obtain ⟨R, c, e⟩ := Model.exists_relation (k := v.const) (Class.pi _ fun i => v.const.perm_mem (g (f i)) const) (.pull (Prod.map f id)) (.pull Prod.snd)
    refine ⟨fun i => T.move (g i), R, fun i => ⟨v.move_mem m _, ⟨S.move_mem (v.subset m) _, (fits _).small, (fits _).wide⟩, width⟩, c, dist_le_zero.2 ?_⟩
    rw [e, Frame.block, Twin.map_pi_of_injective inj, inter_eq_comap]; simp [f, pi_sup]
  rw [σ.map_inter fun _ => v.field.perm_mem _ field]
  simp only [σ.map_perm _ field, σ.map_sup (v.const_le const) (v.field_K m _)]
  refine (Model.dist_inter_le (copies.comp inj) (σ.on (v.field_K m _) (T.on_K ..)) o _).trans ?_
  have a0 : 0 < a j := div_pos (Cell.area_pos.2 j.2.2.2.2.2.1) (by positivity)
  have rank : rk (T.K v.pt (t • α j)) = 1 - a j := by
    have u : T.unit * G.vol t = (w ^ (2 * G.m))⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [space, width, G.vol_mul, mul_assoc] using T.rk_space.symm)
    have := S.rk_sub_rk_K (fits j) v.pt
    rw [Cell.area_scale r, ← mul_assoc, u, space, inv_mul_eq_div] at this
    simp [a, ← this]
  have jets : exc (σ Y) (σ (T.K v.pt (t • α j)) ⊔ B) ≤ 2 * ε ^ 2 * a j := by
    grw [h.jets j.2.2.1 j.2.2.2.1 j.2.1, j.2.2.2.2.1]
    · apply le_of_eq; simp only [a, α, Cell.area_smul, max_eq_left j.2.1.1.le, div_pow]; ring
    · have := j.2.1.1; positivity
  rw [G.vol_const] at fill
  have fill : (rk B - 2 * ε ^ 2) * a j ≤ exc Y (T.K v.pt (t • α j)) :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith [h.share, σ.rk_eq (v.const_le const)]) a0.le) fill
  have a1 : 0 ≤ 1 - a j := rank ▸ rk_nonneg _
  rw [σ.rk_eq (v.field_K m _), σ.exc_apply_apply (v.const_le const) (v.field_K m _), rank]
  grw [jets, ← fill]
  exact le_of_eq_of_le (by ring) (Model.copies_bound a0 a1 e small)

variable {v} in
theorem AreCoordinates.shape {I : Type} {B : I → Width → Ω.Sub Unit} (h : v.AreCoordinates B) (i) (e : 0 < ε) :
    ∃ (n : ℕ) (w : Fin n → Width) (ψ : _), ∀ t : Width, t.Pos → v.NearShape w ψ t ε (B i t) := by
  obtain ⟨C, k⟩ := h.sections
  obtain ⟨δ, d, one, l, k⟩ := Model.exists_square k e
  obtain ⟨V, m, w, p, k⟩ := k i
  obtain ⟨n, ψ, shape⟩ := v.exists_shape top m (lt_of_lt_of_le (by positivity) p.1) (θ := (δ ^ 2) ^ C) (by positivity) d one
  refine ⟨n, fun _ _ => w, ψ, fun t q => ?_⟩
  obtain ⟨T, m, width, space, o, Y, const, s⟩ := k t q
  obtain ⟨R, sub, c, o⟩ := On.exists_countable o
  obtain ⟨A, -, ⟨U, X, a, b, z⟩, near⟩ := shape t q T m width space Y const R c (Set.subset_compl_iff_disjoint_right.1 sub)
  exact ⟨U, X, a, b, dist_le_zero.1 z ▸ (near (.refl _) _ o s).trans l⟩

theorem exists_function {Ω' : Lin} [Tensor Ω'] {I : Type} [Nonempty I] (σ : I → PartialFieldEmb v.field Ω') {b : I → Ω'.Sub Unit} {R : Set Site} (c : R.Countable)
    (o : ∀ i, On R (b i)) (h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∃ V ∈ 𝓝 (1 : G), ∃ w > 0, ∃ θ > 0, ∃ t : Width, t.Pos ∧ ∃ T ∈ v.frames, T.width = w • t ∧ T.space = ⊤ ∧
      Disjoint R T.sites ∧ ∃ Y, v.const Y ∧ ∀ i, Sections (fun ψ => σ i (T.K v.pt (t • ψ))) V w θ ε (σ i Y) (b i)) : ∃ B, v.field B ∧ ∀ i, σ i B = b i := by
  have (n : ℕ) : ∃ A, v.field A ∧ ∀ i, dist (b i) (σ i A) ≤ 1 / (n + 1) := by
    obtain ⟨δ, d, one, l, V, m, w, p, θ, q, t, r, T, mem, width, space, off, Y, const, k⟩ := Model.exists_square h (Nat.one_div_pos_of_nat (n := n))
    obtain ⟨n, ψ, shape⟩ := v.exists_shape top m p q d one
    exact (shape t r T mem width space Y const R c off).imp fun A a => ⟨a.1, fun i => (a.2.2 _ _ (o i) (k i)).trans l⟩
  choose A a l using this
  have t (i) : Tendsto (fun n => σ i (A n)) atTop (𝓝 (b i)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_comm ..).trans_le (l n i)) tendsto_one_div_add_atTop_nhds_zero_nat)
  obtain ⟨i⟩ := ‹Nonempty I›
  obtain ⟨B, m, e⟩ := ((σ i).range.closed Unit).mem_of_tendsto (t i) (.of_forall fun n => (σ i).range_self (a n))
  have u := t i
  simp only [← e, tendsto_iff_dist_tendsto_zero (a := σ i B), (σ i).dist_eq (a _) m] at u
  exact ⟨B, m, fun i => tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 (by simpa only [(σ i).dist_eq (a _) m] using u)) (t i)⟩

end Variety.Var
end SteinbergForms
