import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.VarietyAxioms
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.Jets

noncomputable section

namespace SteinbergForms.Cover
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hall RankTwoForms Filter Topology Filling Lin.Sub Lengths HodgeMetricFramesVote
open SteinbergRankThree (Bop)
open Filling.Divisor (poles)
open Lin.Map (mem_image mem_preimage image_le_iff)

variable {K : Lin} [Tensor K] {P ι κ μ m : Type} [Fintype ι] [Finite κ] [Fintype μ] [Finite m] {G : DimGroup} [MulAction G P] {N : Frame K G P} {α : Cell G} {c ε : ℝ}

namespace Lengths

theorem eventually_thin_mul_area_lt_excess [Complete K] [IsRich K] {S : Variety K G P} {X} (mem : N ∈ S.frames) (l : X ≤ N.space) (lt : c * rk N.space < rk X) :
    ∀ᶠ α : Cell G in G.thin, ∀ᶠ x in S.generic, c * (N.unit * α.area) < exc X (N.K x α) := by
  obtain ⟨Ω, _, _, _, _, _, S', e, v, const, fr, -⟩ := S.exists_var
  have k : v.const (e.emb X) := const ▸ ⟨X, trivial, rfl⟩
  have m : e.frame N ∈ v.frames := fr ▸ e.mem mem
  obtain ⟨δ, p, -, small⟩ := exists_small (fun δ => (c + δ) * (N.unit * (G.vol N.width + δ))) (by simpa [N.rk_space] using lt)
  filter_upwards [Twigs.bounds_bot v m p (lt_add_of_pos_right _ p), Cell.thin_ne_zero] with α b z
  refine (((v.tendsto_excess₂ (v.values_const k) (v.values_K m α)).comp e.tendsto_generic).congr fun x => by simp [e.K_eq mem]).eventually_const_lt (lt_of_not_ge fun le => ?_)
  replace b := b _ k (by simpa [e.space_eq mem])
  have := G.vol_pos N.width_pos; have := Cell.area_pos.2 z
  grw [e.width_eq mem, e.unit_eq mem, le, excess_bot₂, e.emb.rk_eq] at b
  exact (small.trans_le b).ne (by field_simp)

variable (m) in
def along (R : K.Sub (κ ⊕ ι)) : K.Sub (κ × m ⊕ ι × m) := (R.left m).reindex (Equiv.sumProdDistrib ..)

theorem relImage_along (R : K.Sub (κ ⊕ ι)) (C) :
    (along m R).relImage C = ((Lin.Map.ofMat .snd).left m).image (C.comap (.pull fun p => (.inl p.1, p.2)) ⊓ R.left m) := by
  ext y; simp only [relImage, Lin.Sub.mem_map, mem_image]
  refine ((Equiv.sumProdDistrib ..).symm.arrowCongr (.refl _)).exists_congr fun x => ?_
  simp [along]

theorem relImage_along_le {R : K.Sub (κ ⊕ ι)} {A} {Z : K.Sub m} {U} (r : On Uᶜ R) (a : On Uᶜ A) (z : On U Z) :
    (along m R).relImage (A.left m ⊔ Z.right κ) ≤ (R.relImage A).left m ⊔ Z.right ι := by
  have i {X : K.Sub (κ ⊕ ι)} (o : On Uᶜ X) := (On.indep_compl z o).symm
  have e := layer_tens_inf (X := A.comap .fst) .top_right (i (Class.comap _ a)) .top_right (i r) le_top
  simp only [show ∀ X : K.Sub (κ ⊕ ι), X.tens ⊤ = X.left m by intro; ext; simp] at e
  rw [relImage_along]
  refine (Lin.Map.image_mono _ (e.ge.trans' (inf_le_inf (fun x h => ?_) le_sup_right))).trans ?_
  · obtain ⟨u, a, v, b, e⟩ := Lin.Sub.mem_sup.1 (Lin.Sub.mem_comap.1 h)
    refine Lin.Sub.mem_sup.2 ⟨fun p => p.1.elim (fun k => v (k, p.2)) 0, by simpa using b, fun p => p.1.elim (fun k => u (k, p.2)) fun _ => x p, by simpa using a, ?_⟩
    simpa [funext_iff, add_comm] using e
  rw [Lin.Map.image_sup, Lin.Map.image_left, Lin.Map.image_ofMat, sup_comm]
  exact sup_le_sup le_rfl (image_le_iff.2 fun x h => by simp_all)

end Lengths

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] [ValuedField K] {Y : Fibre n K} {V : Variety K G P} {pt : Y.Pt → P} {D E : Filling.Divisor n} {a : ι → Y.Pt → Bop K}

theorem Lengths.Reads.le_along {A X} (r : Reads Y A X) {R : K.Sub (κ ⊕ ι)} (o : On Y.sitesᶜ R) (E) :
    (R.relImage X).tens (Y.gauss.jets E) ≤ (along _ R).relImage (X.tens (Y.gauss.jets E)) := by
  rw [relImage_along, Lin.Sub.relImage, ← ((r.comap .fst).inf (.const o)).map_jets]
  generalize Y.gauss.jets E = J
  exact Lin.Map.image_mono _ fun x h => by simp_all

theorem Lengths.Reads.pi {A : κ → _} {X : κ → K.Sub ι} (h : ∀ k, Reads Y (A k) (X k)) : Reads Y (fun y => .pi (A · y)) (.pi X) := .finsetInf (fun k => (h k).comap _) _

theorem Lengths.value_row {f : ι → Bop K} (m : ∀ i, a i ∈ all Y Y.sites) (o : ∀ i, (f i).On Y.sitesᶜ) :
    Y.gauss.value (∑ i, (fun _ => f i) * a i) = ∑ i, f i * Y.gauss.value (a i) := by
  have e (ρ : FilledFibreForms.Rep Y.toFrames) (a : ι → _) : ρ.φ (∑ i, Y.constOff (f i) (o i) * a i) = ∑ i, f i * ρ.φ (a i) := by simp [ρ.const]
  exact (congrArg Y.gauss.value (AddSubmonoidClass.coe_finsetSum (fun i => Y.constOff (f i) (o i) * ⟨_, m i⟩) _)).symm.trans (e (.jets Y.gauss 0) fun i => ⟨_, m i⟩)

def rowOf (f : ι → Bop K) : K.Map ι Unit := ev (.of fun _ i (_ : Unit) => f i) ()

@[simp] theorem rowOf_apply (f : ι → Bop K) (x) : rowOf f x = ∑ i, Bop.val (f i) fun _ => x i := by
  ext; simp [rowOf]

namespace Framed

variable (F : Framed Y V pt)

theorem eventually_reflect (f : F.Fits D α) (f' : F.Fits E α) (s : F.Fits D α.star) (s' : F.Fits E α.star) (l : D ≤ E) (pos : 0 < ε) :
    ∀ᶠ x in V.generic, exc (Y.frame D ⊓ (Y.act D E 1).preimage (F.Z E x α)) (F.Z D x α) ≤ ε := by
  obtain ⟨p, R, k, -⟩ := F.exists_inj f'.ample
  have q := mul_pos pos p.pos
  obtain ⟨C, h⟩ := V.full.rk_diagonals_inf (ι := Unit) fun _ => (k.fits f').toWide
  obtain ⟨N, fit, wide, d⟩ := V.exists_fits_off R.countable s.small (C / (ε * rk p.Q / 2))
  have alg := F.algebraic fit.mem
  replace fit : V.full.Fits N _ := fits_full fit
  have one : Y.Acts D E 1 := .one l
  have oa : On Y.sites (Y.act D E 1).graph := by simpa using one.on (S := ∅) fun _ => by simpa [Bop.On] using! Class.HasMap.one
  have oX := Class.HasMap.image oa (Y.on_frame D)
  have oP := p.on_app (U := ∅) (On.inl oX)
  have d' := k.sites ▸ d
  have dY : Disjoint Y.sites N.sites := by venn d'
  have oN := On.compl N.on_space dY
  have r {Z} (le : Z ≤ Y.frame E) (o : On (Y.sites ∪ N.sites) Z) :
      rk ((Lin.Sub.pi fun _ : Unit => p.app Z) ⊓ .pi fun _ => p.app ((Y.act D E 1).image (Y.frame D))) = rk (Y.frame D ⊓ (Y.act D E 1).preimage Z) * rk p.Q := by
    rw [← Y.gauss.rk_image_one l inf_le_left, Lin.Map.image_inf_preimage, ← p.rk_app (inf_le_of_right_le le) (On.compl (Class.inf _ (On.inl oX) o) (p.disjoint.symm.union_right (by venn d'))), p.app_inf (one.image_le _) le]
    refine .trans ?_ ((rk_pi fun _ : Unit => _).trans (Fintype.sum_unique _))
    congr 1; ext; simp [forall_and, and_comm]
  replace h := (h N fit.mem (fun _ => d) (.pi fun _ => p.app ((Y.act D E 1).image (Y.frame D))) (Class.pi _ fun _ => On.mono oP (by venn d'))).2
  have lo := (F.excess_mixed_mem_volume_interval alg dY s fit).1
  have := F.degree_pos; have := N.unit_pos; have := α.area_nonneg
  grw [Cell.area_star, ← G.vol_mono (N.width_pos · |>.le) (le_sub_iff_add_le'.2 (add_le_add s.wide le_rfl)), excess_of_ge₂ (alg.mixed_le dY ..),
    rk_inf_pow (On.indep_compl (Y.on_frame D) oN)] at lo
  replace lo : rk (mixed Y pt D N α.star) / rk N.space ≤ rk (Y.frame D) - F.degree * α.area := by rw [div_le_iff₀ N.rk_pos]; rw [N.rk_space] at *; linarith
  have := p.pos
  grw [Frame.diagonals, ← Frame.D_star, k.diagonal alg d.symm s' fit, r (Z := mixed Y pt E N α.star) inf_le_left (alg.on_mixed dY ..), (alg.reads dY _).preimage_sections l, mul_div_right_comm, lo,
    (div_le_comm₀ N.width_pos.least (half_pos q)).2 wide] at h
  filter_upwards [((V.full.tendsto_rk_inf (ι := Unit) (fun _ => (k.fits f').toWide) _).comp (Variety.Ext.ofFull V).tendsto_generic).eventually_le_const
    (sub_lt_iff_lt_add.1 (h.trans_lt (half_lt_self q)))] with x (h : rk ((Lin.Sub.pi fun _ : Unit => R.K x α) ⊓ _) ≤ _)
  rw [k.K, r (F.le ..) (On.inl (F.on ..)), ← add_mul, mul_le_mul_iff_left₀ p.pos, ← F.excess_frame_Z_eq_degree_mul_area f x, excess_of_ge₂ (F.le ..)] at h
  rw [excess_of_ge₂ (le_inf (F.le ..) (image_le_iff.1 (F.stable one f.ample f'.ample x α)))]; linarith

theorem excess_diagonal_jets_le (f : F.Fits E α) (f' : V.Fits N α) (d : Disjoint Y.sites N.sites) :
    exc ((value Y fun y => N.K (pt y) α).pow _ ⊓ Y.gauss.jets E) ((Y.gauss.jet E E).image (mixed Y pt E N α)) ≤
      F.degree * (G.vol (F.width (Divisor.deg E) + (N.width + V.bound • α.peak)) - G.vol (F.width (Divisor.deg E))) * (N.unit * α.area) := by
  have alg := F.algebraic f'.mem
  have r := alg.reads d α
  have hi := (F.excess_mixed_mem_volume_interval alg d f (fits_full f')).2
  have e (B : K.Sub Unit) (J : K.Sub (Fin (Y.dim E))) : rk (B.pow _ ⊓ J) = rk (B.tens J) := by
    rw [← rk_reindex (Equiv.punitProd _) (B.tens J)]; congr 1; ext; simp
  have i := (Y.gauss.jet E E).rk_exact (mixed Y pt E N α)
  rw [bot_unique (a := mixed Y pt E N α ⊓ _) ((inf_le_inf_right _ inf_le_left).trans (Y.gauss.frame_inf_ker E).le), rk_bot] at i
  rw [excess_of_ge₂ (alg.mixed_le d ..), rk_inf_pow (On.indep (Y.on_frame E) N.on_space d), N.rk_space, F.rk_frame f.ample, add_assoc] at hi
  rw [excess_of_ge₂ (le_inf (image_le_iff.2 (inf_le_of_right_le (iInf_le _ E))) (Lin.Map.image_mono _ le_top)), e, r.rk_jets, r.rk_eq, F.rk_frame f.ample]
  simp only [V.rk_K f', Weight.const, Weight.IsMean.mass_eq]; linarith

theorem eventually_thin_excess_frame_sup_le (h : D.Ample) {X} (l : X ≤ Y.frame D) (lt : exc (Y.frame D) X < c * rk (Y.frame D)) :
    ∀ᶠ α : Cell G in G.thin, ∀ᶠ x in V.generic, exc (Y.frame D) (X ⊔ F.Z D x α) ≤ c * (F.degree * α.area) := by
  obtain ⟨U, u, o⟩ := exists_on X
  obtain ⟨p, R, k, d⟩ := F.exists_off h u
  have oD := Y.on_frame D
  filter_upwards [F.thin_fits h, eventually_thin_mul_area_lt_excess (c := 1 - c) k.mem ((p.mono l).trans k.space.ge) (by
    rw [excess_of_ge₂ l] at lt
    rw [k.space, p.rk_app l (by sites), p.rk_app le_rfl (by sites), ← mul_assoc, mul_lt_mul_iff_left₀ p.pos]; linarith)] with α f e
  filter_upwards [(Variety.Ext.ofFull V).tendsto_generic.eventually e] with x (e : _ < exc _ (R.K x α))
  rw [k.K, p.excess_app l (F.le ..) (by sites) (On.compl (F.on ..) p.disjoint.symm), k.unit, mul_right_comm, ← mul_assoc, mul_lt_mul_iff_left₀ p.pos, exc] at e
  linarith [F.excess_frame_Z_eq_degree_mul_area f x, excess_of_ge₂ (F.le D x α), excess_of_ge₂ (sup_le l (F.le D x α))]

theorem excess_le_excess_jet_pow_add (h : E.Ample) (x) {B X} (o : On Y.sitesᶜ B) (l : X ≤ Y.frame E) :
    exc X (F.Z E x α) ≤ exc ((Y.gauss.jet E E).image X) (Lin.Sub.pow _ B ⊔ (Y.gauss.jet E E).image (F.Z E x α)) + rk B * (F.degree * α.area) := by
  have j := Y.gauss.on_jet E E
  have z := Class.HasMap.image j (F.on E x α)
  have k := Twigs.excess_preimage₃ (f := Y.gauss.jet E E) X (B.pow _ ⊔ (Y.gauss.jet E E).image (F.Z E x α))
  have e : Y.frame E ⊓ (Y.gauss.jet E E).preimage ((Y.gauss.jet E E).image (F.Z E x α)) = F.Z E x α := by
    rw [Lin.Map.preimage_image, inf_comm, sup_inf_assoc_of_le _ (F.le ..), inf_comm, Y.gauss.frame_inf_ker, sup_bot_eq]
  rw [← k, sup_comm, Twigs.preimage_sup_pow (On.indep_compl j o) (On.indep_compl z o)]
  refine (excess_triangle₄ _ (Y.frame E ⊓ B.pow _ ⊔ F.Z E x α) _).trans (add_le_add (excess_le_of_inf ?_) ?_)
  · rw [inf_sup_assoc_of_le _ (F.le ..), sup_comm (B.pow _)]
    refine le_inf (inf_le_of_left_le l) ((inf_le_inf_right _ (le_sup_of_le_left (b := B.pow _) l)).trans_eq ?_)
    rw [← inf_sup_pow (On.indep_compl (Y.on_frame E) o) (On.indep_compl (Class.HasMap.preimage j z) o), e]
  have := rk_nonneg B
  grw [excess_sup_le₂, excess_self₃, ← Twigs.excess_inf_eq_of_le₂ inf_le_right, excess_inf_pow₃ (On.indep_compl (Y.on_frame E) o) (On.indep_compl (F.on ..) o), F.excess_frame_Z_le_degree_mul_area h]
  linarith

theorem thin_excess_column_le (u : D.Ample) (v : E.Ample) (acts : ∀ i, Y.Acts D E (a i)) {T : μ → Frame K G P} {ψ : μ → Cell G} (fit : ∀ k, V.Fits (T k) (ψ k))
    (d : ∀ k, Disjoint Y.sites (T k).sites) {R : K.Sub (μ × Unit ⊕ ι)} (o : On Y.sitesᶜ R)
    (lt : (Y.gauss.mean fun y => exc (ev (.of fun i (_ : Unit) => a i) y).range (R.relImage (Frame.block T ψ (pt y)))) < c) :
    ∀ᶠ α : Cell G in G.thin, ∀ᶠ x in V.generic, ∀ f : ι → Bop K, (∀ i, (f i).On Y.sitesᶜ) → exc (Y.act D E (∑ i, (fun _ => f i) * a i)).range (F.Z E x α) ≤
      (c + rk ((rowOf f).image (R.relImage (Frame.block T ψ x)))) * (F.degree * α.area) := by
  have alg k := F.algebraic (fit k).mem
  have r := Reads.pi fun k => (alg k).reads (d k) (ψ k)
  have mem i (_ : Unit) : a i ∈ all Y Y.sites := ⟨⟨_, (acts i).1⟩, (acts i).2⟩
  have col : Reads Y (fun y => (ev (.of fun i (_ : Unit) => a i) y).range) (gaussValueMap Y (.of fun i (_ : Unit) => a i)).range := by
    convert Reads.top.image (g := .of fun i (_ : Unit) => a i) mem
  have whole := (Reads.const o).relImage r
  replace lt := (col.excess_eq_gauss_mean whole).trans_lt lt
  have mean E := col.excess_tensor_jets E whole
  generalize exc (gaussValueMap Y (.of fun i (_ : Unit) => a i)).range _ = b at lt mean
  obtain ⟨ε, pos, small⟩ := exists_pos_mul_lt (sub_pos.2 lt) 3
  obtain ⟨H, nn, u', fE, v', wide⟩ : ∃ H, 0 ≤ H ∧ (D + H).Ample ∧ (∀ k, F.Fits (E + H) (ψ k)) ∧ (E + H).Ample ∧
      G.vol (F.width (Divisor.deg (E + H))) * b + ∑ k, (G.vol (F.width (Divisor.deg (E + H)) + ((T k).width + V.bound • (ψ k).peak)) -
        G.vol (F.width (Divisor.deg (E + H)))) * ((T k).unit * (ψ k).area) < (b + ε) * G.vol (F.width (Divisor.deg (D + H))) := by
    have p : (F.width 1).Pos := by simpa using F.width_pos (D := poles n 1) (by simp [Divisor.Ample])
    have t w : Tendsto (fun t : ℝ => G.vol (fun _ => t⁻¹) * G.vol (w + t • F.width 1)) atTop (𝓝 (G.vol (F.width 1))) :=
      (((by fun_prop : Continuous fun t : ℝ => G.vol (t • w + F.width 1)).tendsto' 0 _ (by simp)).comp tendsto_inv_atTop_zero).congr'
        ((eventually_ne_atTop 0).mono fun t z => (congrArg G.vol (by ext; simp [mul_add, z])).trans (G.vol_mul ..))
    obtain ⟨t, z, big, lt⟩ := ((eventually_gt_atTop 0).and ((eventually_all.2 fun k => eventually_all.2 fun j =>
      (tendsto_id.atTop_mul_const (p j)).eventually_ge_atTop (V.bound * (ψ k).peak j)).and
        ((((t (F.width (Divisor.deg E))).mul_const b).add (tendsto_finsetSum .univ fun k _ => ((t (F.width (Divisor.deg E) + ((T k).width + V.bound • (ψ k).peak))).sub
          (t (F.width (Divisor.deg E)))).mul_const ((T k).unit * (ψ k).area))).eventually_lt ((t (F.width (Divisor.deg D))).mul_const (b + ε))
            (by simpa [G.vol_pos p])))).exists
    have more {D : Filling.Divisor n} (h : D.Ample) : (D + t • poles n 1).Ample := fun k => by simpa using add_pos (h k) z
    refine ⟨_, smul_nonneg z.le (by rw [Divisor.poles_apply]; exact Finset.sum_nonneg fun _ _ => by simp), more u,
      fun k => ⟨more v, (fit k).small, fun j => by simpa using le_add_of_nonneg_of_le (F.width_pos v j).le (big k j)⟩, more v,
      lt_of_mul_lt_mul_left ?_ (G.vol_pos (w := fun _ => t⁻¹) fun _ => inv_pos.2 z).le⟩
    simp only [map_add, map_smul, Divisor.deg_poles, add_right_comm _ (t • F.width 1)]
    simp only [← mul_sub, mul_assoc, ← Finset.mul_sum] at lt; linarith
  have acts' i : Y.Acts (D + H) (E + H) (a i) := ⟨by simpa using (acts i).1, (acts i).2⟩
  have lD : D ≤ D + H := by simpa
  have lE : E ≤ E + H := by simpa
  generalize D + H = D', E + H = E' at *
  let θ := Lin.Map.tuple fun i => (Y.gauss.onJets E' (a i)).comp (Y.gauss.jet D' E')
  let C := Lin.Sub.pi fun p : μ × Unit => (Y.gauss.jet E' E').image (mixed Y pt E' (T p.1) (ψ p.1))
  have κ := F.degree_pos
  have most : exc (Y.frame D') (Y.frame D' ⊓ θ.preimage ((along _ R).relImage C)) < (b + ε) * rk (Y.frame D') := by
    have l : θ.image (Y.frame D') ≤ (gaussValueMap Y (.of fun i (_ : Unit) => a i)).range.tens (Y.gauss.jets E') := image_le_iff.2 fun x _ => mem_preimage.2 <| by
      convert image_jets_le E' (g := .of fun i (_ : Unit) => a i) mem ⊤ (x := θ x) (mem_image.2 ⟨fun p => Y.gauss.jet D' E' x p.2,
        mem_tens.2 ⟨by simp, fun _ => Y.gauss.range_le D' E' (mem_image.2 ⟨x, trivial, rfl⟩)⟩, by simp [θ, gaussValueMap_apply, Reduction.ValuationRanks.Valuations.diag_apply]⟩)
    have e (B : μ → K.Sub Unit) (J : K.Sub (Fin (Y.dim E'))) : (Lin.Sub.pi B).tens J = .pi fun p => (B p.1).pow _ ⊓ J := by
      ext; simp [forall_and, Unique.forall_iff (α := Unit), forall_comm (α := Fin _)]
    grw [excess_inf_le₂, excess_self₃, Twigs.excess_preimage₃, excess_mono₃ l le_rfl, excess_triangle₄ _ ((R.relImage _).tens (Y.gauss.jets E')), mean, excess_mono₃ (r.le_along o E') le_rfl,
      exc_relImage_le₂, excess_self₃, e, excess_pi₂, Finset.sum_le_sum fun (p : μ × Unit) _ => F.excess_diagonal_jets_le (fE p.1) (fit _) (d _), F.rk_frame u', F.rk_frame v']
    simp only [mul_assoc, ← Finset.mul_sum, Fintype.sum_prod_type, Fintype.sum_unique (ι := Unit)]
    linarith [mul_lt_mul_of_pos_left wide κ]
  obtain ⟨δ, q, near⟩ := (Frame.eventually_dist_block_lower T ψ pos).exists_gt
  have fits := (F.thin_fits v).and (F.thin_fits v')
  filter_upwards [F.eventually_thin_excess_frame_sup_le u' inf_le_left most, fits, Cell.tendsto_star_thin.eventually fits, Cell.thin_ne_zero,
    eventually_all.2 fun k => (ψ k).thin_inGraphs q] with α most f s z graphs
  have ν := mul_pos κ (Cell.area_pos.2 z)
  filter_upwards [most, F.eventually_reflect f.1 f.2 s.1 s.2 lE (mul_pos pos ν)] with x most reflect f off
  have j := Y.gauss.on_jet E' E'
  have oZ := Class.HasMap.image j (F.on E' x α)
  have oB : On Y.sitesᶜ (Frame.block T (fun k => (ψ k).lower δ) x) := Class.pi _ fun k => On.compl (Frame.on_K ..) (d k)
  have comb : Y.Acts D E (∑ i, (fun _ => f i) * a i) := ⟨sum_mem fun i _ => by simpa using Y.mul_mem (Y.const_mem (f i)) (acts i).1,
    (Off.subring _).sum_mem fun i _ => Off.mul (fun _ => off i) (acts i).2⟩
  have inside : θ.image (Y.frame D' ⊓ θ.preimage ((along _ R).relImage C) ⊔ F.Z D' x α) ≤
      (R.relImage (Frame.block T (fun k => (ψ k).lower δ) x)).left _ ⊔ ((Y.gauss.jet E' E').image (F.Z E' x α)).right ι := by
    refine image_le_iff.2 (sup_le (inf_le_of_right_le (θ.preimage_mono ((relImage_mono le_rfl fun w h => ?_).trans (relImage_along_le o oB oZ)))) fun w h =>
      mem_preimage.2 (SetLike.le_def.1 le_sup_right (mem_right.2 fun i => mem_image.2 ⟨_, F.stable (acts' i) u' v' x α (mem_image.2 ⟨w, h, rfl⟩),
        congr($(Y.gauss.jet_act E' (acts' i).1 (acts' i).2) w)⟩)))
    have l k : (Y.gauss.jet E' E').image (mixed Y pt E' (T k) (ψ k)) ≤ ((T k).K x ((ψ k).lower δ)).pow _ ⊔ (Y.gauss.jet E' E').image (F.Z E' x α) := by
      grw [F.mixed_le_box (alg k) (d k) (fE k) (fits_full (fit k)) (graphs k) x, inf_le_left, inf_le_right, Lin.Map.image_sup,
        Twigs.image_pow_le (On.indep j (Frame.on_K ..) (d k)), sup_comm]
    choose s ms t mt e using fun p => Lin.Sub.mem_sup.1 (l _ (Lin.Sub.mem_pi.1 h p))
    exact Lin.Sub.mem_sup.2 ⟨fun p => s p.1 p.2, mem_left.2 fun j => Lin.Sub.mem_pi.2 fun k => mem_pow.1 (ms (k, ())) j, fun p => t p.1 p.2, mem_right.2 mt,
      funext fun p => congrFun (e p.1) p.2⟩
  replace inside := (push _ (rowOf f)).image_mono inside
  have left (X : K.Sub ι) : (push (Fin (Y.dim E')) (rowOf f)).image (X.left _) ≤ ((rowOf f).image X).pow _ :=
    image_le_iff.2 fun w h => mem_preimage.2 (mem_pow.2 fun j => mem_image.2 ⟨_, mem_left.1 h j, by rw [push_apply]⟩)
  have right {Z : K.Sub (Fin (Y.dim E'))} (o : On Y.sites Z) : (push _ (rowOf f)).image (Z.right _) ≤ Z := image_le_iff.2 fun w h => mem_preimage.2 <| by
    convert sum_mem (t := .univ) fun i _ => Reduction.ValuationRanks.Valuations.diag_mem (On.indep_compl o (off i)) (mem_right.1 h i)
    ext; simp [Reduction.ValuationRanks.Valuations.diag_apply]
  grw [Lin.Map.image_sup (X := Lin.Sub.left _ _), left, right oZ] at inside
  have range : (Y.gauss.jet E' E').image ((Y.act E E' 1).image (Y.act D E (∑ i, (fun _ => f i) * a i)).range) ≤ (push _ (rowOf f)).image (θ.image (Y.frame D')) := by
    have e := congrArg Bop.val (value_row (fun i => mem i ()) off)
    have k {D E a} (h : Y.Acts D E a) w := congr($(Y.gauss.jet_act E' h.1 h.2) w)
    simp only [Lin.Map.comp_apply] at k
    simp only [← Lin.Map.image_comp]
    exact image_le_iff.2 fun w _ => mem_preimage.2 (mem_image.2 ⟨Y.act D D' 1 w, trivial,
      by ext; simp [θ, k (.one le_rfl), k comb, k (.one lD), k (.one lE), Reduction.ValuationRanks.Valuations.diag_apply, e]⟩)
  have main := F.excess_le_excess_jet_pow_add (α := α) v' x (Class.HasMap.image (f := rowOf f) (on_ev.2 fun _ => off) (Class.relImage _ o oB))
    ((Frames.Acts.one lE).image_le (Y.act D E (∑ i, (fun _ => f i) * a i)).range)
  grw [excess_mono₃ range inside, Lin.Map.excess_image_le₄, θ.excess_image_le₄, most, ← Twigs.excess_preimage₃, ← Twigs.excess_inf_eq_of_le₂ (comb.image_le ⊤), inf_comm,
    rk_le_rk_add_excess _ ((rowOf f).image (R.relImage (Frame.block T ψ x))), Lin.Map.excess_image_le₄, exc_relImage_le₂, excess_self₃, excess_le_dist₂ (Frame.block ..), near x] at main
  grw [excess_triangle₄ _ (Y.frame E ⊓ (Y.act E E' 1).preimage (F.Z E' x α)), main, reflect, ← show b + 3 * ε ≤ c by linarith]
  linarith

end SteinbergForms.Cover.Framed
