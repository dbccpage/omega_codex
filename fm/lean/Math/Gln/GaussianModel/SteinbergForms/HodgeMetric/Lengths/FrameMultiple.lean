import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.FrameAbsorption
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.KernelConvergence
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.Defs

noncomputable section

namespace SteinbergForms.Cover.Lengths
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Hall RankTwoForms Filter Topology Filling Lin.Sub
open Filling.Divisor (poles deg)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {D : Filling.Divisor n} {Γ P : Type} [Group Γ] {G : DimGroup}
  [MulAction G P] {V : Variety K G P} {T : Y.Toric Γ} {v : V.Var} {M N : Frame K G P} {U : Set Site} {w w' : Width} {κ σ δ ε : ℝ} {ψ : Cell G}
  {A : Y.Pt → K.Sub Unit} {B C : K.Sub Unit} {pt : Y.Pt → P}
set_option linter.unusedSectionVars false

theorem fits_full (f : V.Fits M ψ) : V.full.Fits M ψ := (Variety.Ext.ofFull V).fits f

omit [SteinbergRankThree.Datum] in
theorem exists_small (f : ℝ → ℝ) {a} (l : f 0 < a) (c : Continuous f := by fun_prop) : ∃ δ > 0, δ < 1 / 2 ∧ f δ < a :=
  ((eventually_lt_nhds one_half_pos).and ((c.tendsto 0).eventually_lt_const l)).exists_gt

theorem rk_frame_eq (dim : G.m + 1 = n) (l : 0 ≤ deg D) : rk (Y.frame D) = Y.unit * G.vol (deg D) := by
  subst dim; simp [Y.rk_frame, Divisor.volume, DimGroup.vol, mul_pow, show ∀ k, 0 ≤ deg D k from l]

variable (Y) in
theorem rk_frame_pos (a : D.Ample) : 0 < rk (Y.frame D) := Y.rk_frame D ▸ mul_pos Y.unit_pos a.volume_pos

theorem preimage_probe_eq_inf_preimage_jet (s) (B : K.Sub Unit) : (probe Y s D).preimage (B.pow _) = s.inf fun F => (Y.gauss.jet D F).preimage (B.pow _) := by
  ext; simp [Sigma.forall]

theorem Reads.tendsto_sections (r : Reads Y A B) : Tendsto (fun s => Y.frame D ⊓ (probe Y s D).preimage (B.pow _)) atTop (𝓝 (sections Y D A)) := by
  simpa only [preimage_probe_eq_inf_preimage_jet, sections, r.value_eq] using tendsto_const_nhds.inf_nhds (tendsto_finsetInf _)

theorem Reads.image_sections (r : Reads Y A B) (s) : (probe Y s D).image (sections Y D A) ≤ B.pow _ := by
  rw [Lin.Map.image_le_iff, preimage_probe_eq_inf_preimage_jet, ← r.value_eq]; exact inf_le_of_right_le (Finset.le_inf fun _ _ => iInf_le ..)

theorem Reads.sections_le (r : Reads Y A B) (o : On Y.sitesᶜ C) (l : ∀ y, A y ≤ C) : sections Y D A ≤ Y.frame D ⊓ C.pow _ := by
  have a := on_sites_testObject Y {D} D
  have b := Lin.Map.image_le_iff.1 ((r.image_sections (D := D) {D}).trans (pow_mono (r.mono (.const o) l)))
  rw [← bot_sup_eq (C.pow _), Twigs.preimage_sup_pow (On.indep_compl a o) .bot_left] at b
  refine le_inf inf_le_left ((le_inf (le_sup_of_le_left inf_le_left) b).trans_eq ((inf_sup_pow (On.indep_compl (Y.on_frame D) o)
    (On.indep_compl (a.preimage (Class.bot _)) o)).symm.trans ?_))
  rw [frame_inf_ker_probe_eq_bot (by simp), bot_sup_eq]

theorem _root_.SteinbergForms.Cover.Algebraic.reads (a : Algebraic Y pt N) (d : Disjoint Y.sites N.sites) (ψ) :
    Reads Y (fun y => N.K (pt y) ψ) (value Y fun y => N.K (pt y) ψ) := (a ψ).reads N.countable d fun _ => N.on_K ..

namespace Pulls

variable {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] [V.Generating] {𝒜 : SteinbergForms.Forms (FieldUltrapower 𝒰 K) (Unit × Fin 2) G.m} {φ : Mapped T v} {h : v.IsForms 𝒰 𝒜}
  {erg : T.Ergodic} {Φ : Width →L[ℝ] Width} (pull : Pulls φ h erg Φ) (dim : G.m + 1 = n) (gen : Tendsto φ.pt Y.gauss.mean.ae V.full.generic)
include pull

theorem eventually_setup (ample : D.Ample) (mem : M ∈ v.frames) (e : Φ M.width = deg D) (u : U.Countable) (d : Disjoint M.sites (Y.sites ∪ U))
    (d' : Disjoint Y.sites U) (pos : 0 < δ) : ∃ E : Filling.Divisor n, E.Ample ∧ ∀ s, ∀ η > 0, ∀ᶠ α : Cell G in G.thin, ∃ (Z : _) (k : ℕ) (Δ : K.Sub (Fin k × _ ⊕ _)),
      On Y.sites Z ∧ exc (probe Y s E).range Z ≤ η ∧ 1 - δ ≤ k * (M.unit * α.area) ∧ k * (M.unit * α.area) ≤ 1 + δ ∧ Merges U Y M.space (φ.val (M.K v.pt α)) δ Δ ∧
      k * exc (Z ⊓ M.space.pow _) ((φ.val (M.K v.pt α)).pow _) ≤ (rk (Y.frame D) + δ + δ) * (1 + δ) ∧
        exc (probe Y s D).range (Δ.relImage ((Z ⊓ M.space.pow _).right _)) ≤ δ := by
  have c := Divisor.continuous_volume (poles n 1) D
  obtain ⟨t, p, -, small⟩ := exists_small (fun t => Y.unit * Divisor.volume (t • poles n 1 + D)) (a := rk (Y.frame D) + δ) (by simpa [Y.rk_frame])
  obtain ⟨E, a, le, small⟩ : ∃ E : Filling.Divisor n, E.Ample ∧ D ≤ E + poles n (Φ M.width) ∧ rk (Y.frame (E + poles n (Φ M.width))) ≤ rk (Y.frame D) + δ := by
    refine ⟨t • poles n 1 + D - poles n (Φ M.width), fun k => by simpa [e], ?_⟩
    rw [sub_add_cancel, Y.rk_frame]
    exact ⟨le_add_of_nonneg_left (smul_nonneg p.le (by rw [Divisor.poles_apply]; exact Finset.sum_nonneg fun _ _ => by simp)), small.le⟩
  refine ⟨E, a, fun s η q => ?_⟩
  obtain ⟨η', q', merges⟩ := pull.eventually_merges s a mem u d d' pos
  filter_upwards [merges, pull.eventually_small s a mem (d.mono_right (by simp)) (lt_min pos (lt_min q q'))] with α ⟨k, Δ, size, merges, onto⟩ ⟨Z, _, o, l, r⟩
  rw [le_min_iff, le_min_iff] at l
  rw [Real.dist_eq, abs_lt] at size
  have hi : k * (M.unit * α.area) ≤ 1 + δ := by linarith only [size]
  have := rk_nonneg (Y.frame D); have := M.unit_pos; have := α.area_nonneg
  replace r := r.trans (mul_le_mul_of_nonneg_right (add_le_add ((rk_probed_le s _).trans small) (min_le_left ..)) (by positivity))
  exact ⟨Z, k, Δ, o, l.2.1, by linarith only [size], hi, merges, by grw [r, mul_left_comm, hi], (excess_mono₃ (probed_mono s le) le_rfl).trans (onto Z o l.2.2)⟩

include dim

theorem eventually_grows (ample : D.Ample) (pos : w'.Pos) (k₀ : 0 < κ) (lt : κ * G.vol w' < Y.unit * G.vol (Φ w')) (u : U.Countable) (w₀ : w.Pos) (p : 0 < σ) :
    ∀ᶠ s in atTop, ∀ᶠ η in 𝓝 0, ∀ᶠ α : Cell G in G.thin, ∀ Z, On Y.sites Z → exc (probe Y s D).range Z ≤ η → Grows V.full φ.pt Z U w σ (κ * α.area) α := by
  obtain ⟨w', g, pos, wide, a, b, lt⟩ : ∃ (w' : Width) (g : ℝ), w'.Pos ∧ w ≤ w' ∧ G.vol (w' + (w + w)) < g ∧
      G.vol (w' + (w + w)) - G.vol w' ≤ σ * (g - G.vol (w' + (w + w))) ∧ κ * g < Y.unit * G.vol (Φ w') := by
    obtain ⟨g, a, b⟩ := exists_between ((lt_div_iff₀' k₀).2 lt)
    have t : Tendsto (fun t : ℝ => G.vol (w' + t • (w + w))) (𝓝 0) (𝓝 (G.vol w')) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
    obtain ⟨t, q, x, y, z⟩ := ((t.eventually_lt_const a).and (((t.sub_const (G.vol w')).eventually_lt ((t.const_sub g).const_mul σ) (by simpa [p])).and
      (eventually_all.2 fun k => (tendsto_id.mul_const (w k)).eventually_le_const ((zero_mul _).trans_lt (pos k))))).exists_gt
    have e x : G.vol (t⁻¹ • x) = G.vol (fun _ => t⁻¹) * G.vol x := G.vol_mul (fun _ => t⁻¹) x
    have c := G.vol_pos (w := fun _ => t⁻¹) fun _ => inv_pos.2 q
    refine ⟨t⁻¹ • w', G.vol (fun _ => t⁻¹) * g, fun k => mul_pos (inv_pos.2 q) (pos k), fun k => (le_inv_mul_iff₀ q).2 (z k), ?_⟩
    rw [← inv_smul_smul₀ q.ne' (w + w), ← smul_add, map_smul, e, e, e]
    exact ⟨by gcongr, by linear_combination G.vol (fun _ => t⁻¹) * y.le, by linear_combination G.vol (fun _ => t⁻¹) * (lt_div_iff₀' k₀).1 b⟩
  obtain ⟨N, mem, rfl, d⟩ := v.exists_frame_off (Y.countable.union u) pos
  have g₀ : 0 < g := (G.vol_pos fun k => add_pos (pos k) (add_pos (w₀ k) (w₀ k))).trans a
  obtain ⟨ε, q, -, small⟩ := exists_small (fun ε => κ * g * (1 + ε) * (1 + ε) + 2 * ε) (by simpa using lt)
  filter_upwards [eventually_ge_atTop {D + poles n (Φ N.width)}] with s m
  obtain ⟨η, z, merges⟩ := pull.eventually_merges s ample mem Set.countable_empty (d.mono_right (by simp)) (by simp) q
  filter_upwards [eventually_le_nhds z] with η' le
  filter_upwards [Twigs.thin_le (merges.and (V.thin_fits (v.subset mem))), Cell.thin_ne_zero] with α thin ne Z o l
  replace ne := Cell.area_pos.2 ne
  obtain ⟨δ, z, area⟩ := α.exists_lower_area (sub_pos.2 (div_lt_self ne (lt_add_of_pos_right 1 q)))
  replace area : α.area ≤ (1 + ε) * (α.lower δ).area := (div_le_iff₀' (by positivity)).1 (by linarith)
  obtain ⟨⟨k, Δ, size, merges, onto⟩, fit⟩ := thin _ (α.inside_lower z).le (Cell.area_pos.1 (pos_of_mul_pos_right (ne.trans_le area) (by positivity)))
  refine ⟨o, by positivity, N, _, _, g, fits_full fit, α.inside_lower z, d, wide, φ.reads_K mem (d.mono_right (by simp)).symm _,
    (lt_of_mul_lt_mul_left ?_ k.cast_nonneg).le, a, b⟩
  have nn := pull.nonneg fun k => (pos k).le
  have big := (rk_le_rk_add_excess ..).trans (add_le_add (merges.rk_le inf_le_right) (onto Z o (l.trans le)))
  have more : Φ N.width ≤ deg (D + poles n (Φ N.width)) := fun k => by simpa using (ample k).le
  have := Y.unit_pos; have := N.unit_pos
  grw [rk_probed (by simpa using m), rk_frame_eq dim (nn.trans more), ← G.vol_mono nn more, Nat.card_fin] at big
  linear_combination small + big + k * κ * N.unit * g * area + κ * g * (1 + ε) * (abs_lt.1 size).2.le

include gen

theorem vol_mul_le (p : w.Pos) (q : w'.Pos) : G.vol (Φ w') * G.vol w ≤ G.vol (Φ w) * G.vol w' := le_of_not_gt fun lt => by
  have a := G.vol_pos p; have b := G.vol_pos q; have u := Y.unit_pos
  have nn := pull.nonneg fun k => (p k).le
  obtain ⟨κ, lo, hi⟩ := exists_between (show Y.unit * G.vol (Φ w) / G.vol w < Y.unit * G.vol (Φ w') / G.vol w' by field_simp; linarith)
  have k₀ : 0 < κ := lo.trans_le' (by have := G.vol_nonneg nn; positivity)
  obtain ⟨δ, pos, -, small⟩ := exists_small (fun δ => Y.unit * G.vol (δ • 1 + Φ w) + δ + 2 * δ * κ * G.vol w) (by simpa using (div_lt_iff₀ a).1 lo)
  obtain ⟨M, mem, rfl, d⟩ := v.exists_frame_off Y.countable p
  have ample : (poles n (δ • 1)).Ample := fun _ => by simpa
  obtain ⟨s, grows⟩ := (pull.eventually_grows dim ample q k₀ ((lt_div_iff₀ b).1 hi) M.countable p pos).exists
  obtain ⟨η, z, grows, le⟩ := (grows.and (eventually_le_nhds pos)).exists_gt
  obtain ⟨α, grows, ne, Z, -, o, l, r⟩ := (grows.and (Cell.thin_ne_zero.and (pull.eventually_small s ample mem d z))).exists
  obtain ⟨W, sub, -, -, k⟩ := (grows Z o l).exists_free gen M.countable d.symm ((Variety.Ext.ofFull V).mem (v.subset mem)) le_rfl (φ.reads_K mem d.symm α) pos
  have area := mul_pos M.unit_pos (Cell.area_pos.2 ne)
  grw [excess_mono₃ (inf_le_inf_right _ sub) le_rfl, r, rk_probed_le, le, ← map_add,
    rk_frame_eq dim (by rw [Divisor.deg_poles]; exact add_nonneg (smul_nonneg pos.le zero_le_one) nn), Divisor.deg_poles, M.rk_space] at k
  linarith [mul_lt_mul_of_pos_right small area]

variable (ample : D.Ample) (mem : M ∈ v.frames) (e : Φ M.width = deg D)
include ample mem e

theorem rk_mixed_le (g : G) (alg : Algebraic Y φ.pt N) (d : Disjoint M.sites (Y.sites ∪ N.sites)) (d' : Disjoint Y.sites N.sites) (f : V.Fits M ψ) (f' : V.full.Fits N ψ) :
    rk (mixed Y φ.pt D N (ψ.about g)) ≤ rk (M.D N (ψ.about g)) * (rk (Y.frame D) / rk M.space) := by
  have r := alg.reads d' (ψ.about g)
  have off := On.compl N.on_space d'
  have ⟨dY, dN⟩ := Set.disjoint_union_right.1 d
  have size := rk_frame_eq (Y := Y) dim fun k => (ample k).le
  have R := rk_frame_pos Y ample; have vol := G.vol_pos M.width_pos; have unit := M.unit_pos
  suffices exc (M.space ⊓ N.space) (M.D N (ψ.about g)) * (rk (Y.frame D) / rk M.space) ≤ exc (Y.frame D ⊓ N.space.pow _) (mixed Y φ.pt D N (ψ.about g)) by
    rw [excess_of_ge₂ (M.D_le ..), excess_of_ge₂ (r.sections_le off fun _ => N.K_le ..), rk_inf_pow (On.indep_compl (Y.on_frame D) off),
      (On.indep M.on_space N.on_space dN).rk_inf] at this
    linear_combination this - rk N.space * mul_div_cancel₀ (rk (Y.frame D)) M.rk_pos.ne'
  refine le_of_not_gt fun lt => ?_
  obtain ⟨c, lo, hi⟩ := exists_between ((div_lt_iff₀ (div_pos R M.rk_pos)).2 lt)
  have c₀ : 0 < c := lo.trans_le' (div_nonneg (exc_nonneg ..) (div_pos R M.rk_pos).le)
  obtain ⟨δ, pos, half, small⟩ := exists_small (fun δ => exc (Y.frame D ⊓ N.space.pow _) (mixed Y φ.pt D N (ψ.about g)) + ((rk (Y.frame D) + δ + δ) * (1 + δ) - rk (Y.frame D)) +
    5 * δ - (1 - δ) * (1 - δ) * (c * (rk (Y.frame D) / rk M.space))) (a := 0) (by simpa using (div_lt_iff₀ (div_pos R M.rk_pos)).1 lo)
  have one : 0 < 1 - δ := by linarith
  obtain ⟨E, aE, setup⟩ := pull.eventually_setup ample mem e N.countable d d' pos
  obtain ⟨σ, q, box⟩ := eventually_mul_le_excess_of_reads_translate gen (M.countable.union N.countable) (dY.symm.union_right d') g (fits_full f) f' le_rfl dN hi
  obtain ⟨s, grows, m⟩ := ((pull.eventually_grows dim aE M.width_pos (κ := (1 - δ) * rk (Y.frame D) / G.vol M.width) (by positivity)
    (by rw [e, ← size]; field_simp; linarith) (M.countable.union N.countable) (M.width_pos.add (N.width_pos · |>.le)) q).and (eventually_ge_atTop {D})).exists
  obtain ⟨η, z, grows⟩ := grows.exists_gt
  obtain ⟨α, box, grows, Z, k, Δ, o, l, x, -, merges, few, onto⟩ := (box.and (grows.and (setup s η z))).exists
  have rM := φ.reads_K mem dY.symm α
  have rJ := (rM.inf (.const off)).sup ((Reads.const (On.compl M.on_space dY.symm)).inf r)
  replace box := (box (grows Z o l) rJ).trans (excess_le_of_inf (B := (φ.val (M.K v.pt α) ⊔ value Y fun y => N.K (φ.pt y) (ψ.about g)).pow _) (by
    grw [inf_le_right (a := Z), ← pow_inf]
    refine pow_mono (((Reads.const (Class.inf _ (On.compl M.on_space dY.symm) off)).inf (rM.sup r)).mono rJ fun y => ?_)
    rw [inf_comm, ← inf_assoc, sup_inf_assoc_of_le _ (M.K_le ..), sup_comm, sup_inf_assoc_of_le _ (inf_le_of_left_le (N.K_le ..)), sup_comm, inf_comm M.space]))
  have a := merges.le_exc r (fun _ => N.on_K ..) (X := Z ⊓ (M.space ⊓ N.space).pow _) (inf_le_of_right_le (pow_mono inf_le_left))
  have b := (excess_mono₃ (relImage_mono le_rfl (right_mono (X := Z ⊓ (M.space ⊓ N.space).pow _) (inf_le_of_right_le (pow_mono (le_sup_of_le_right inf_le_right))))) le_rfl).trans
    (merges.exc_le (.const off) fun _ => N.on_space)
  have c := excess_mono₃ (relImage_mono (le_refl Δ) (right_mono (inf_le_inf_left Z (pow_mono (inf_le_left (a := M.space) (b := N.space)))))) (le_refl (probe Y s D).range)
  grw [excess_swap₂ _ (Δ.relImage ((Z ⊓ M.space.pow _).right _)), onto, merges.rk_le inf_le_right, Nat.card_fin, few, rk_probed (by simpa using m)] at c
  have j := (excess_mono₃ le_rfl (r.image_sections s)).trans ((probe Y s D).excess_image_le₄ (Y.frame D ⊓ N.space.pow _) _)
  rw [Twigs.image_inf_pow (On.indep_compl (on_sites_testObject ..) off) (On.indep_compl (Y.on_frame D) off), ← probed_eq s le_rfl] at j
  grw [Nat.card_fin, ← box, excess_triangle₄ _ ((probe Y s D).range ⊓ N.space.pow _), excess_inf_le₂, b, c, j] at a
  replace x := mul_le_mul_of_nonneg_right x (mul_pos one (mul_pos c₀ (div_pos R M.rk_pos))).le
  replace a := x.trans (a.trans_eq' (by rw [M.rk_space]; field_simp))
  linarith

theorem exists_near (u : U.Countable) (d : Disjoint M.sites (Y.sites ∪ U)) (d' : Disjoint Y.sites U) (tests : Finset (Frame K G P × Cell G))
    (alg : ∀ t ∈ tests, t.1.sites ⊆ U ∧ Algebraic Y φ.pt t.1) (p : 0 < ε) :
    ∃ f, Carries U (Y.frame D) M f ∧ ∀ t ∈ tests, exc (f (M.D t.1 t.2)) (mixed Y φ.pt D t.1 t.2) ≤ ε := by
  have ⟨dY, dU⟩ := Set.disjoint_union_right.1 d
  have size := rk_frame_eq (Y := Y) dim fun k => (ample k).le
  have R := rk_frame_pos Y ample; have vol := G.vol_pos M.width_pos
  have r t m := (alg t m).2.reads (d'.mono_right (alg t m).1)
  obtain ⟨δ, pos, half, small⟩ := exists_small (fun δ => 2 * ((rk (Y.frame D) + δ + δ) * (1 + δ) - (1 - δ) * ((1 - δ) * rk (Y.frame D)) * (1 - 2 * δ)) + 8 * δ) (by simpa using p)
  have one : 0 < 1 - δ := by linarith
  have two : 0 < 1 - 2 * δ := by linarith
  obtain ⟨E, aE, setup⟩ := pull.eventually_setup ample mem e u d d' pos
  obtain ⟨s, grows, m, close⟩ := ((pull.eventually_grows dim aE M.width_pos (κ := (1 - δ) * rk (Y.frame D) / G.vol M.width) (by positivity)
    (by rw [e, ← size]; field_simp; linarith) (u.union M.countable) M.width_pos pos).and ((eventually_ge_atTop {D}).and
      (tests.eventually_all.2 fun t m => Metric.tendsto_nhds.1 ((r t m t.2).tendsto_sections (D := D)) δ pos))).exists
  obtain ⟨η, z, grows⟩ := grows.exists_gt
  have lower : ∀ᶠ α in G.thin, ∀ t ∈ tests, ∃ χ, InGraphs t.2 α χ ∧
      exc ((value Y fun y => t.1.K (φ.pt y) χ).pow (Index Y s)) ((value Y fun y => t.1.K (φ.pt y) t.2).pow _) ≤ δ := tests.eventually_all.2 fun t m => by
    obtain ⟨τ, q, l⟩ := exists_pos_mul_lt pos (Nat.card (Index Y s))
    obtain ⟨x, q, near⟩ := (t.1.eventually_K_lower t.2 q).exists_gt
    refine (t.2.thin_inGraphs q).mono fun α i => ⟨_, i, ?_⟩
    grw [excess_pow, excess_le_dist₂, (r t m _).dist_eq (r t m _), Y.gauss.mean.le_const fun y => (near (φ.pt y)).le, l]
  obtain ⟨α, lower, grows, Z, k, Δ, o, l, lo, hi, merges, few, onto⟩ := (lower.and (grows.and (setup s η z))).exists
  have rM := φ.reads_K mem dY.symm α
  obtain ⟨W, sub, off, rW, free⟩ := (grows Z o l).exists_free gen (u.union M.countable) (d'.union_right dY.symm) ((Variety.Ext.ofFull V).mem (v.subset mem)) (by simp) rM pos
  have total : k * rk W * rk M.space = k * (M.unit * α.area) * ((1 - δ) * rk (Y.frame D)) := by rw [rW, M.rk_space]; field_simp
  have oR := On.compl (Y.on_frame D) d'.symm
  obtain ⟨f, carries, near⟩ := exists_carries u dU.symm oR (W := W.right (Fin k)) (Δ := ((probe Y s D).graph ⊓ (Y.frame D).comap .fst).relSymm.relComp Δ) (Class.right _ off)
    (Class.relComp _ (Class.relSymm _ (Class.inf _ (On.compl (on_sites_testObject ..) d'.symm) (Class.comap _ oR))) merges.off)
    (by grw [rk_right, Nat.card_fin, total, hi]; linarith [mul_pos (mul_pos pos pos) R])
  have img (X : K.Sub Unit) : (((probe Y s D).graph ⊓ (Y.frame D).comap .fst).relSymm.relComp Δ).relImage (W.right (Fin k) ⊓ X.pow _) =
      Y.frame D ⊓ (probe Y s D).preimage (Δ.relImage ((W ⊓ X.pow _).right _)) := by
    rw [relImage_relComp, show W.right (Fin k) ⊓ X.pow _ = (W ⊓ X.pow _).right _ by ext; simp [forall_and]]
    generalize Δ.relImage _ = B, probe Y s D = j
    ext; simp [and_comm, and_assoc]
  have back (A B) : exc (Y.frame D ⊓ (probe Y s D).preimage A) (Y.frame D ⊓ (probe Y s D).preimage B) ≤ exc A B := by
    grw [excess_inf_inf, excess_self₃, zero_add, Lin.Map.excess_preimage_le₄]
  have a := back (Δ.relImage ((W ⊓ Lin.Sub.pow _ ⊥).right _)) ⊥
  grw [← img, frame_inf_ker_probe_eq_bot (by simpa using m), excess_bot₂, excess_bot₂, merges.rk_le (inf_le_of_right_le (pow_mono bot_le))] at a
  simp only [pow_bot, inf_bot_eq, excess_eq_zero₂.2 bot_le, mul_zero, zero_add] at a
  have b := back (probe Y s D).range (Δ.relImage ((W ⊓ M.space.pow _).right _))
  grw [← img, inf_eq_left.2 (Lin.Map.image_le_iff.1 (Lin.Map.image_mono _ le_top)), excess_triangle₄ (probe Y s D).range (Δ.relImage ((Z ⊓ M.space.pow _).right _)), onto,
    merges.excessSub (inf_le_inf_right _ sub) inf_le_right, Nat.card_fin, few, ← free, ← rW, ← mul_assoc, ← mul_assoc, total, ← lo] at b
  refine ⟨f, carries, fun t m => ?_⟩
  obtain ⟨χ, i, l⟩ := lower t m
  have le := (Reads.const (On.compl (M.on_D t.1 t.2) (dY.symm.union_right (d'.mono_right (alg t m).1)))).mono (rM.sup (r t m χ))
    fun y => (M.D_le_box _ _ i).trans (sup_le_sup inf_le_left inf_le_right)
  have c := (back ..).trans ((excess_triangle₄ ..).trans (add_le_add ((excess_mono₃ (relImage_mono le_rfl (right_mono (inf_le_of_right_le (a := W) (pow_mono le)))) le_rfl).trans
    (merges.exc_le (r t m χ) fun _ => On.mono (t.1.on_K ..) (alg t m).1)) l))
  replace near := (excess_le_dist₂ ..).trans (near _ (M.D_le_left t.1 t.2))
  grw [a, b, img] at near
  exact ((excess_triangle₄ ..).trans (add_le_add near ((excess_triangle₄ ..).trans (add_le_add c ((excess_le_dist₂ ..).trans (close t m).le))))).trans (by linarith)

end SteinbergForms.Cover.Lengths.Pulls
