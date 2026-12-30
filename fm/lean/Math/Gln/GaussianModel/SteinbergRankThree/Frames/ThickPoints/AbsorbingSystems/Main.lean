import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.AbsorbingSystems.Tower.TameSystems
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.AbsorbingSystems.Tower.NearlyConstant
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.AbsorbingSystems.Tower.ApproximateKernel

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Pads

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] [v.Pointed] (R : v.Setting Φ) {s : Finset Φ} {δ η : ℝ}

theorem Setting.plateau_pad {N} (n : N ∈ tame R) (ne : s.Nonempty) (f t) (e : 0 < δ) (p : 0 < η) : ∀ᶠ ψ in plateau G t, ∀ F ∈ tame R,
    ∀ᶠ w in atTop, ∀ I, ∃ Y, Deg R s Y (η * w) ∧ ∀ {X A C U}, X ∣ Pads.tower (level R N) w I f * F → sys ⊤ A = X → sys ⊤ C = Y → U.Countable →
      On Uᶜ A → On U C → ∀ φ ∈ s, v.KeepsShares δ U (R.act φ A) (R.act φ C) fun τ => R.act φ (R.shade s ψ τ (A ⊔ C)) := by
  have mono (W : Weight R.const R.field) (X Y : fullSystems R.field) : X ∣ Y → W.ent X ≤ W.ent Y := by
    rintro ⟨Z, rfl⟩; exact mul_comm Z X ▸ ent_le_mul R W Z.2 X.2
  obtain ⟨ε, e, loc⟩ := exists_local R e
  obtain ⟨W₀, global⟩ := exists_global R
  obtain ⟨d, q, deg⟩ := exists_deg n s
  obtain ⟨c, mild⟩ := n.1
  obtain ⟨θ, pos, pad⟩ := exists_pad (fullSystems R.field) c f e (div_pos (half_pos p) q)
  obtain ⟨B, b, r, eq⟩ := N.2
  obtain ⟨κ, pos, still⟩ := exists_ent_mul_le R r pos
  filter_upwards [R.plateau_cells ne t, R.plateau_weight_le ne b pos t] with ψ cells small F x
  obtain ⟨W, field, weight, loc⟩ := loc ne cells.cell
  obtain ⟨d', -, deg'⟩ := exists_deg x s
  obtain ⟨c', mild'⟩ := x.1
  have mild' (W : Weight R.const R.field) : Mild (W.ent ·.1) c' F := level_one (X := F) ▸ mild' W _
  obtain ⟨L, pad⟩ := pad (Z := level R N) (mono W) (fun _ => mild W₀ _) (fun _ => mild W _) (mild' W₀) (mild' W) (by
    filter_upwards [Real.tendsto_log_atTop.eventually small] with w l Y
    rw [Submonoid.coe_mul, level, coe_conj b eq]
    exact still W (field.symm ▸ R.act.mem _ b) (excess_top_act R b _).ge (by rwa [weight]) _ Y.2)
  filter_upwards [pad, eventually_gt_atTop 0, (tendsto_id.const_mul_atTop (half_pos p)).eventually_ge_atTop (L * d')] with w pad pos large I
  obtain ⟨V, Y, J, g, narrow, dvd, h, k⟩ := pad I
  refine ⟨Y, ((Deg.tower deg pos J g).mul ((deg' 1 one_pos).pow L)).mono (by simpa) ?_, fun {X A C U} dvd a c u oA oC => ?_⟩
  · grw [narrow, one_mul, large]; exact le_of_eq (by simp only [id]; field_simp; ring)
  have ⟨_, fA, pA⟩ := Sys.over_sys.1 (a ▸ over_of_full X.2 R.const)
  have ⟨_, fC, pC⟩ := Sys.over_sys.1 (c ▸ over_of_full Y.2 R.const)
  have dvd := mul_comm X V ▸ mul_dvd_mul_right dvd V
  refine loc u fA fC oA oC pA pC V.2 ?_ ?_
  · rw [a, ← global _ V.2, ← global _ (mul_mem V.2 X.2)]; exact (mono W₀ _ _ dvd).trans h
  · rw [a, c]; exact (mono W _ _ (mul_dvd_mul_right dvd Y)).trans k

theorem Setting.hasPads (f : R.HasFractions) (k : v.Corrects) (g : R.HasGrowth) : R.HasPads := by
  intro s ne
  obtain ⟨N, tameN, K, wide⟩ := exists_wide f k g s
  obtain ⟨d, pos, deg⟩ := exists_deg tameN s
  obtain ⟨b, sum⟩ := summable_bulk (K • (1 + .X))
  refine ⟨2 * (b * d + 1), fun t _ δ p => ?_⟩
  obtain ⟨r, big, wide⟩ := wide δ p
  have big : (1 : ℝ) ≤ r := mod_cast big
  have bound I : bulk I (K • (.C r + .X)) ≤ r * b := by
    grw [← sum_le_hasSum I (fun _ _ => by positivity) sum, mul_sum, bulk]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_div_assoc]; gcongr; simp; linear_combination K * i * big
  obtain ⟨ε, small, e⟩ := (((Continuous.tendsto' (f := fun x : ℝ => (3 + x) * x) (by fun_prop) 0 0 (by simp)).eventually_le_const p).filter_mono
    nhdsWithin_le_nhds |>.and (eventually_mem_nhdsWithin (s := Set.Ioi 0))).exists
  filter_upwards [R.plateau_cells ne t, R.plateau_pad tameN ne (K • (.C r + .X)) t e (η := δ * r / 2) (by positivity)] with ψ cells pad
  filter_upwards [wide] with β ⟨F, tameF, has⟩ n A U u hA
  choose A' a' _ near X x eq using fun i => exists_tame_near g (hA i).1 (hA i).2.2 e
  choose U' u' _ on using fun i => Sys.exists_sites ⊤ (A' i)
  obtain ⟨d', -, deg'⟩ := exists_deg tameF s
  have grow := tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))
  have grow' := grow.atTop_mul_const (one_pos.trans_le big)
  refine (grow'.atTop_div_const two_pos).frequently (Eventually.frequently ?_)
  filter_upwards [grow.eventually (pad (F * ∏ i, X i) (mul_mem tameF (prod_mem fun i _ => x i))), grow'.eventually_ge_atTop d'] with J pad large
  obtain ⟨Y, narrow, keeps⟩ := pad (range (J + 1))
  have degB := (Deg.tower deg (pow_pos two_pos J) (range (J + 1)) (K • (.C r + .X))).mul (deg' 1 one_pos)
  rw [level_one] at degB
  specialize has J
  simp only [← mul_assoc _ F] at keeps
  generalize Pads.tower _ _ _ _ * F = Z at degB has keeps
  have u := u.union (Set.countable_iUnion u')
  obtain ⟨B, V, cV, off, fB, oB, pB, eB⟩ := exists_off Z.2 u
  obtain ⟨C, V', cV', off', fC, oC, pC, eC⟩ := exists_off Y.2 (u.union cV)
  refine ⟨B, C, V, V', cV, cV', off.mono_left le_sup_left, off'.mono_left (sup_le_sup_right le_sup_left _), fB, fC, oB, oC, pB, pC, fun φ m =>
    ⟨coe_conj fB eB φ ▸ has φ m, coe_conj fB eB φ ▸ (degB φ m).mono ?_, coe_conj fC eC φ ▸ (narrow φ m).mono (le_of_eq (by ring)), fun i => ?_⟩⟩
  · have := R.scale_pos φ
    grw [bound, large]; exact le_of_eq (by ring)
  have o : On (U ∪ ⋃ i, U' i) (A i) := On.inl (hA i).2.1
  have o' : On (U ∪ ⋃ i, U' i) (A' i) := On.inr (On.mono (on i) (Set.subset_iUnion ..))
  have both := Class.sup _ (On.inl o') (On.inr oB)
  have oB' := On.mono oB off.subset_compl_left
  exact (keeps (mul_dvd_mul_left Z (dvd_prod_of_mem X (mem_univ i))) (by rw [← sys_top_mul o' oB', eq, eB, mul_comm]; rfl) eC cV'
    (On.mono both off'.subset_compl_right) oC φ m).near cells m (Class.sup _ (hA i).1 fB) (Class.sup _ (a' i) fB) fC
      (Class.sup _ (On.inl o) (On.inr oB)) both (On.mono oC off'.subset_compl_left) (Pads.dist_sup_le (near i) o o' oB') e.le small

end SteinbergRankThree.Surface.Var
