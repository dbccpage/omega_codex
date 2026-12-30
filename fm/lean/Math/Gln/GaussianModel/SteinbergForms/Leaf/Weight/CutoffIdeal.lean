import Gln.GaussianModel.SteinbergForms.Leaf.Weight.InadmissibleCodimension

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Roots (log unity fn)
open Filter Finset Matrix
open scoped NNReal MatrixGroups Topology
variable [SteinbergRankThree.Datum] {n : ℕ} {Y U : Set (Pt n)} {ε : ℝ≥0} {z : Pt n}

theorem exists_projector (A : Submodule ℚ_[ℓ] (Fin n → ℚ_[ℓ])) : ∃ e : Module.End ℚ_[ℓ] (Fin n → ℚ_[ℓ]), (∀ x, ‖e x‖ ≤ ‖x‖ ∧ e x ∈ A) ∧ ∀ x ∈ A, e x = x := by
  induction A using WellFoundedLT.induction with | ind A I
  obtain rfl | o := eq_or_ne A ⊥; · exact ⟨0, by simp⟩
  obtain ⟨v, m, p⟩ := A.ne_bot_iff.1 o
  obtain ⟨j, -, l⟩ := (Finset.le_sup_iff (nnnorm_pos.2 p)).1 (Pi.nnnorm_def v).le
  have q := nnnorm_pos.1 ((nnnorm_pos.2 p).trans_le l)
  obtain ⟨e, h, k⟩ := I (A ⊓ LinearMap.ker (.proj j)) (inf_lt_left.2 fun h => q (h m))
  have b (x : Fin n → ℚ_[ℓ]) : ‖x j • (v j)⁻¹ • v‖ ≤ ‖x‖ := by grw [norm_smul, norm_smul, show ‖v‖ ≤ ‖v j‖ from l, norm_le_pi_norm x]; simp [q]
  let f : Module.End ℚ_[ℓ] (Fin n → ℚ_[ℓ]) := (LinearMap.proj j).smulRight ((v j)⁻¹ • v)
  have F (x) : f x ∈ A := A.smul_mem _ (A.smul_mem _ m)
  exact ⟨f + e * (1 - f), fun x => ⟨norm_add_le' (b x) ((h _).1.trans (norm_sub_le' le_rfl (b x))), add_mem (F x) (h _).2.1⟩,
    fun x m => (congrArg (f x + ·) (k (x - f x) ⟨sub_mem m (F x), by simp [f, q]⟩)).trans (add_sub_cancel ..)⟩

variable [NeZero n]

theorem Shtuka.wall_add_le (z : Pt n) (k u v) : z.wall k (u + v) ≤ max (z.wall k u) (z.wall k v) := by
  simp only [wall]; split; exacts [z.first_add_le u v, second_add_le u v]
theorem Shtuka.sup_wall (o : log z.base ≠ 0) (k) : (univ.sup fun j => z.wall k (Pi.single j 1)) = 1 := by
  obtain ⟨j, e, -⟩ := cross o k
  simpa [wall_eq o, form, dotProduct, Pi.single_apply] using (Finset.sup_le fun j _ => leg_vector_le o k j).antisymm (le_sup_of_le (mem_univ j) e.ge)

theorem Steady.wall_le (s : Steady U) (e : 0 < ε) : ∀ᶠ l in 𝓝 0, ∀ z ∈ U, ∀ k, z.wall k l ≤ ε := by
  obtain ⟨a, p, _, h⟩ := s.size
  filter_upwards [(continuous_nnnorm.tendsto 0).eventually_le_const (u := min ε (min 1 (ε ^ a⁻¹))) (by simp [e, NNReal.rpow_pos])] with l b z m k
  simp only [le_min_iff, NNReal.le_rpow_inv_iff p] at b
  rw [Shtuka.wall]; split; exacts [(z.first_le l).trans b.1, ((z.second_le (s.log_ne m) l).trans (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg l) b.2.1 p.le (h z m).1)).trans b.2.2]

theorem Bounded.exists_steady (h : Bounded Y) : ∃ U, Steady U ∧ Y ⊆ U :=
  let ⟨r, l, b⟩ := h.family_base.1; let ⟨_, _, c, p, k⟩ := h
  ⟨{z | ‖z.base‖ ≤ r ∧ c ≤ ‖log z.base‖}, ⟨⟨r, l, c, p, fun _ => id⟩, by simp⟩, fun z m => ⟨b z m, (k z m).2⟩⟩

theorem Shtuka.null_second {S} {𝒰 : Ultrafilter S} {z : S → Pt n} (O : ∀ s, Roots.log (z s).base ≠ 0) {M N : Fin n → Fin n → ℚ_[ℓ]} (E : (of M)ᵀ + of N = 1) (i) {v : Fin n → ℚ_[ℓ]}
    (X : ∀ j, Null 𝒰 fun s => (z s).base.leg (fn (Roots.up ((z s).transpose.site (M j) i) - v j • unity)) * (z s).base.leg ((z s).kernel j))
    (Z : ∀ j, Null 𝒰 fun s => (z s).second (N j) * (z s).base.leg (fn (Roots.up ((z s).entry i j)))) : Null 𝒰 fun s => (z s).base.leg elementT * (z s).second v := by
  simp only [(isDual_kernel (O _)).second, ← Valuation.map_mul] at X Z ⊢
  refine ((Null.sum (t := univ) X).max (Null.sum (t := univ) Z)).mono fun s => le_trans ?_ (Valuation.map_add ..)
  rw [← Valuation.map_neg, ← Valuation.map_add_supp _ _ ((Valuation.mem_supp_iff ..).2 ((isDual_kernel (O s)).kills i))]; refine (congrArg _ ?_).le
  have e (j k) : M j k = (1 : Matrix (Fin n) (Fin n) ℚ_[ℓ]) k j - N k j := eq_sub_of_add_eq (congrFun₂ E k j)
  simp [site_apply, e, sub_smul, one_apply, sub_mul, sum_mul, mul_sum, mat_apply, elementT, mul_comm ((z s).kernel _)]
  rw [sum_comm]; ring

theorem Bounded.admissible (h : Bounded Y) : ∃ ε > 0, ∀ z ∈ Y, ∀ N : Fin 2 → Fin n → Fin n → ℚ_[ℓ], ‖N‖ ≤ 1 → (of (N 0))ᵀ + of (N 1) = 1 → ∃ k j, ε ≤ z.wall k (N k j) := by
  by_contra! H
  obtain ⟨δ, -, q, T⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
  choose z m M B E H using fun s => H _ (q s)
  obtain ⟨𝒰, u⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨N, L⟩ := exists_limit (𝒰 := 𝒰) (.of_forall B)
  obtain ⟨U, S, i⟩ := h.exists_steady
  replace E : (of (N 0))ᵀ + of (N 1) = 1 := tendsto_nhds_unique ((Continuous.tendsto (f := fun N : Fin 2 → Fin n → Fin n → ℚ_[ℓ] => (of (N 0))ᵀ + of (N 1))
    (continuous_matrix fun i j => by dsimp; fun_prop) N).comp L) (tendsto_const_nhds.congr fun s => (E s).symm)
  replace H (k j) : Null 𝒰 fun s => (z s).wall k (N k j) := null_iff.2 fun ε e => by
    filter_upwards [(tendsto_sub_nhds_zero_iff.2 ((L.apply_nhds k).apply_nhds j)).neg.eventually (neg_zero (G := Fin n → ℚ_[ℓ]) ▸ S.wall_le (half_pos e)),
      u (T.eventually_lt_const e)] with s a b
    simpa using ((z s).wall_add_le k _ _).trans_lt (max_lt ((a _ (i (m s)) k).trans_lt (half_lt_self e)) ((H s k j).trans b))
  have O (s) := h.log_ne (m s)
  obtain ⟨r, l, c, p, B⟩ := h
  obtain ⟨C, q, l⟩ := Roots.exists_height_le Cl l
  have b (s i j) := l _ (((z s).norm_entry_le i j).trans (B _ (m s)).1)
  have o : ¬Null 𝒰 fun s => ‖log (z s).base‖₊ := not_null.2 ⟨⟨c, p.le⟩, p, .of_forall fun s => (B _ (m s)).2⟩
  have t : Tame 𝒰 fun s => (z s).base := ⟨⟨_, fun s => Shtuka.height_base_le (b s)⟩, fun h => o (Null.mono h fun _ => Roots.nnnorm_log_le _)⟩
  choose v V using fun i j => (Tame.const (𝒰 := 𝒰) Roots.unity_ne).exists_smul (x := fun s => Roots.up ((z s).transpose.site (N 0 j) i))
    ⟨‖N 0 j‖₊ * C, fun s => Roots.height_up.trans_le (Shtuka.height_site_le (z := (z s).transpose) (fun i j => b s j i) (N 0 j) i)⟩ <|
      ((H 0 j).mul (g := fun s => ‖(z s).log‖₊) ⟨C, .of_forall fun s => by simp only [pi_nnnorm_le_iff]; exact fun _ _ => (Roots.nnnorm_log_le _).trans (b ..)⟩).mono fun s => by
        grw [Shtuka.wall, ite_eq_left rfl, Shtuka.first_mul, ← nnnorm_le_pi_nnnorm _ i, Roots.fn_up, Roots.leg_unity]; simp [Shtuka.site_apply, Shtuka.log]
  obtain ⟨-, -, ρ, e, -, R⟩ := t.size
  let A : Submodule ℚ_[ℓ] (Fin n → ℚ_[ℓ]) :=
    { carrier := {l | Null 𝒰 fun s => (z s).second l}
      zero_mem' := by simpa [(Shtuka.isDual_kernel (O _)).second] using Null.zero
      add_mem' a b := (a.max b).mono fun _ => Shtuka.second_add_le ..
      smul_mem' c _ a := (a.mul ⟨_, (tendsto_const_nhds.nnrpow R (.inr e)).eventually_le_const (lt_add_one (‖c‖₊ ^ ρ))⟩).mono fun s =>
        ((Shtuka.second_const_smul (O s) ..).trans (mul_comm ..)).le }
  have a (i) : v i ∈ A := by
    have X (j) := (t.leg_null (V i j)).mul ⟨1, .of_forall fun s => (Shtuka.isDual_kernel (O s)).le j⟩
    have Z (j) := (H 1 j).mul (t.leg_bdd (x := fun s => Roots.up ((z s).entry i j)) ⟨C, by simpa using (b · i j)⟩)
    simp only [Shtuka.wall, one_ne_zero, ite_false, Pi.sub_apply, Pi.smul_apply] at X Z
    exact (Shtuka.null_second O E i X Z).cancel (t.not_null_leg_tee o)
  have F (k) : (N 0 · k) ∈ A := by_contra fun h => by
    obtain ⟨f, p, K⟩ := A.exists_le_ker_of_notMem h
    obtain ⟨w, e⟩ : ∃ w, ∀ u, f u = w ⬝ᵥ u := ⟨_, fun u => (f.pi_apply_eq_sum_univ u).trans (dotProduct_comm ..)⟩
    have S (i) : Null 𝒰 fun s => ((z s).transpose.site (∑ j, w j • N 0 j) i).height :=
      Null.mono (sum_mem (t := univ) fun j _ => Submodule.smul_mem _ (w j) (V i j) : _ ∈ small 𝒰 ℂ_[ℓ]) fun s => by
        have : ∑ j, w j * v i j = 0 := (e _).symm.trans (K (a i))
        rw [← Roots.height_up]; simp [smul_sub, smul_smul, ← sum_smul, this]
    obtain ⟨⟨D, q, d⟩, c, o, C⟩ := And.intro (Shtuka.exists_le_height_site Cl n q) (not_null.1 t.2)
    have W : 0 < ‖∑ j, w j • N 0 j‖₊ * c := mul_pos (nnnorm_pos.2 fun h => p (by simpa [e, dotProduct] using congrFun h k)) o
    obtain ⟨s, x, y⟩ := (C.and (eventually_all.2 fun i => null_iff.1 (S i) _ (div_pos (half_pos W) q))).exists
    have := d (z s).transpose (fun i j => b s j i) _ _ fun i => (y i).le
    grw [Shtuka.base_transpose, ← x, mul_div_cancel₀ _ q.ne'] at this; exact (half_lt_self W).not_ge this
  obtain ⟨s, k⟩ := (eventually_all.2 fun k => null_iff.1 (show Pi.single k 1 ∈ A by
    convert A.add_mem (F k) (H 1 k); ext j; exact ((congrFun₂ E k j).trans one_eq_pi_single).symm) 1 one_pos).exists
  exact ((Finset.sup_lt_iff one_pos).2 fun j _ => k j).ne (Shtuka.sup_second (O s))

theorem Steady.exists_net (s : Steady U) (e : 0 < ε) : ∃ t : Finset (Fin 2 → Fin n → Fin n → ℚ_[ℓ]),
    (∀ N ∈ t, ‖N‖ ≤ 1 ∧ (of (N 0))ᵀ + of (N 1) = 1 ∧ (1 - of (N 0)).rank + (1 - of (N 1)).rank ≤ n) ∧
    ∃ B, Bounded B ∧ ∀ z ∈ U, (∃ N ∈ t, ∀ k j, z.wall k (N k j) ≤ ε) ∨ ∃ γ : SL(n, ℚ_[ℓ]), γ • z ∈ B := by
  obtain ⟨δ, p, D⟩ := Metric.eventually_nhds_iff.1 (s.wall_le e)
  obtain ⟨t, T, f, C⟩ := Metric.finite_approx_of_totallyBounded (s := {N : Fin 2 → Fin n → Fin n → ℚ_[ℓ] |
    ‖N‖ ≤ 1 ∧ (of (N 0))ᵀ + of (N 1) = 1 ∧ (1 - of (N 0)).rank + (1 - of (N 1)).rank ≤ n})
    ((isCompact_closedBall 0 1).totallyBounded.subset fun _ h => mem_closedBall_zero_iff.2 h.1) δ p
  obtain ⟨t, rfl⟩ := f.exists_finset_coe
  obtain ⟨r, l, c, p, k⟩ := s.1
  obtain ⟨d, q, K⟩ := Roots.exists_le_norm ℂ_[ℓ] (C := ⟨c, p.le⟩) p
  obtain ⟨R, l, H⟩ := Shtuka.exists_bounded Cl n q l e
  refine ⟨t, T, {z | ‖z.entry‖ ≤ R ∧ c ≤ ‖log z.base‖}, ⟨R, l, c, p, fun _ => id⟩, fun z m => or_iff_not_imp_left.2 fun h => ?_⟩
  refine (H z (s.log_ne m) ⟨K _ ((k z m).2.trans z.base.nnnorm_log_le), (k z m).1⟩ fun A => ?_).imp fun γ h => ⟨h, by simpa using (k z m).2⟩
  contrapose! h
  obtain ⟨f, b, i⟩ := exists_projector A
  let E := of fun i => f (Pi.single i 1)
  have a (u) (m : u ∈ A) : u ᵥ* (1 - E) = 0 := by
    rw [vecMul_sub, vecMul_one, sub_eq_zero, vecMul_eq_sum]; conv_lhs => rw [← i u m, pi_eq_sum_univ' u]
    simp [E]; rfl
  have x (i j) : ‖E i j‖ ≤ 1 := (norm_le_pi_norm _ j).trans ((b _).1.trans (by simp [Pi.norm_single]))
  have y (i j) : ‖(1 - E) i j‖ ≤ 1 := norm_sub_le' (by rw [one_apply]; split <;> simp) (x i j)
  obtain ⟨N, M, d⟩ := Set.mem_iUnion₂.1 <| @C ![fun j i => (1 - E) i j, fun i j => E i j] ⟨by
    simp only [pi_norm_le_iff_of_nonempty, Fin.forall_fin_two]; exact ⟨fun _ _ => y .., x⟩, sub_add_cancel 1 E, by
    change (1 - (1 - E)ᵀ).rank + (1 - E).rank ≤ n
    simpa using rank_add_rank_le_card_of_mul_eq_zero (A := E) (B := 1 - E) (funext fun i => a _ (b _).2)⟩
  simp only [Metric.mem_ball, dist_pi_lt_iff ‹0 < δ›] at d
  refine ⟨N, M, fun k j => ?_⟩
  rw [← sub_add_cancel (N k j) (![fun j i => (1 - E) i j, fun i j => E i j] k j)]
  refine (z.wall_add_le ..).trans (max_le (D (by rw [dist_zero_right, ← dist_eq_norm', dist_pi_lt_iff ‹0 < δ›]; exact d k j) z m k) (le_of_lt ?_))
  fin_cases k
  exacts [h.1 _ ((pi_norm_le_iff_of_nonempty _).2 (y · j)) fun u m => congrFun (a u m) j, h.2 _ (b _).2 ((pi_norm_le_iff_of_nonempty _).2 (x j))]

theorem Steady.good_div (s : Steady U) {k l} (p : Above U (·.wall k l)) : Above U (fun z => (z.wall k l)⁻¹) ∧ ∀ᶠ ε in 𝓝[>] 0, GoodWeight U ε (fun z => (z.wall k l)⁻¹) ∧
    ∀ (q : ℚ) a, ε ≤ pw q → ‖a‖ ≤ 1 → GoodWeight U ε fun z => max (pw q) (z.wall k a) / z.wall k l := by
  have E {z} (m : z ∈ U) (a) := z.wall_eq (s.log_ne m) k a
  obtain ⟨C, b⟩ := s.leg_le k (algebraMap _ _ ∘ l)
  obtain ⟨r, -, R⟩ := exists_negPower_between (a := 0) (b := (C + 1)⁻¹) (by simp)
  replace R (z) (m : z ∈ U) : pw r ≤ (z.wall k l)⁻¹ := R.le.trans <| inv_anti₀ (p.pos m) <| le_add_right <| ((E m l).trans (Roots.nnnorm_sharp _)).trans_le <|
    Valuation.map_sum_le _ fun j _ => (map_mul ..).trans_le (mul_le_of_le_of_le_one (b z m j) (z.leg_vector_le (s.log_ne m) k j))
  have A : Above U _ := ⟨_, negPower_pos r, R⟩
  obtain ⟨c, o, L⟩ := p
  have I {a : Fin n → ℚ_[ℓ]} (h : ‖a‖ ≤ 1) {z} (m : z ∈ U) (j) : (z.side k).leg ((algebraMap _ _ ∘ a) j) ≤ 1 := by
    have := z.side_ne (s.log_ne m) k
    exact (Roots.leg_algebraMap this _).trans_le (NNReal.rpow_le_one ((norm_le_pi_norm a j).trans h) (Roots.size_pos this).le)
  use A; filter_upwards [s.eventually_leg k (algebraMap _ _ ∘ l) (mul_pos (negPower_pos 1) o), Ioo_mem_nhdsGT (mul_pos (negPower_pos r) o)] with ε B e
  replace B (z) (m : z ∈ U) := And.intro ((L z m).trans (E m l).le) (B z m)
  have H : GoodWeight U ε fun z => (z.wall k l)⁻¹ := (GoodWeight.finsetSup (s := univ) fun j _ =>
    (GoodWeight.pw r).ratio s (.const (negPower_pos _)) (a := algebraMap ℚ_[ℓ] _ ∘ Pi.single j 1) o B fun z m i => by
      grw [I (by simp [Pi.norm_single]) m, ← (B z m).1, e.2, mul_one]).congr s.2 fun z m => by
    refine sup_sup.trans ?_; simp only [nnnorm_div, ← E m]
    rw [sup_const univ_nonempty, ← NNReal.finset_sup_div, z.sup_wall (s.log_ne m)]; simpa using R z m
  refine ⟨H, fun q a h i => (((GoodWeight.pw q).mul H).ratio s (.mul (.const (negPower_pos _)) A) (a := algebraMap ℚ_[ℓ] _ ∘ a) o B fun z m j => ?_).congr s.2 fun z m => ?_⟩
  · grw [I i m, ← E m]; simpa [(o.trans_le (L z m)).ne']
  · simp [← E m, div_eq_mul_inv, max_mul]

variable (U ε) in
structure IsCutoff (H h : Pt n → ℝ≥0) : Prop where
  good : GoodWeight U ε H
  lower : ∃ δ, GoodWeight U δ h
  above : Above U h
  le : h ≤ H
  proper : ∃ B, Bounded B ∧ ∀ z ∈ U, pw 1 * H z < h z → ∃ γ : SL(n, ℚ_[ℓ]), γ • z ∈ B
  thin (𝒰 : Ultrafilter (Pt n)) : U ∈ 𝒰 → (∀ᶠ z in 𝒰, h z < H z) → ∃ᶠ S in readingsFilter U ε, S.F = 𝒰.1 ∧
    ∀ r (t : Fin r → Pt n → ℂ_[ℓ]), (∀ i, t i ∈ S.R) → Free (𝒰 : Filter _) t → r < n

theorem Steady.exists_cutoff (s : Steady U) {l : Fin 2 → Fin n → ℚ_[ℓ]} (p : ∀ k, Above U (·.wall k (l k))) (b : Bounded Y) :
    ∃ᶠ ε in 𝓝[>] 0, ∃ H h, IsCutoff U ε H h ∧ Y.EqOn H h := by
  choose A G using fun k => s.good_div (p k)
  obtain ⟨a, o, Y⟩ := b.admissible
  refine frequently_iff.2 fun {T} m => ?_
  obtain ⟨δ, d, D⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (inter_mem m (inter_mem (eventually_all.2 G) (Ioo_mem_nhdsGT (lt_min o one_pos))))
  obtain ⟨q, -, Q⟩ := exists_negPower_between (a := 0) d
  obtain ⟨t, N, B, b, C⟩ := s.exists_net (negPower_pos (q + 1 : ℚ))
  let w (z : Pt n) := (z.wall 0 (l 0))⁻¹ * (z.wall 1 (l 1))⁻¹
  let d (N : Fin 2 → Fin n → Fin n → ℚ_[ℓ]) (z : Pt n) := univ.sup fun p : _ × _ => z.wall p.1 (N p.1 p.2)
  let H (r : ℚ) := ∏ N ∈ t, fun z => max (pw r) (d N z) * w z
  have g {r : ℚ} (h : q ≤ r) : GoodWeight U (pw r) (H r) := .prod fun M m => by
    have G := (D ⟨negPower_pos r, (negPower_anti (mod_cast h)).trans_lt Q⟩).2.1
    refine (GoodWeight.finsetSup (s := univ) fun (p : _ × _) _ => ((G p.1).2 r (M p.1 p.2) le_rfl
      (((norm_le_pi_norm _ p.2).trans (norm_le_pi_norm M p.1)).trans (N M m).1)).mul (G p.1.rev).1).congr s.2 fun z _ => ?_
    have (k : Fin 2) (x) : x / z.wall k (l k) * (z.wall k.rev (l k.rev))⁻¹ = x * w z := by fin_cases k <;> simp [w, Fin.rev] <;> ring
    simp only [Pi.mul_apply, this, ← NNReal.finset_sup_mul]; congr 1; exact sup_sup.trans (by rw [sup_const univ_nonempty])
  have L : pw (q + 1 : ℚ) ≤ pw q := by simp
  obtain ⟨m, -, -, k⟩ := D ⟨negPower_pos q, Q⟩
  rw [lt_min_iff] at k
  have E {z} (h : ∀ N ∈ t, ∃ k j, pw q ≤ z.wall k (N k j)) : H q z = H (q + 1) z := by
    simp only [H, Finset.prod_apply]; refine prod_congr rfl fun N m => ?_
    obtain ⟨k, j, h⟩ := h N m
    have : pw q ≤ d N z := le_sup_of_le (mem_univ (k, j)) h
    rw [max_eq_right this, max_eq_right (L.trans this)]
  refine ⟨_, m, H q, H (q + 1), ⟨g le_rfl, ⟨_, g (by simp)⟩, prod_induction _ (Above U) (fun _ _ => .mul) (.const one_pos) fun _ _ =>
    .mul ⟨_, negPower_pos _, fun _ _ => le_sup_left⟩ ((A 0).mul (A 1)), prod_le_prod fun _ _ _ => by grw [L], ⟨B, b, fun z m h => (C z m).resolve_left fun ⟨M, x, y⟩ => h.not_ge ?_⟩,
    fun 𝒰 u h => ?_⟩, fun z m => E fun M x => (Y z m M (N M x).1 (N M x).2.1).imp fun _ => .imp fun _ => k.1.le.trans⟩
  · classical
    simp only [H, Finset.prod_apply]; simp only [← mul_prod_erase t _ x, ← mul_assoc]
    gcongr ?_ * _ * ∏ _ ∈ _, max ?_ _ * _
    grw [max_eq_left (Finset.sup_le fun _ _ => y ..), ← le_max_left]; simp [pw_add, mul_comm]
  obtain ⟨M, x, y⟩ := (𝒰.eventually_exists_mem_iff t.finite_toSet (P := fun N z => ∀ k j, z.wall k (N k j) < pw q)).1 <| h.mono fun z h => by contrapose! h; exact (E h).le
  exact s.frequently_readings_lt_of_free u (P := fun k => 1 - of (M k)) (N M x).2.2 k.2.le (by simpa only [sub_sub_cancel] using! y)

end SteinbergForms.Leaf
