import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.JetInvariance
import Gln.GaussianModel.SteinbergForms.Leaf.Hartogs.Runge
import Gln.GaussianModel.SteinbergForms.Leaf.Hartogs.NarrowFrame
import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.FractionConstruction

noncomputable section
namespace SteinbergForms.Filling.Cells
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] (L : Setting K (m + 1) Γ G)

omit [SteinbergRankThree.Datum] in
theorem exists_perm_into {R S T : Set Site} (c : S.Countable) (l : R ⊆ T) (t : T.Countable) (i : (T \ R).Infinite) :
    ∃ p : Equiv.Perm Site, (∀ s ∈ R, p s = s) ∧ p '' S ⊆ T := by
  obtain ⟨Q, q, j, d⟩ := Stage.exists_room (c.union t)
  obtain ⟨f, a⟩ := Stage.exists_swap (S := S \ R) (c.mono sdiff_subset) q j (d.mono_left (by grind))
  obtain ⟨g, b⟩ := Stage.exists_swap q (t.mono sdiff_subset) i (d.symm.mono_right (by grind))
  have F {S Z g} (h : Stage.Swap S Z g) {s} (a : s ∉ S) (b : s ∉ Z) : g s = s := h.fix s a fun m => b (h.invol s ▸ h.maps _ m)
  have E (s) (m : s ∈ R) : (g * f) s = s := by
    have := d.notMem_of_mem_left (.inr (l m))
    rw [Equiv.Perm.mul_apply, F a (·.2 m) this, F b this (·.2 m)]
  exact ⟨_, E, image_subset_iff.2 fun s m => (em (s ∈ R)).elim (fun k => mem_preimage.2 ((E s k).symm ▸ l k)) fun k => (b.maps _ (a.maps s ⟨m, k⟩)).1⟩

theorem exists_onto (two : 2 ≤ m) {l : Fin 2 → Fin (m + 1) → ℚ_[ℓ]} (ne : ∀ k, l k ≠ 0) {U Y₀ : Set (Pt (m + 1))} (s : Steady U) (b : Leaf.Bounded Y₀) {r : ℝ} (o : 0 < r)
    {d : ℝ≥0} (d0 : 0 < d) (M : ℕ) : ∃ C ≥ (0 : ℝ), ∃ O ∈ 𝓝 (1 : G), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ δ : ℝ, ∀ P : CellParameters G, P.radius = r → P.leaves.supp ⊆ O → 4 * P.loss + C * ε ≤ δ →
      ∀ᶠ S in thin, ∀ Y ⊆ Y₀, ∀ (D : Discs S) (A B : Annulus) (μ : ℚ) (ν : ℝ) W (β : Pt (m + 1) → ℝ≥0), 0 < μ → 0 < ν → (∀ k, (k, l k) ∈ W) → B.holes.card ≤ M →
        (∀ z, z.base ∈ A.set 0 → z ∈ U) → B.set 0 ⊆ A.set ν → (∀ y ∈ Y, ∀ z, z.base ∈ A.set 0 → Leaf.pw P.loss * D.weight ((1 - P.err) * D.order P) y z ≤ β z) →
        (∀ z, z.base ∈ B.set 0 → β z ≤ Leaf.pw (δ + 1 - μ * M)) → Leaf.Bounded (⋃ y ∈ Y, S.tube y P.loss D.outer) →
        (∀ y ∈ Y, S.tube y P.loss D.outer ⊆ B.zone (2 * μ) W d) → ∀ Ω, A.Inner ν W Ω → ∀ θ : ℝ, ∀ η > 0,
        ∀ R, R.Countable → L.sites ⊆ R → (R \ L.sites).Infinite → ∃ T : L.Fun, T.On R ∧ T.IsSection Ω θ ∧
          T.IsBoundedByPow univ Ω (fun z => β z * (d * d / (z.wall 0 (l 0) * z.wall 1 (l 1))) ^ ε) ∧
          ∀ Z ρ x, x.2 ∈ Y → ∀ c : Cell L P D Z ρ x, (δ - (4 * P.loss + C * ε)) * c.core.rank ≤ (c.read T).len δ + η := by
  obtain ⟨C, O, u, runge⟩ := L.runge (by omega) l s b o
  obtain ⟨k, kC⟩ := exists_nat_negPower_le (c := d * d / (C + 1)) (by positivity)
  replace kC : Leaf.pw k * C ≤ d * d := (mul_le_mul_right le_self_add _).trans ((le_div_iff₀ (by positivity)).1 kC)
  obtain ⟨e, e0, reader⟩ := L.exists_operator_narrow_sections_le two M
  refine ⟨k, k.cast_nonneg, O, u, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT e0]; rintro ε ⟨ε0, εe⟩ δ P rfl sO le
  have loss := P.loss_pos
  obtain ⟨r, r0, runge⟩ := runge (δ / ε) (div_nonneg (le_trans (by positivity) le) ε0.le) d d0
  filter_upwards [eventually_thin (p := fun S => ∀ z ∈ Y₀, ∀ s, ∀ z' ∈ shell S.level z s, apart z z' ≤ r) ((shell_small b.tame r0).mono fun _ h => .of_forall fun _ => .of_forall fun _ => h)]
    with S small Y YY D A B μ ν W β μ0 ν0 sides holes AU BA low up bd tube Ω ⟨bΩ, c, c0, iΩ⟩ θ η η0 R cR sR iR
  let v : Vertex m := ⟨1, 0, 0, 1, one_pos⟩
  let E : Divisor (m + 1) := .single ⟨0, l 0, ne 0⟩ ε + .single ⟨1, l 1, ne 1⟩ ε
  obtain ⟨V, θ', ρ, ⟨bV, c', c1, iV⟩, bdd, ctl⟩ := reader v E (by simp [Fin.forall_fin_two, E, Divisor.deg, ε0.le, εe]) B μ W _ holes (mod_cast μ0)
    ⟨fun k => ⟨_, sides k⟩, fun w h => by classical grind [Finsupp.add_apply]⟩ ⟨bd, d, d0, iUnion₂_subset tube⟩
    (Leaf.pw (δ + 1 - μ * M) * (d * d) ^ ε) (mul_pos (negPower_pos _) (by positivity))
  have bound {z : Pt (m + 1)} {c} (h : z ∈ B.zone 0 W c) : (d * d) ^ ε * v.bound E 0 z = (d * d / (z.wall 0 (l 0) * z.wall 1 (l 1))) ^ ε := by
    have this (k) : v.metric k z = 1 := by
      have e (i) : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ_[ℓ]) i = Pi.single i 1 := funext fun _ => Matrix.one_eq_pi_single
      simpa [Vertex.metric, v, e] using z.sup_wall (s.log_ne (AU z (A.zone_mono (W := ∅) (c := 0) ν0.le le_rfl ⟨BA h.1, by simp⟩).1)) k
    rw [Vertex.bound, Finsupp.prod_add_index_of_disjoint (by simp [ε0.ne'])]; simp [this, div_eq_mul_inv, NNReal.mul_rpow, mul_comm]
  let F : AddSubmonoid L.Fun := ⟨⟨{T | T.IsSection (Ω ∪ V) (max θ θ') ∧ T.IsBoundedByPow univ (Ω ∪ V) fun z => β z * (d * d / (z.wall 0 (l 0) * z.wall 1 (l 1))) ^ ε},
    fun a b => ⟨a.1.add b.1, a.2.add b.2⟩⟩, .zero, .zero⟩
  have mul (φ) (h : φ ∈ F) (x : Bop K) (k : ‖x‖ ≤ 1) : op x • φ ∈ F := ⟨h.1.smul (by rwa [sub_self, negPower_zero]), h.2.integral k⟩
  obtain ⟨t, bdd⟩ := bdd (Leaf.pw (δ + 1 - μ * M) * (d * d / (c' * c')) ^ ε)
  obtain ⟨T, hT, great⟩ := Narrow.exists_greatest mul (fun φ h => bdd φ (h.2.mono le_top le_sup_right fun z i => by
    grw [up z (iV i).1, ← (iV i).2 _ (sides 0), ← (iV i).2 _ (sides 1)]; exact mul_pos c1 (c1.trans_le ((iV i).2 _ (sides 1))))) (half_pos η0)
  obtain ⟨_, cT, on⟩ := T.exists_on
  obtain ⟨f, fix, maps⟩ := exists_perm_into cT sR cR iR
  have copy {φ} : (L.copy f fix).map φ ∈ F ↔ φ ∈ F := and_congr (isSection_copy fix) (le_copy fix)
  refine ⟨(L.copy f fix).map T, ((L.copy f fix).on_iff.2 on).mono (maps.trans le_sup_left), (copy.2 hT).1.mono le_sup_left le_sup_left, (copy.2 hT).2.subset le_sup_left, fun Z _ x y X => ?_⟩
  have p : 0 < min (min c c') d := by positivity
  have into {c} : B.zone 0 W c ⊆ A.zone ν W c := fun _ h => ⟨BA h.1, h.2⟩
  have tB := (tube _ y).trans (B.zone_mono (ν := 0) (by positivity) le_rfl)
  have order : 0 < (1 - P.err) * D.order P := mul_pos (sub_pos.2 P.err_mem.2)
    (div_pos (add_pos_of_nonneg_of_pos D.rise_nonneg P.depth_pos) (Real.logb_pos ell_gt ((one_lt_div D.inner_pos).2 D.inner_lt)))
  have all : Ω ∪ V ∪ S.tube x.2 P.loss D.outer ⊆ A.zone ν W (min (min c c') d) :=
    union_subset (union_subset (iΩ.trans (A.zone_mono le_rfl (by simp))) ((iV.trans into).trans (A.zone_mono le_rfl (by simp)))) ((tB.trans into).trans (A.zone_mono le_rfl (by simp)))
  obtain ⟨a, φ, sa, sec, bφ, near⟩ := runge A W _ _ ν (half_pos p) (half_lt_self p) ν0 sides (fun z h => AU z h.1)
    (fun z => Leaf.pw (-(3 * P.loss)) * D.weight ((1 - P.err) * D.order P) x.2 z) ((IsPeriod.const _).mul (((IsPeriod.const 1).sup ((IsPeriod.dist x.2.base).mul (.const D.outer.toNNReal⁻¹))).rpow order))
    ⟨_, negPower_pos _, fun z _ => le_mul_of_one_le_right' (NNReal.one_le_rpow le_sup_left order.le)⟩ _ (YY y) _ ((X.analytic _).smul _) (X.core_le.subset fun _ => And.right) x.1 _
    ((bΩ.union bV).union (bd.subset (subset_iUnion₂ (s := fun y _ => S.tube y P.loss D.outer) _ y))) all (max θ θ') ε ε0 _ (half_pos η0)
  have hφ : op (Bop.power K (4 * P.loss + k * ε)).1 • φ ∈ F := ⟨(sec.mono le_sup_left le_rfl).smul (by simp [Narrow.nn_power]; positivity), (bφ.smul _).mono le_top le_sup_left fun z i => by
    grw [Narrow.nn_power, ← low _ y z (A.zone_mono ν0.le le_rfl (all (.inl i))).1, ← kC, mul_div_assoc, NNReal.mul_rpow, negPower_rpow,
      show 4 * P.loss = 3 * P.loss + P.loss by ring, pw_add, pw_add, negPower_neg]
    apply le_of_eq; have := negPower_pos (3 * P.loss); field_simp⟩
  obtain ⟨ψ, eq⟩ := (L.copy f fix).map.surjective (op (Bop.power K (4 * P.loss + k * ε)).1 • φ)
  rw [← eq, copy] at hφ
  obtain ⟨a', w, sb, int, deep⟩ := great _ hφ
  have ⟨h₁, h₂⟩ := And.intro (mul _ hφ _ sb.1) (mul _ hT _ int)
  have R : Deep δ (X.read ((L.copy f fix).map (op a' • ψ - op w • T))) := X.deep <| (le_copy fix).2 <|
    (ctl _ ((h₁.2.sub h₂.2).mono le_top le_sup_right fun z i => by grw [mul_assoc, bound (iV i), up z (iV i).1]) ((h₁.1.sub h₂.1).mono le_sup_right le_sup_right) deep).mono
      le_top (subset_iUnion₂ (s := fun y _ => S.tube y P.loss D.outer) _ y) fun z i => by
        rw [← mul_assoc, ← pw_add, mul_assoc, bound (tB i)]
        exact mul_le_of_le_of_le_one (negPower_anti (by linarith)) (NNReal.rpow_le_one (div_le_one_of_le₀ (mul_le_mul' ((tB i).2 _ (sides 0)) ((tB i).2 _ (sides 1))) zero_le) ε0.le)
  rw [map_sub (L.copy f fix).map, Transport.smul, Transport.smul, eq] at R
  replace sb := sb.perm f; replace int := deep_zero_iff.1 ((deep_zero_iff.2 int).perm f)
  generalize f • a' = a', f • w = w, (L.copy f fix).map T = T at R sb int ⊢
  have N : Deep (-(3 * P.loss) + δ) (X.read (φ - op a • op X.core • X.lift)) := X.deep <| near.mono (inter_subset_left.trans (smul_set_mono sO))
    (fun z i => ⟨.inr i, small _ (YY y) _ z i.1, fun k => (tB i).2 _ (sides k)⟩) fun z i => by simp [Discs.weight_eq i.2, pw_add, ε0.ne']
  replace N : Deep δ (X.core * (Bop.power K (4 * P.loss + k * ε)).1 * (a * a') - X.read T * w) :=
    (R.sub ((N.mul (.power (4 * P.loss + k * ε)) le_rfl).mul (deep_zero_iff.2 sb.1) (by linarith [show 0 ≤ k * ε by positivity]))).of_eq <| by
      simp [X.read_lift, ← mul_assoc X.jets, X.jets_core, sub_mul, mul_assoc, ((on_power (K := K) ∅ _).central a).left_comm]
  have := (sa.mul sb).le_len_mul (X.core * (Bop.power K (4 * P.loss + k * ε)).1) δ
  grw [len_le_add δ (_ * (a * a')) (X.read T * w), N.len, (deep_zero_iff.2 int).len_mul_right (t := δ) _] at this
  have J := (Deep.power_inv (4 * P.loss + k * ε)).len_mul_right (X.core * (Bop.power K (4 * P.loss + k * ε)).1) (t := δ) (θ := δ - (4 * P.loss + k * ε))
  rw [Units.mul_inv_cancel_right, X.proj_core.len (by linarith)] at J; linarith

end SteinbergForms.Filling.Cells
