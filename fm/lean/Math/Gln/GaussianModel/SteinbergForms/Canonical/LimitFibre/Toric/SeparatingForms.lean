import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Toric.CornerInjectivity
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Connectedness.NonSplitting

noncomputable section
namespace SteinbergForms.Canonical.Limit
open GaussianFoundations Maass RankTwoForms ValuedField Filling Filter Topology
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open scoped MatrixGroups
variable [SteinbergRankThree.Datum] {n q : ℕ} [n.AtLeastTwo] [NeZero q] {G : Type} [Group G]

theorem gauss_length {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {T : Y.Toric G} {R k σ} (h : T.Peaks q R k σ) (p : 0 < R) {w : ℝ} (pw : 0 < w)
    (int : Y.Integral (w • Divisor.term q k) σ) : 1 ≤ Y.gauss.length 0 1 σ := by
  obtain ⟨g, -, o⟩ := Y.exists_perm_off (a := Empty.elim) (b := fun _ : Unit => σ) Y.countable nofun nofun fun _ => ⟨_, int.mem⟩
  have z (ρ x : ℝ) : (T.vertex 1 fun _ i => if i = k then 0 else ρ).height (x • Divisor.term q k) = 0 := by
    have z (j x) : (T.vertex 1 fun _ i => if i = k then 0 else ρ).height (.single (.coord j k) x) = 0 := by
      rw [← Finsupp.smul_single_one, map_smul, ← one_smul SL(n, ℚ_[ℓ]) (Wall.coord _ _), T.height_eq]; simp
    simp only [map_smul, Divisor.term, map_add, z]; simp
  have pq := NeZero.pos q
  refine ge_of_tendsto (x := 𝓝[>] 0) (f := fun ε : ℝ => ((1 + ε) * (1 + ε)) ^ (n - 1) * (Y.gauss.length 0 1 σ + ε))
    (.mono_left (Continuous.tendsto' (by fun_prop) _ _ (by simp)) nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun ε (e : 0 < ε) => ?_)
  obtain ⟨x, px, ex⟩ : ∃ x > 0, ε * x = w := ⟨w / ε, by positivity, by field_simp⟩
  obtain ⟨ρ, pos, a, b⟩ : ∃ ρ > 0, ρ ≤ R ∧ ρ ≤ ε / (x * q + x) := ⟨R ⊓ ε / (x * q + x), by positivity, by simp⟩
  have H {ρ} (p : 0 ≤ ρ) (l : ρ ≤ R) : (T.vertex 1 fun _ i => if i = k then 0 else ρ).Integral (((1 + ε) * x) • Divisor.term q k - x • Divisor.term q k) (g • σ) := by
    rw [← sub_smul, show (1 + ε) * x - x = w by linarith]
    exact ((T.vertex 1 _).vanishes_iff_ae (t := 0) int.mem |>.2 (by simpa only [z, sub_zero, Bop.deep_iff] using (h.deep (r := fun _ i => if i = k then 0 else ρ)
      (fun _ _ => by split <;> simp [abs_of_nonneg p, l, p.trans l]) (by simp) fun _ => by positivity))).integral.perm g
  have u := (T.vertex 1 _).le_len_act (H pos.le a) (o ()) 1; have v := (T.vertex 1 _).len_act_le (H le_rfl p.le) (o ()) (ε + 1)
  rw [Frames.List.depth_perm, Frames.List.depth, ← sub_smul, z, neg_zero, sub_zero] at u v
  simp only [ite_self] at v; rw [h.unit ⟨pos, a⟩, ← len_twist ε _ _ (((T.vertex 1 _).act_le_lattice (H pos.le a) (o ())).trans_within (within_twist 1 _))] at u
  have := u.trans (le_trans (len_mono (by
    grw [lattice_le T (r' := fun _ _ => 0) (B := ρ) (t := -ε) (by simp [Pi.le_def, px, px.le]) (fun _ _ => by split <;> simp [pos.le])
      (by simpa using (le_div_iff₀' (by positivity)).1 b)]; simp) (by
    grw [lattice_le T (D := ((1 + ε) * x) • Divisor.term q k) (r := fun _ _ => 0) (r' := fun _ i => if i = k then 0 else ρ) (B := 0) (t := 0) (Divisor.deg_nonneg
      (smul_nonneg (by positivity) (add_nonneg (by simp) (by simp)))) (fun _ _ => by split <;> simp [pos.le]) (by simp)]; simp [add_comm])
    (by simpa only [ite_self] using ((T.vertex 1 _).act_le_lattice (H le_rfl p.le) (o ())).trans_within (within_twist (ε + 1) _))) v)
  have w : Y.gauss.length 0 (ε + 1) σ ≤ Y.gauss.length 0 1 σ + ε := by simpa [abs_of_pos e, add_comm] using le_of_abs_le (Y.gauss.abs_length_sub_le 0 (ε + 1) 0 1 σ)
  have vol {x : ℝ} (p : 0 < x) : rk (Y.frame (x • Divisor.term q k)) = Y.unit * (x * q * x) ^ (n - 1) := by simp [Y.rk_frame, Divisor.volume, p, p.le]
  erw [T.vertex_zero] at this; grw [w, vol px, vol (by positivity)] at this
  exacts [le_of_mul_le_mul_left (this.trans_eq (by simp only [mul_pow]; ring)) (by have := Y.unit_pos; positivity), rk_nonneg _]

variable {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ} {V : ValuedProd 𝒰 K M} {𝒴 : Sequence n V} (L : 𝒴.Limit)
  {Z : ∀ i, (𝒴.Y i).Pt → Bool} {S : Set Site} {c t : ℝ}

theorem _root_.SteinbergForms.Canonical.Goes.sum {J : Type} (s : Finset J) {a : J → ∀ i, Bop (K i)} {b : J → _} (h : ∀ j, Goes V (a j) (b j)) : Goes V (∑ j ∈ s, a j) (∑ j ∈ s, b j) :=
  s.sum_hom_rel (r := Goes V) .zero fun j _ _ => (h j).add

theorem exists_integral {D} {a : 𝒴.Fun} (z : ∀ i, (𝒴.Y i).gauss.height D = 0) (h : ∀ i, (𝒴.Y i).Integral D (a i) ∧ Off S (a i)) :
    ∃ f, L.gauss.Integral D f ∧ Off S f ∧ ∀ᶠ x in L.large, Goes V (fun i => a i (L.pt x i)) (f x) := by
  have d (i) : ∀ᶠ y in (𝒴.Y i).gauss.mean.ae, Deep (0 * M i) (a i y) := (Fibre.integral_iff.2 (h i).1).vanishes.ae.mono fun _ l => Bop.deep_iff.2 (by simpa [z] using l)
  obtain ⟨f, m, p, k⟩ := L.exists_form (.of_mem (h · |>.1.mem) d) (h · |>.2)
  refine ⟨f, ((L.gauss.vanishes_iff_ae (t := 0) m).2 ?_).integral, p, k⟩
  filter_upwards [L.gauss.ae_le k, L.ae_of d] with x k d
  simpa [L.height_eq] using Bop.deep_iff.1 (k.deep 𝒴.scaled d)

theorem _root_.SteinbergForms.Canonical.Sequence.Limit.exists_corner {𝒯 : ∀ i, (𝒴.Y i).Toric G} (pc : 0 < c) (cS : S.Countable) (le : L.sites ⊆ S)
    (sep : ∀ i, (𝒯 i).Separated (Z i) q (c * M i)) (pt : 0 < t) : letI w := (2 * (t / c)) • ![(q : ℝ), 1]
    ∃ s : Bool → _, (∀ p, L.Integral (.std n w) (s p) ∧ Off S (s p) ∧ L.Low (if L.side Z · = p then t else 0) (s p)) ∧
      (∀ θ ≥ 0, L.gauss.length 0 θ (s true + s false) = θ) ∧ Inverts L.toFibre w (s true + s false) := by
  have pM := 𝒴.scaled.pos; have pq := NeZero.pos q
  obtain ⟨ε, pε, e⟩ : ∃ ε > 0, t / c = (2 : ℕ) * ε := ⟨t / c / 2, by positivity, by ring⟩
  have std (x : ℝ) : Divisor.std n (x • ![(q : ℝ), 1]) = x • Divisor.term q 0 := by rw [map_smul]; congr 1; simp [Divisor.std_apply, Divisor.term]
  have zero (i) (x : ℝ) (l) : (𝒴.Y i).gauss.height (x • Divisor.term q l) = 0 := by rw [map_smul]; simp [Divisor.term, height_single]
  have sub (i) : (𝒴.Y i).sites ⊆ S := (Set.subset_iUnion _ i).trans (L.sites_eq ▸ le)
  choose s hs peak using fun i => (sep i).exists_off cS (δ := (2 : ℕ) * ε) (by positivity) 0
  have int (i) := (hs i true).1.add (hs i false).1; have off (i) := (hs i true).2.1.add (hs i false).2.1
  choose a ha v using fun i => exists_relation (𝒯 i) le_rfl pε (mul_pos pc (pM i)) cS (sub i) (off i) (int i) (peak i)
  choose σ iσ oσ gσ using fun p => exists_integral L (zero · _ 0) fun i => ⟨(hs i p).1, (hs i p).2.1⟩
  choose b ib ob gb using fun m => exists_integral L (fun i => by cases m <;> simp only [Option.elim, map_sub, map_sum, zero] <;> simp) (ha · m)
  refine ⟨σ, fun p => ⟨Fibre.integral_iff.1 (by rw [std, e]; exact iσ p), oσ p, Sequence.Limit.Lim.low (fun i => by
      convert (hs i p).2.2 using 3; rw [← e]; field_simp) ⟨_, _, rfl, rfl, gσ p⟩⟩, fun θ p => ?_,
    (degree n q * ((2 : ℕ) * ε)) • ![(q : ℝ), 1], smul_nonneg (by positivity) (by simp [Pi.le_def]), ⟨ε, pε.le⟩, pε, ε / (n + 1) * (c / q) / 4 / 2, by positivity, _, inferInstance, b none,
      (b <| some ·), ⟨by rw [std, std, e]; exact ib none, (ob _).mono le⟩, fun m => ⟨(ob _).mono le, (Finset.mem_filter.1 m.2).2.2.2.imp fun l => And.imp_right fun h => ?_⟩, ?_⟩
  · refine tendsto_nhds_unique (L.tendsto_length (a := fun i => s i true + s i false) (L.gauss.ae_le (((gσ true).and (gσ false)).mono fun _ h => h.1.add h.2)) 0 θ)
      (tendsto_const_nhds.congr fun i => ?_)
    have x (s t) := (𝒴.Y i).gauss.lenIn_value s t (int i).mem ((off i).mono (sub i))
    have := Filling.Limit.lattice_eq_ball (Filling.Limit.deep_of_lenIn fun s => ((x s 0).trans ((𝒴.Y i).gauss.length_eq_zero
      (by simpa only [zero, sub_zero] using (Fibre.integral_iff.2 (int i)).vanishes.ae) s)).le)
      (le_antisymm ((lenIn_mem ..).2.trans (by simp)) ((gauss_length (peak i) (mul_pos pc (pM i)) (by positivity) (int i)).trans (x 0 1).ge))
    rw [← x, lenIn, this]; simp [len_ball_ball, mul_nonneg p (pM i).le, (pM i).ne']
  · refine ((L.gauss.vanishes_iff_ae (t := 0) (L.forms_mono ?_ (ib (some m)).mem)).2 (by simpa [L.height_eq] using (ib (some m)).vanishes.ae)).integral
    have nn (l : Fin n) : 0 ≤ Divisor.term q l := add_nonneg (by simp) (by simp)
    rw [std]; refine sub_le_sub_left (le_trans ?_ (Finset.single_le_sum (fun l _ => smul_nonneg (by positivity) (nn l)) (Finset.mem_univ l))) _
    rw [← Finsupp.smul_single_one]
    exact smul_le_smul (le_mul_of_one_le_left pε.le (Nat.one_le_cast.2 (by omega))) (le_add_of_nonneg_left (by simp)) pε.le (nn l)
  have m (m) := L.forms_mono (sub_le_self _ (by
    cases m; exacts [smul_nonneg (by positivity) (add_nonneg (by simp) (by simp)), Finset.sum_nonneg fun _ _ => smul_nonneg (by positivity) (add_nonneg (by simp) (by simp))])) (ib m).mem
  rw [std, L.gauss.vanishes_iff_ae (sub_mem (add_mem (L.mul_mem' (add_mem (iσ _).mem (iσ _).mem) (ib none).mem (add_sub_cancel ..)) (sum_mem fun _ _ => m _))
    (L.one_mem (smul_nonneg (by positivity) (add_nonneg (by simp) (by simp)))))]
  filter_upwards [L.gauss.ae_le ((eventually_all.2 gσ).and (eventually_all.2 gb)), L.ae_of fun i => (v i).ae] with x g l
  have := ((((g.1 true).add (g.1 false)).mul (g.2 none)).add (Goes.sum .univ fun m => g.2 (some m))).sub .one
  simpa [L.height_eq] using Bop.deep_iff.1 (this.deep 𝒴.scaled (t := ε / (n + 1) * (c / q) / 4 / 2) (l.mono fun i l => Bop.deep_iff.2 (by
    rw [zero] at l; convert l using 2; exacts [by simp, by ring])))

end SteinbergForms.Canonical.Limit
