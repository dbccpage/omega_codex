import Gln.GaussianModel.SteinbergForms.Deformation.Kernel.HasseJets
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.PointExponent
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Length.TriangularMatrices

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree.Half SteinbergRankThree.Lam IsUltrametricDist Length Matrix
open SteinbergRankThree (AdicField Bop ordOp Ordinary actOn Entries)
open MvPowerSeries (coeff)
open scoped NNReal Classical Kronecker

attribute [-instance] NumberField.IsCMField.starRing

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {P ι κ : Type} [Leaf P] [Fintype ι] [Fintype κ] {𝕜 : Coef} {z : P}
  {V : σ → Type} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] {η : ℝ}

theorem smallLat_eq (F : ι → Bop K) (θ) : smallLat F θ = (Bop.toMap (.of fun k (_ : Unit) => F k)).submodulePreimage (ball θ) := by
  ext x; simp [smallLat, mem_preact, ValuedField.mem_ball_iff (ι := ι), Bop.onMap_toMap_apply]

theorem jointLen_eq (F : ι → Bop K) (θ) : jointLen F θ = Bop.matLen (.of fun k (_ : Unit) => F k) θ := by
  have w := within_smallLat F θ
  rw [Bop.matLen, jointLen]
  rw [smallLat_eq] at w ⊢
  set a := Bop.toMap (.of fun k (_ : Unit) => F k)
  have k : a.submodulePreimage (ball θ) ⊔ sub a.ker = _ := sup_eq_left.2 (act_le_iff.1 (by rw [act_sub, le_bot_iff.1 (Lin.Map.image_le_iff.2 le_rfl : a.image a.ker ≤ ⊥)]; simp))
  rw [← k] at w ⊢
  rw [← len_act_act _ _ _ w]; exact len_congr_right (by ext; simp only [Lin.Sub.mem_inf, mem_act, mem_preact]; grind)

theorem tendsto_jointLen (F : ι → Bop K) : Tendsto (fun θ => jointLen F θ / θ) atTop (𝓝 (exc ⊤ (core (smallLat F 0)))) := by
  simpa only [jointLen_eq, Bop.matLen, smallLat_eq, core_preact, core_ball, span_act, span_ball, Lin.Map.rk_image] using
    tendsto_len_div_atTop ((Bop.toMap (.of fun k (_ : Unit) => F k)).act (ball 0)) (Bop.act_toMap_within _)

variable (K ι) in
include σ in
theorem exists_column {S : Set Site} (c : S.Countable) : ∃ (T : Finset Site) (E : ι → Bop K), ∃ w > (0 : ℝ), Disjoint S T ∧
    ∀ F : ι → Bop K, (∀ k, (F k).On (↑T)ᶜ) → ∀ θ, jointLen F θ = w * (∑ k, E k * F k).len θ := by
  obtain ⟨T, E, w, p, d, -, e⟩ := Bop.exists_squeeze K ι Unit c
  refine ⟨T, (E · ()), w, p, d, fun F h θ => .trans (jointLen_eq F θ) ((e (.of fun k _ => F k) (fun k _ => h k) θ).trans (by simp))⟩

theorem norm_le_of_rows (R : Chart V) {m : ι → ∀ i, Matrix (V i) (V i) Cl} {n : κ → ι → ∀ i, Matrix (V i) (V i) Cl} (o : ∀ k j, Ordinary (n k j))
    (h : ∀ᶠ i in σ.𝒰, ∀ u, (m · i u) ∈ Submodule.span 𝕜.int (.range fun p : κ × V i => (n p.1 · i p.2))) (x : ι → Bop K) (c : Bop K) {r : ℝ} (p : 0 ≤ r)
    (l : ∀ k, ‖(∑ j, ordOp K R (n k j) * x j) * c‖ ≤ r) : ‖(∑ j, ordOp K R (m j) * x j) * c‖ ≤ r := by
  simp only [Submodule.mem_span_range_iff_exists_fun, Classical.skolem] at h
  obtain ⟨q, h⟩ := skolem.1 h
  have int (k) : IsInt fun i => .of fun u v => (q i u (k, v)).1 := ⟨𝕜, .of_forall fun _ _ _ => Subtype.property _⟩
  have e (j) : ordOp K R (m j) = ∑ k, (ordOp K R fun i => .of fun u v => (q i u (k, v)).1) * ordOp K R (n k j) := by
    simp only [← SteinbergRankThree.ordOp_mul R (int _).ordinary (o _ j)]
    rw [← SteinbergRankThree.ordOp_sum _ fun k _ => (int k).ordinary.mul (o k j)]
    exact SteinbergRankThree.ordOp_congr _ (h.mono fun i h => Matrix.ext fun u v => by
      simpa [Fintype.sum_prod_type, Matrix.sum_apply, Matrix.mul_apply, Subring.smul_def] using congr($(h u) j v).symm)
  simp only [e, Finset.sum_mul, mul_assoc] at l ⊢
  rw [Finset.sum_comm]
  exact norm_sum_le_of_forall_le_of_nonneg p fun k _ => by grw [← Finset.mul_sum, norm_mul_le, (int k).norm_le, l, one_mul]

theorem eventually_at_hasse (Λ : Thin (Var P) η V) (p : 0 < η) (m : z ∈ region P 3) : ∀ᶠ 𝕜 : Coef in atTop, ∀ᶠ i in σ.𝒰, ∀ d w {μ : Type} (g : ι → μ → P → Cl)
    (N : Submodule 𝕜.int (ι → V i × μ → Cl)), (∀ j v, g j v ∈ Integral 𝕜 (region P 3)) →
      (∀ e ≠ 0, e.degree < η * σ.N i → ∀ w, (fun j v => (1 : Matrix (V i) (V i) Cl) w v.1 * hasse (d + e) (g j v.2) z) ∈ N) →
        ((fun j v => Λ.at 4 z i (hasse d (g j v.2)) w v.1) ∈ N ↔ (fun j v => (1 : Matrix (V i) (V i) Cl) w v.1 * hasse d (g j v.2) z) ∈ N) := by
  obtain ⟨𝕜₀, int⟩ := Λ.int
  refine (eventually_ge_atTop 𝕜₀).mono fun 𝕜 le => Λ.null.mono fun i null d w μ g N h k => ?_
  replace int (e) : Entries 𝕜.int (Λ.act i (.monomial e 1)) := by
    rw [MvPowerSeries.monomial_one_eq]
    exact (𝕜.int.matrix.comap (Λ.act i).toRingHom).prod_mem fun v _ => pow_mem (fun a b => ⟨le (int i v a b).1, (int i v a b).2⟩) _
  let S := Lam.Lists.lowJets P ⌈η * σ.N i⌉₊
  have mem {e} : e ∈ S ↔ e.degree < η * σ.N i := Lam.Lists.mem_lowJets.trans Nat.lt_ceil
  have sum (F) : Λ.act i F = ∑ e ∈ S, coeff e F • Λ.act i (.monomial e 1) := by
    have := null (F - ∑ e ∈ S, coeff e F • .monomial e 1) fun e l => by simp [MvPowerSeries.coeff_monomial, mem.2 l]
    rw [map_sub, map_sum, sub_eq_zero] at this
    exact this.trans (Finset.sum_congr rfl fun e _ => (Λ.act i).toLinearMap.map_smul ..)
  have : (fun j (v : V i × μ) => Λ.at 4 z i (hasse d (g j v.2)) w v.1) = ∑ e ∈ S, ∑ u, (⟨_, int e w u⟩ : 𝕜.int) • (∏ v, (d v + e v).choose (d v)) •
      fun j v => (1 : Matrix (V i) (V i) Cl) u v.1 * hasse (d + e) (g j v.2) z := by
    ext j v
    rw [Thin.at, sum]; simp only [Matrix.sum_apply, Finset.sum_apply]; refine Finset.sum_congr rfl fun e _ => ?_
    rw [MvPowerSeries.coeff_rescale, Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, coeff_hasse m (h ..)]
    simp [Subring.smul_def, Matrix.one_apply, mul_comm]
  rw [this, ← S.add_sum_erase (a := 0) _ (mem.2 (by simpa [p] using σ.N_pos i)), N.add_mem_iff_left (sum_mem fun e m => sum_mem fun u _ =>
    N.smul_mem _ (nsmul_mem (k e (Finset.ne_of_mem_erase m) (mem.1 (Finset.mem_of_mem_erase m)) u) _))]
  congr! 1; ext; simp only [Finset.sum_apply, Pi.smul_apply]; simp [Subring.smul_def, Matrix.one_apply]

theorem isLength_coefs {J : Jets K P} {s : J.Fun} {D n} (b : J.Bdd 5 0 s) (sh : Short n D) {c : ℝ} (c0 : 0 < c)
    (h : ∀ Θ ≥ 0, ∀ ε > 0, ∃ η > (0 : ℝ), ∃ n E, Short n E ∧ (∀ᶠ i in σ.𝒰, ∀ d ∈ D i, ∀ e : Var P →₀ ℕ, e.degree < η * σ.N i → d + e ∈ D i ∨ d + e ∈ E i) ∧
      ∀ z ∈ region P 3, ∀ θ ∈ Set.Icc 0 Θ, jointLen (coefs J n E z s) θ ≤ ε) (κ : ℝ) :
    IsLength K (region P 3) fun θ z => κ * θ - c * jointLen (coefs J n D z s) θ := fun Θ Θ0 ε ε0 => by
  obtain ⟨η, η0, n', E, sh', next, small⟩ := h Θ Θ0 (ε / c) (by positivity)
  obtain ⟨ι, _, g, x, 𝕜₀, int, near⟩ := exists_family b Θ
  replace int {𝕜} (l : 𝕜₀ ≤ 𝕜) (j i v) : g j i v ∈ Integral 𝕜 (region P 3) := ⟨(int j i v).1.mono l, fun z m => (int j i v).2 z (region_mono (by simp) m)⟩
  obtain ⟨S, cnt, lies⟩ := Site.exists_large (eventually_all.2 fun j => eventually_on (x j).val.graph)
  obtain ⟨T, U, w, w0, dis, pack⟩ := exists_column K (Var P → Fin n) (cnt.union J.chart.sites.countable_toSet)
  rw [Set.disjoint_union_left] at dis
  let mat {n} (D : σ → Finset (Var P →₀ ℕ)) (r : Var P → Fin n) (j z i) : Matrix _ _ Cl := .of fun u v => if block J r i u ∈ D i then hasse (block J r i u) (g j i v) z else 0
  have fn {n} (D) (r : Var P → Fin n) (j i u v) : (mat D r j · i u v) ∈ Integral 𝕜₀ (region P 3) := by
    simp only [mat, of_apply]; split_ifs
    exacts [⟨((int le_rfl ..).1.coeff_taylor _).mul (isFn_const (pow_mem (pow_mem (natCast_mem ..) _) _)), fun z m => hasse_le m (int le_rfl ..) _⟩, zero_mem _]
  refine ⟨⟨J.Idx, J.chart, (Var P → Fin n) × ι, Unit, fun p => mat D p.1 p.2, ⟨_, fun _ => fn _ _ _⟩, fun _ p => U p.1, fun _ p => x p.2⟩, T, 4, η, c * w, κ, 0,
    T.countable_toSet, η0, by positivity, fun {V} _ _ Λ R d off one z m θ le => ?_⟩
  let H (r : Var P → Fin n) := ∑ j, ordOp K (R.tens J.chart d) (actOn (Λ.at 4 z) (mat D r j)) * x j
  suffices |jointLen (coefs J n D z s) θ - jointLen H θ| ≤ ε / c by
    rw [pack H fun r => .sum fun j _ => ((SteinbergRankThree.on_ordOp ..).mono (by simpa using ⟨off.subset_compl_left, dis.2.subset_compl_right⟩)).mul
      (Bop.On.mono (lies j) dis.1.subset_compl_right), le_div_iff₀' c0, ← abs_of_pos c0, ← abs_mul] at this
    convert this using 2
    simp only [Test.len, Finset.univ_unique, Finset.sup_singleton, Fintype.sum_prod_type, H, Finset.mul_sum, mul_assoc, Bop.len]; ring
  have ord {n} (D) (r : Var P → Fin n) (j) : Ordinary (mat D r j z) := by
    obtain ⟨𝕜, l, has⟩ := ((eventually_ge_atTop 𝕜₀).and (Coef.eventually_has z)).exists
    exact IsInt.ordinary ⟨𝕜, .of_forall fun i u v => ⟨((fn D r j i u v).1.mono l).apply_mem has, (fn D r j i u v).2 z m⟩⟩
  have plain {n} (D) (r : Var P → Fin n) {c : Bop K} (o : ‖c‖ ≤ 1) :
      ‖(∑ j, ordOp K (R.tens J.chart d) (fun i => 1 ⊗ₖ mat D r j z i) * x j) * c‖ ≤ (ℓ : ℝ) ^ (-θ) ↔ ‖coefs J n D z s r * c‖ ≤ (ℓ : ℝ) ^ (-θ) := by
    have := near _ z 0 (isOper_jetOperator J m D (block J r)) fun u => .of_forall fun i f ⟨_, h⟩ => (nnnorm_jet_jetOperator_le_iff J).2 fun _ _ => by simpa using hasse_le m h _
    have k {a b : Bop K} (h : ‖a - b‖ ≤ (ℓ : ℝ) ^ (-Θ + 0)) (l : ‖b * c‖ ≤ (ℓ : ℝ) ^ (-θ)) : ‖a * c‖ ≤ (ℓ : ℝ) ^ (-θ) := by
      simpa [sub_mul] using (norm_add_le_max ((a - b) * c) _).trans (max_le (by
        grw [norm_mul_le, o, mul_one, h]; exact Real.rpow_le_rpow_of_exponent_le Bop.one_lt.le (by simpa using le.2)) l)
    simp only [reader, jet_poly] at this
    simp only [SteinbergRankThree.ordOp_kronecker _ _ d .one (ord ..), one, one_mul]
    exact ⟨k this, k ((norm_sub_rev ..).trans_le this)⟩
  obtain ⟨𝕜, ge, has, twist⟩ := ((eventually_ge_atTop 𝕜₀).and ((Coef.eventually_has z).and (eventually_at_hasse (ι := ι) Λ η0 m))).exists
  let row (i d w j) (v : V i × J.Idx i) := (1 : Matrix (V i) (V i) Cl) w v.1 * hasse d (g j i v.2) z
  have rows {n D} (sh : Short n D) : ∀ᶠ i in σ.𝒰, ∀ N : Submodule 𝕜.int (ι → V i × J.Idx i → Cl),
      ((∀ (r : Var P → Fin n) u, (fun j => (1 ⊗ₖ mat D r j z i) u) ∈ N) ↔ ∀ d ∈ D i, ∀ w, row i d w ∈ N) ∧
      ((∀ (r : Var P → Fin n) u, (fun j => actOn (Λ.at 4 z) (mat D r j) i u) ∈ N) ↔ ∀ d ∈ D i, ∀ w, (fun j v => Λ.at 4 z i (hasse d (g j i v.2)) w v.1) ∈ N) :=
    (sh.covers J).mono fun i cov N => by
      have k {A : _ → _ → _} {B : _ → _ → _} (e : ∀ (r : Var P → Fin n) (u : V i × _), A r u = if block J r i u.2 ∈ D i then B (block J r i u.2) u.1 else 0) :
          (∀ r u, A r u ∈ N) ↔ ∀ d ∈ D i, ∀ w, B d w ∈ N :=
        ⟨fun h d m w => by obtain ⟨r, u, rfl⟩ := cov d m; simpa [e, m] using h r (w, u), fun h r u => by rw [e]; split_ifs with m; exacts [h _ m _, zero_mem _]⟩
      constructor <;> refine k fun r u => ?_ <;> split_ifs with m <;> ext <;> simp [mat, row, actOn, m, Thin.at, taylor_const]
  have up : ∀ᶠ i in σ.𝒰, ∀ N : Submodule 𝕜.int _, (∀ d, d ∈ D i ∨ d ∈ E i → ∀ w, row i d w ∈ N) → ∀ (r : Var P → Fin n) u, (fun j => actOn (Λ.at 4 z) (mat D r j) i u) ∈ N := by
    filter_upwards [rows sh, twist, next] with i a t next N h
    exact (a N).2.2 fun d m w => (t d w _ N (int ge · i) fun e _ l => h _ (next d m e l)).2 (h d (.inl m) w)
  have ord' (r : Var P → Fin n) (j) : Ordinary (actOn (Λ.at 4 z) (mat D r j)) := IsInt.ordinary ⟨𝕜, up.mono fun i h u v => by
    simpa [Coef.mem_cube] using! (h (.pi .univ fun _ => 𝕜.cube _ 1) (fun d _ w j _ => Coef.mem_cube.2 fun v => by
      rw [norm_one]; exact mul_mem (Entries.one (S := 𝕜.int) w v.1) (show hasse d _ z ∈ 𝕜.int from
        ⟨mul_mem ((int ge j i v.2).1.coeff_mem has _) (pow_mem (pow_mem (natCast_mem ..) _) _), hasse_le m (int ge ..) _⟩)) r u j trivial |> Coef.mem_cube.1) v⟩
  have pos := Real.rpow_nonneg ell_pos_real.le (-θ)
  refine (abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (jointLen_le_add fun c o a b r => ?_), sub_le_iff_le_add'.2 (jointLen_le_add fun c o a b r => ?_)⟩).trans (small z m θ le)
  · refine (plain D r o).1 (norm_le_of_rows (𝕜 := 𝕜) _ (n := Sum.elim (fun r j => actOn (Λ.at 4 z) (mat (n := n) D r j)) fun r j i => 1 ⊗ₖ mat (n := n') E r j z i)
      (Sum.rec ord' fun r j => Ordinary.one.kronecker (ord ..)) ?_ x c pos (Sum.rec a fun r => (plain E r o).2 (b r)))
    filter_upwards [rows sh, rows sh', twist, next, sh] with i a b t next sh
    generalize e : Submodule.span 𝕜.int (M := ι → V i × J.Idx i → Cl) _ = N
    have mem := Set.range_subset_iff.1 (Submodule.span_le.1 e.le)
    refine (a N).1.2 (fun d => ?_) r
    induction d using (measure fun d : Var P →₀ ℕ => n * σ.N i - d.degree).wf.induction with | _ d ih
    refine fun m w => (t d w _ _ (int ge · i) fun e ne l => (next d m e l).elim (ih _ ?_) ((b _).1.1 (fun r u => mem (.inr r, u)) _)).1
      ((a _).2.1 (fun r u => mem (.inl r, u)) d m w)
    exact Nat.sub_lt_sub_left (sh d m) (by simpa [pos_iff_ne_zero, Finsupp.degree_eq_zero_iff])
  · refine norm_le_of_rows (𝕜 := 𝕜) _ (n := Sum.elim (fun r j i => 1 ⊗ₖ mat (n := n) D r j z i) fun r j i => 1 ⊗ₖ mat (n := n') E r j z i)
      (by rintro (_ | _) _ <;> exact Ordinary.one.kronecker (ord ..)) ?_ x c pos (Sum.rec (fun r => (plain D r o).2 (a r)) fun r => (plain E r o).2 (b r))
    filter_upwards [rows sh, rows sh', up] with i a b up
    generalize e : Submodule.span 𝕜.int (M := ι → V i × J.Idx i → Cl) _ = N
    have mem := Set.range_subset_iff.1 (Submodule.span_le.1 e.le)
    exact up N (fun d => Or.rec ((a _).1.1 (fun r u => mem (.inl r, u)) d) ((b _).1.1 (fun r u => mem (.inr r, u)) d)) r

end SteinbergForms.Deform
