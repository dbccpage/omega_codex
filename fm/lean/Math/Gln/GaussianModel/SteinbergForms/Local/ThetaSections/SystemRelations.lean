import Gln.GaussianModel.SteinbergForms.Local.ThetaSections.MonomialBases
import Gln.GaussianModel.SteinbergForms.Theta.Adic.MatrixConfigurations

noncomputable section
namespace SteinbergForms.Local.LocalThetaSections
open MvPowerSeries Abelian Filter Topology Maass SteinbergRankThree.Half
open SteinbergRankThree.Datum (ℓ)
open Fintype (card)
open Theta (Classes Monomials)
open scoped ComplexOrder Matrix
set_option linter.unusedSectionVars false

variable [SteinbergRankThree.Datum] {V ι κ J : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] [Fintype κ] [DecidableEq κ] {A : Torus V ι} [A.Algebraic] {num : Qbar →+* Cl} {E : Curve}
  {Λ Λ' Λ'' : Submodule ℤ V} [Λ.IsLattice ℚ] [Λ'.IsLattice ℚ] [Λ''.IsLattice ℚ] {Q Q' Q'' : Matrix ι κ ℂ_[ℓ]} {Z : Atlas A num E Λ Q} {Z' : Atlas A num E Λ' Q'}
  {σ : Scale} {L L' L'' : Matrix ι ι ℂ} {φ φ' : A.Hom A} {B B' : GL κ ℚ_[ℓ]}

theorem coeff_rational {𝕜 H n} {F : J → _} (m : ∀ u, F u ∈ A.Θ Λ H) (r : ∀ u, (F u 0).map (toP num) ∈ rational ι 𝕜) {e : Fin n → J} {c : J → Fin n → Qbar}
    (i : LinearIndependent Qbar (F ∘ e)) (eq : ∀ u, F u = ∑ k, c u k • F (e k)) (u k) : num (c u k) ∈ 𝕜 := by
  let K := (inC 𝕜).comap (toP num)
  obtain ⟨ρ, one⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero (α := Qbar))
  have mul {y} (o : y ∈ K) (x) : (ρ (x * y)).1 = ρ x * y := by rw [mul_comm x, mul_comm _ y]; exact congr($(ρ.map_smul ⟨y, o⟩ x).1)
  have : F u = ∑ k, (ρ (c u k)).1 • F (e k) := sub_eq_zero.1 <| Torus.eq_zero_of_jet (a := 0) (sub_mem (m u) (sum_mem fun k _ => Submodule.smul_mem _ _ (m _))) <|
    sub_eq_zero.2 <| MvPowerSeries.ext fun d => by
      refine .trans (by simpa [one] using (mul (r u d) 1).symm) (congr((ρ (coeff d ($(eq u) 0))).1).trans ?_)
      simp only [Finset.sum_apply, Pi.smul_apply, map_sum, coeff_smul, AddSubmonoidClass.coe_finsetSum]
      exact Fintype.sum_congr _ _ fun k => mul (r _ d) _
  obtain ⟨y, o, z⟩ : c u k ∈ K := Fintype.linearIndependent_iffₛ.1 i _ _ ((eq u).symm.trans this) k ▸ Subtype.prop _
  rwa [← show y = num (c u k) from (algebraMap Cl ℂ_[ℓ]).injective z]

theorem exists_relations [Fintype J] {𝕜 H} (h : A.Ample Λ H) {F : J → _} (m : ∀ u, F u ∈ A.Θ Λ H) (r : ∀ u, (F u 0).map (toP num) ∈ rational ι 𝕜) :
    ∃ (n : ℕ) (T : Matrix J (Fin n) Qbar), (∀ u k, num (T u k) ∈ 𝕜.int) ∧ (∀ v, ‖T.map num *ᵥ v‖ = ‖v‖) ∧ card J ≤ n + A.vol Λ H ∧ ∀ k, ∑ u, T u k • F u = 0 := by
  classical
  obtain ⟨n, e, c, i, le, eq⟩ := Theta.exists_select ((NormedField.toAbsoluteValue Cl).comp num.injective) F (Set.finite_range _)
  have rat := coeff_rational m r i eq
  let q := (Fintype.equivFin {u // u ∉ Set.range e}).symm
  let T : Matrix J _ Qbar := .of fun u k => (if (q k).1 = u then 1 else 0) - ∑ j, if e j = u then c (q k) j else 0
  have int (u k) : T u k ∈ 𝕜.int.comap num := sub_mem (ite_mem.2 ⟨fun _ => one_mem _, fun _ => zero_mem _⟩)
    (sum_mem fun j _ => ite_mem.2 ⟨fun _ => ⟨rat _ _, le _ _⟩, fun _ => zero_mem _⟩)
  replace int (u k) : num (T u k) ∈ 𝕜.int := int u k
  refine ⟨_, T, int, fun v => le_antisymm ?_ ?_, ?_, fun k => ?_⟩
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun u => ?_
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact sum_le (norm_nonneg v) fun k _ => (norm_mul_le_of_le (show ‖num (T u k)‖ ≤ 1 from mod_cast (int u k).2) (norm_le_pi_norm v k)).trans (one_mul _).le
  · refine le_trans (le_of_eq (congrArg _ (funext fun k => ?_))) (pi_norm_comp_le _ fun k => (q k).1)
    simp [Matrix.mulVec, dotProduct, T, show ∀ j, e j ≠ q k from fun j h => (q k).2 ⟨j, h⟩, Subtype.val_inj]
  · have := Torus.finite_Θ (A := A) h.posDef h.even
    have l := (finrank_span_eq_card i).ge.trans (Submodule.finrank_mono (t := A.Θ Λ H) (Submodule.span_le.2 (Set.range_subset_iff.2 fun k => m (e k))))
    have := Fintype.card_range_le e
    rw [← Torus.finrank_Θ h.posDef h.even, Fintype.card_subtype_compl]; norm_cast
    simp only [Fintype.card_eq_nat_card] at l this ⊢; exact le_tsub_add.trans (Nat.add_le_add_left (this.trans l) _)
  · simp only [T, Matrix.of_apply, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul]; rw [Finset.sum_comm]; simp [← eq]

variable (num Λ Λ' Q Q' φ B) in
structure Covers : Prop where
  int (i j) : ‖B.1 i j‖ ≤ 1
  mat : φ.mat.map (toP num) * Q' = Q * B.1.map (algebraMap ℚ_[ℓ] ℂ_[ℓ])
  bijective : Function.Bijective φ.map
  frame : ∃ π : V →+ κ → ℚ_[ℓ], ∀ d, (φ.map d ∈ Λ → B.1 *ᵥ π d ∈ lev κ 0) ∧ (d ∈ Λ' ↔ φ.map d ∈ Λ ∧ π d ∈ lev κ 0)

theorem lattice_of_nsmul {W : Submodule ℤ V} (f : W.FG) (h : ∀ a, ∃ k : ℕ, 0 < k ∧ k • a ∈ W) : W.IsLattice ℚ := ⟨f, Submodule.eq_top_iff'.2 fun a =>
  let ⟨k, p, m⟩ := h a; (Submodule.smul_mem_iff _ ((Nat.cast_ne_zero (R := ℚ)).2 p.ne')).1 (Submodule.subset_span (by rwa [Nat.cast_smul_eq_nsmul]))⟩

theorem posDef_cls (b : Function.Bijective φ.map) (p : L.PosDef) : (φ.cls L).PosDef := by
  refine p.conjTranspose_mul_mul_same ((LinearMap.injective_iff_surjective (f := (φ.mat.map toC).mulVecLin.restrictScalars ℝ)).2 (LinearMap.range_eq_top.1 (top_unique ?_)))
  exact A.span_eq ▸ Submodule.span_le.2 (Set.range_subset_iff.2 (b.2.forall.2 fun a => ⟨_, (φ.emb_map a).symm⟩))

theorem vol_cls (b : Function.Bijective φ.map) (l : ∀ a ∈ Λ', φ.map a ∈ Λ) (L) :
    A.vol Λ' (φ.cls L) = Λ'.toAddSubgroup.relIndex (Λ.toAddSubgroup.comap φ.map.toAddMonoidHom) * A.vol Λ L := by
  classical
  let u := LinearEquiv.ofBijective _ b
  have : (Λ.comap (u.restrictScalars ℤ).toLinearMap).IsLattice ℚ := lattice_of_nsmul (by rw [Submodule.comap_equiv_eq_map_symm]; exact (Submodule.IsLattice.fg (A := ℚ)).map _)
    fun a => by simpa using Tame.exists_nsmul_mem Λ (u a)
  rw [Torus.vol, Torus.covol_of_le (Λ := Λ.comap (u.restrictScalars ℤ).toLinearMap) l, mul_assoc]; congr 1
  have k {n} (c : Module.Basis (Fin n) ℚ V) : A.covol (.span ℤ (Set.range c)) = MeasureTheory.volume.real (ZSpan.fundamentalDomain (A.realBasis c)) := by
    refine .trans ?_ (ZLattice.covolume_eq_measure_fundamentalDomain _ _ (ZSpan.isAddFundamentalDomain _ _))
    rw [Torus.covol, Submodule.map_span, ← Set.range_comp, show ⇑(A.realBasis c) = A.emb.restrictScalars ℤ ∘ c from funext (by simp)]
  obtain ⟨n, c, e, -⟩ := A.exists_basis (Λ.comap (u.restrictScalars ℤ).toLinearMap)
  have f : Λ = .span ℤ (Set.range (c.map u)) := by
    rw [← Submodule.map_comap_eq_of_surjective (f := (u.restrictScalars ℤ).toLinearMap) b.2 Λ, e, Submodule.map_span, ← Set.range_comp]; rfl
  have g : ⇑(A.realBasis (c.map u)) = (φ.mat.map toC).toLin'.restrictScalars ℝ ∘ A.realBasis c := funext fun i => by simpa using! φ.emb_map (c i)
  rw [Torus.vol, e, congrArg A.covol f, k, k, ZSpan.measureReal_fundamentalDomain (A.realBasis (c.map u)) _ (A.realBasis c), g, Module.Basis.det_comp,
    Module.Basis.det_self, LinearMap.det_restrictScalars, LinearMap.det_toLin', Algebra.norm_complex_apply, mul_one, abs_of_nonneg (Complex.normSq_nonneg _), Torus.Hom.cls,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, mul_right_comm (star _), Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.re_ofReal_mul]
  ring

theorem System.exists_lifts [Finite J] (S : System Z σ L) (Y : Atlas A num E Λ' Q') (c : Covers num Λ Λ' Q Q' φ B) {m : ℕ} (l : ∀ i j, ‖B⁻¹.1 i j‖ ≤ (ℓ : ℝ) ^ m)
    {H : σ → _} (cl : Classes A Λ' L' H) (p : (L' - φ.cls L).PosDef) {a a' : J → V} (t : ∀ j, Λ'.mkQ (a' j) ∈ tame Λ' ℓ) (s : ∀ j, φ.map (a' j) - a j ∈ Λ) :
    ∃ (δ : Type) (_ : Fintype δ) (_ : DecidableEq δ) (_ : Nonempty δ) (G : ∀ i, δ × Fin (S.dim i) → _), A.vol Λ' (φ.cls L) ≤ card δ * A.vol Λ L ∧
      ∀ᶠ 𝕜 in atTop, ∀ᶠ i in σ.𝒰, (∀ u, Whole A num Λ' (H i) (G i u)) ∧ (∀ u, (G i u 0).map (toP num) ∈ LocalThetaSections.rational ι 𝕜) ∧
        ∀ j, Lifts m B (S.fn (a j) i) fun u => Y.fn (H i) (a' j) (G i u) := by
  obtain ⟨π, fr⟩ := c.frame
  have lat (a) (o : a ∈ Λ') := ((fr a).2.1 o).1
  obtain ⟨δ, _, _, n, H₀, e, w, du, ind⟩ := Y.exists_dual c.int l t
  have mem {H} (h : H ∈ Theta.classes A Λ) : φ.cls H ∈ Theta.classes A Λ' :=
    ⟨Matrix.isHermitian_conjTranspose_mul_mul _ h.1, fun a x b y => φ.form_cls H a b ▸ h.2 _ (lat a x) _ (lat b y)⟩
  have c₁ : Classes A Λ' (φ.cls L) fun i => φ.cls (S.cls i) := ⟨S.classes.mem.mono fun _ => mem, by
    simpa [Torus.Hom.cls] using (S.classes.tendsto.const_mul (φ.mat.map toC)ᴴ).mul_const (φ.mat.map toC)⟩
  have c₂ : Classes A Λ' 0 fun _ : σ => H₀ := ⟨.of_forall fun _ => ⟨(w n.some).ample.posDef.1, (w n.some).ample.divisible⟩, by
    simpa using (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp σ.tendsto_N).inv_tendsto_atTop.smul_const H₀⟩
  obtain ⟨u, mo, un⟩ := Y.exists_units ((cl.sub c₁).sub c₂) (by rwa [sub_zero]) t
  refine ⟨δ, ‹_›, ‹_›, n, fun i k => u i * e k.1 * φ.pull (S.sec i k.2), ?_, ?_⟩
  · rw [vol_cls c.bijective lat]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_trans (le_of_eq ?_) (ind (π.comp (Λ.toAddSubgroup.comap φ.map.toAddMonoidHom).subtype) fun d => (fr d).1 d.2)))
      (A.vol_pos S.posDef).le
    exact congrArg AddSubgroup.index (AddSubgroup.ext fun d => (fr d).2.trans (and_iff_right d.2))
  filter_upwards [rational_monomials num mo 0, rational_monomials num S.monomials 0,
    eventually_all.2 fun d => eventually_rational num (Torus.overNumberField (w d).ample (w d).mem 0),
    eventually_all.2 fun k : ι × ι => Coef.eventually_mem (num (φ.mat k.1 k.2))] with 𝕜 r₁ r₂ r₃ r₄
  filter_upwards [r₁, r₂, un, S.classes.ample S.posDef, c₁.ample (posDef_cls c.bijective S.posDef)] with i r₁ r₂ ⟨wu, un⟩ h h'
  have eq : H i - φ.cls (S.cls i) - H₀ + H₀ + φ.cls (S.cls i) = H i := by abel
  refine ⟨fun k => eq ▸ (wu.mul (w k.1)).mul ((S.whole i k.2).pull lat h'), fun k => ?_, fun j => ?_⟩
  · simp only [Pi.mul_apply, map_mul, φ.pull_apply, map_zero, Germ.map_pull, Germ.map_ofMatrix]
    exact mul_mem (mul_mem (r₁ ()) (r₃ _)) (pull_within (ofMatrix_within fun i j => ⟨_, r₄ (i, j), rfl⟩) (r₂ _))
  obtain ⟨v, o, one, pull⟩ := Z.fn_pull Y c.int c.mat lat h h' (t j) (s j)
  have o := characterClosureSubring.level (mul_mem (Y.fn_mem wu (t j)) o) l
  refine ⟨_, fun d => mul_mem o (characterClosureSubring.level (Y.fn_mem (w d) (t j)) l), (du j).mul o (by rw [map_zero, Pi.mul_apply, norm_mul, Y.norm_fn, un, one, one_mul]), fun d k x => ?_⟩
  have := Y.fn_mul (wu.mul (w d)) ((S.whole i k).pull lat h') (t j)
  rw [eq, Y.fn_mul wu (w d) (t j)] at this
  simp only [this, Pi.mul_apply, pull _ (S.whole i k), lin_inv]; ring

theorem System.compares [Finite J] (S : System Z σ L) (S' : System Z' σ L') (Y : Atlas A num E Λ'' Q'') (c : Covers num Λ Λ'' Q Q'' φ B) (c' : Covers num Λ' Λ'' Q' Q'' φ' B')
    (real : L'' ∈ Submodule.span ℝ {H | A.Rational H}) (p : (L'' - φ.cls L).PosDef) (p' : (L'' - φ'.cls L').PosDef) {ε : ℝ} (pos : 0 < ε)
    (v : A.vol Λ'' L'' < (1 + ε) * A.vol Λ'' (φ.cls L)) (v' : A.vol Λ'' L'' < (1 + ε) * A.vol Λ'' (φ'.cls L')) {a a' b : J → V}
    (t : ∀ j, Λ''.mkQ (b j) ∈ tame Λ'' ℓ) (s : ∀ j, φ.map (b j) - a j ∈ Λ) (s' : ∀ j, φ'.map (b j) - a' j ∈ Λ') (t' : ∀ j, Λ'.mkQ (a' j) ∈ tame Λ' ℓ) :
    Compares (B * B'⁻¹) ε (fun j => S.fn (a j)) fun j => S'.fn (a' j) := by
  obtain ⟨H, cl⟩ := Theta.exists_classes A Λ'' σ real
  obtain ⟨m, l, l'⟩ := ((eventually_level B⁻¹.1).and (eventually_level B'⁻¹.1)).exists
  have tm : ∀ j : Option J, Λ''.mkQ (j.elim 0 b) ∈ tame Λ'' ℓ := Option.rec (zero_mem _) t
  obtain ⟨δ, _, _, _, G, u, g⟩ := S.exists_lifts Y c l cl p (a := (·.elim 0 a)) tm (Option.rec (by simp) s)
  obtain ⟨δ', _, _, _, G', u', g'⟩ := S'.exists_lifts Y c' l' cl p' (a := (·.elim 0 a')) tm (Option.rec (by simp) s')
  obtain ⟨𝕜, g, g'⟩ := (g.and g').exists
  have size {d : σ → ℕ} {x y k : ℝ} (t : Tendsto (fun i => (d i / σ.N i ^ card ι : ℝ)) σ.𝒰 (𝓝 x)) (v : A.vol Λ'' L'' < (1 + ε) * y) (u : y ≤ k * x) :
      ∀ᶠ i in σ.𝒰, A.vol Λ'' (H i) ≤ (1 + ε) * (k * d i) :=
    ((Theta.tendsto_vol (A := A) (Λ := Λ'') cl.tendsto).eventually_lt ((t.const_mul k).const_mul (1 + ε)) (v.trans_le (by gcongr))).mono fun i h => by
      simp only [← mul_div_assoc] at h; exact ((div_lt_div_iff_of_pos_right (pow_pos (Nat.cast_pos.2 (σ.N_pos i)) _)).1 h).le
  suffices ∀ᶠ i in σ.𝒰, ∃ (n : ℕ) (T : Matrix (δ × Fin (S.dim i)) (Fin n) Cl) (T' : Matrix (δ' × Fin (S'.dim i)) (Fin n) Cl), (∀ u k, T u k ∈ 𝕜.int) ∧ (∀ u k, T' u k ∈ 𝕜.int) ∧
      (∀ v, ‖T *ᵥ v‖ = ‖v‖) ∧ (∀ v, ‖T' *ᵥ v‖ = ‖v‖) ∧ (1 - ε) * card (δ × Fin (S.dim i)) ≤ n ∧ (1 - ε) * card (δ' × Fin (S'.dim i)) ≤ n ∧
      ∀ j v, comb (fun u => Y.fn (H i) (b j) (G i u)) (T *ᵥ v) = comb (fun u => Y.fn (H i) (b j) (G' i u)) (T' *ᵥ v) by
    obtain ⟨U, o, h⟩ := this.exists_mem
    have pad {α β : Type} {P : ∀ n, Matrix α (Fin n) Cl → Matrix β (Fin n) Cl → Prop} {q : Prop} (h : q → ∃ n T T', (∀ u k, T u k ∈ 𝕜.int) ∧ (∀ u k, T' u k ∈ 𝕜.int) ∧ P n T T') :
        ∃ n T T', (∀ u k, T u k ∈ 𝕜.int) ∧ (∀ u k, T' u k ∈ 𝕜.int) ∧ (q → P n T T') := by
      by_cases z : q
      · simpa only [z, true_imp_iff] using h z
      · exact ⟨0, 0, 0, fun _ u => u.elim0, fun _ u => u.elim0, z.elim⟩
    choose n T T' i i' h using fun i => pad (h i)
    refine compares_of_lifts (g := fun j i u => Y.fn (H i) (b j) (G i u)) (g' := fun j i u => Y.fn (H i) (b j) (G' i u)) ⟨𝕜, i⟩ ⟨𝕜, i'⟩ l' (fun j i u => Z'.fn_mem (S'.whole i u) (t' j)) ?_
    filter_upwards [o, g, g'] with i o g g'
    obtain ⟨a, b, c, d, e⟩ := h i o
    exact ⟨a, b, by rwa [Fintype.card_fin], by rwa [Fintype.card_fin], fun j => ⟨g.2.2 j, g'.2.2 j, fun u => Y.fn_mem (g'.1 u) (t j), e j⟩⟩
  filter_upwards [g, g', size S.tendsto_dim v u, size S'.tendsto_dim v' u', cl.ample (by simpa using p.add (posDef_cls c.bijective S.posDef))]
    with i ⟨w, r, f⟩ ⟨w', r', f'⟩ z z' amp
  obtain ⟨n, T, int, iso, le, rel⟩ := exists_relations (num := num) (𝕜 := 𝕜) amp (F := Sum.elim (G i) (-G' i)) (Sum.rec (w · |>.mem) (neg_mem <| w' · |>.mem))
    (Sum.rec r fun u => by simpa using r' u)
  let X := (T.map num).toRows₁
  let X' := (T.map num).toRows₂
  have eq (j : Option J) (v) : comb (fun u => Y.fn (H i) (j.elim 0 b) (G i u)) (X *ᵥ v) = comb (fun u => Y.fn (H i) (j.elim 0 b) (G' i u)) (X' *ᵥ v) := by
    have k {μ : Type} [Fintype μ] (T : Matrix μ (Fin n) Qbar) (G : μ → _) : ∑ u, ((T.map num *ᵥ v) u : ℂ_[ℓ]) • Y.ser (H i) (j.elim 0 b) (G u) =
        ∑ k, (v k : ℂ_[ℓ]) • Y.ser (H i) (j.elim 0 b) (∑ u, T u k • G u) := by
      simp only [Y.ser_sum, PadicComplex.coe_eq, Matrix.mulVec, dotProduct, map_sum, Finset.sum_smul, Finset.smul_sum, map_mul, mul_comm _ (algebraMap _ _ (v _)), mul_smul]
      exact Finset.sum_comm
    rw [← E.fn_comb fun u => Y.ser_int (w u) (tm j), ← E.fn_comb fun u => Y.ser_int (w' u) (tm j)]
    refine congrArg _ ((k T.toRows₁ _).trans (.trans (Fintype.sum_congr _ _ fun k => ?_) (k T.toRows₂ _).symm))
    congr 2; simpa [add_neg_eq_zero] using rel k
  have same (v) : ‖X' *ᵥ v‖ = ‖X *ᵥ v‖ := le_antisymm
    ((f' none).norm_le l' (fun u => Z'.fn_mem (S'.whole i u) (zero_mem _)) (S'.orth i) (fun u => Y.fn_mem (w u) (tm none)) (eq none v).symm)
    ((f none).norm_le l (fun u => Z.fn_mem (S.whole i u) (zero_mem _)) (S.orth i) (fun u => Y.fn_mem (w' u) (tm none)) (eq none v))
  replace iso (v) : ‖X *ᵥ v‖ = ‖v‖ := .trans (le_antisymm (pi_norm_comp_le (T.map num *ᵥ v) .inl) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    (Sum.rec (norm_le_pi_norm (X *ᵥ v)) fun u => (norm_le_pi_norm (X' *ᵥ v) u).trans (same v).le))) (iso v)
  refine ⟨n, X, X', fun _ => int _, fun _ => int _, iso, fun v => (same v).trans (iso v), and_assoc.1 ⟨?_, (eq ·)⟩⟩
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul] at le ⊢
  generalize (card δ * S.dim i : ℝ) = x, (card δ' * S'.dim i : ℝ) = y at z z' le
  obtain h | h := le_total x y <;> have := mul_le_mul_of_nonneg_left h pos.le <;> constructor <;> linarith

end SteinbergForms.Local.LocalThetaSections
