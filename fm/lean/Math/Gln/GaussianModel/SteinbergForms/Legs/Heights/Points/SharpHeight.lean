import Gln.GaussianModel.SteinbergForms.Legs.Heights.Points.SplitTranslate
import Gln.GaussianModel.SteinbergForms.Legs.Heights.Mertens

noncomputable section
namespace SteinbergForms.Legs.Heights
open NumberField Abelian CM Matrix Filter Topology Theta Maass Module
open GaussianFoundations (Lin World)
open GaussianFoundations.Ideles (Idele pnorm primeIdele inorm realIdele)
open scoped Classical

theorem exists_detect (K : Type) [Field K] [NumberField K] : ∃ S : Finset (𝓞 K), ∀ p : ℕ, p.Prime → ∀ (τ σ : K →+* Qbar) (y : Qbar), IsIntegral ℤ (p * y) →
    (∀ x : S, IsIntegral ℤ ((τ x.1 ^ p - σ x.1) * y)) → ∀ x : 𝓞 K, IsIntegral ℤ ((τ x ^ p - σ x) * y) := by
  obtain ⟨S, top⟩ := (AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 (inferInstance : Module.Finite ℤ (𝓞 K)))).fg_top
  refine ⟨S, fun p prime τ σ y py h x => ?_⟩
  induction (top.ge trivial : x ∈ _) using AddSubmonoid.closure_induction with
  | mem x m => exact h ⟨x, m⟩
  | zero => simpa [prime.ne_zero] using isIntegral_zero
  | add a b _ _ x y =>
    obtain ⟨r, e⟩ := exists_add_pow_prime_eq prime a b
    have e := congrArg (τ.comp (algebraMap _ K)) e
    convert (x.add y).add (py.mul (Ordinary.isIntegral_map τ (a * b * r))) using 1
    simp at e; simp [e]; ring

variable [Datum] {α : Type} [Finite α] {w δ : ℝ} {x : CM.Special} {B : Matrix Ix Ix Qbar} {χ : Col → x.K →+* Qbar}
  (E : Eigenframe ∅ x x.emb B χ) (res : ∀ c, (χ c).comp (algebraMap F x.K) = embeddingAtInfinitePlace c.1)

include E res in
theorem Eigenframe.exists_heightLe (X : Problem D Ix α) (torus : X.A = point ∅) (frame : X.frame = B) : ∃ C > 0, ∃ p₀, ∀ r ≥ (1 : ℝ), ∀ weight_pos order,
    Problem.HeightLe { X with weight i := if i.1 = column then r⁻¹ else 1, weight_pos, order } p₀ (C * r ^ (1 - 2 / finrank ℚ x.K : ℝ)) := by
  obtain ⟨S, detect⟩ := exists_detect x.K
  obtain ⟨C, C0, p₀, h⟩ := X.exists_heightLe (χ := fun (m : S) i => χ i.1 m.1) (fun _ _ => Ordinary.isIntegral_map ..) fun m => by
    rw [torus, frame]; exact (E.hom _).imp fun _ h => h.2
  let k := IntermediateField.adjoin ℚ {imag}
  obtain ⟨c, c1, sharp⟩ := exists_sharp k x.emb
  have two : 2 ≤ finrank ℚ k := Nat.one_lt_iff_ne_zero_and_ne_one.2 ⟨finrank_pos.ne', fun e => by
    obtain ⟨q, e⟩ := IntermediateField.finrank_adjoin_simple_eq_one_iff.1 e
    simpa [← e] using im_complexEmbeddingOver_imag_pos place⟩
  have le : (2 : ℝ) ≤ finrank ℚ x.K := mod_cast two.trans (Nat.le_of_dvd finrank_pos (Dvd.intro _ (finrank_mul_finrank ℚ k x.K)))
  refine ⟨C * c ^ 2, by positivity, p₀, fun r r1 pos order => ?_⟩
  obtain ⟨β, z, int, house, cancels⟩ := sharp r r1
  convert h _ pos order β (c * r ^ (2⁻¹ - (finrank ℚ x.K : ℝ)⁻¹)) z int (one_le_mul_of_one_le_of_one_le c1 (Real.one_le_rpow r1 (sub_nonneg.2 (by gcongr))))
    (fun e => by grw [house e, ← two, Nat.cast_two]) fun p prime i l le y py k => ?_ using 1
  · rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]; ring_nf
  have p1 : (1 : ℝ) < p := mod_cast prime.one_lt
  have r0 : 0 < r⁻¹ := by positivity
  split_ifs at le with a b <;> try nlinarith [inv_le_one_of_one_le₀ r1]
  rw [(E.eq_iff _).2 a] at k
  refine cancels p prime ((div_le_one (by positivity)).1 le) (χ l.1) (mt (E.eq_iff _).1 b) (fun t => ?_) y py (detect p prime _ _ y py k)
  refine congr($(res l.1) t.1).trans (.trans ?_ congr($(emb_algebraMap x) t.1).symm)
  exact RingHom.eqOn_field_closure (f := embeddingAtInfinitePlace l.1.1) (g := embeddingAtInfinitePlace place) (by rintro _ (⟨q, rfl⟩ | rfl); exacts [by simp, embeddingAtInfinitePlace_imag ..]) t.2

theorem fin_mul_dilate (z : Full D) (t) (g : (Full D)ˣ) (v h) : Addr.fin v h (z * (CM.dilate t * g).1) = Addr.fin v h (z * g.1) := by simp [CM.dilate]

theorem realMat_dilate (t) : realMat (CM.dilate t).1 = Real.exp (t / n / finrank ℚ F) • 1 := funext fun w => by
  change (realSplit D ∅ w).mat (algebraMap FullAdeleRing _ _) = _
  have (r : ℝ) : cmTwist w r = r := by unfold cmTwist; split <;> simp
  rw [Split.mat_algebraMap, val_realSplit, Algebra.algebraMap_eq_smul_one]; simp [neg_div, this, -Complex.ofReal_exp]

theorem polar_dilate (t) (g : (Full D)ˣ) : polar ∅ (realMat (CM.dilate t * g).1) = Real.exp t ^ (2 / (finrank ℚ F * n) : ℝ) • polar ∅ (realMat g.1) := by
  have e (r : ℝ) (m : Mats) : mulMat ∅ 1 (r • m) = r • mulMat ∅ 1 m := by ext; simp [mulMat, mulMatOf, mul_left_comm]
  rw [Units.val_mul, map_mul, realMat_dilate, smul_one_mul, polar, polar, e, conjTranspose_smul, star_trivial, smul_mul_assoc, smul_mul_smul_comm, ← Real.exp_add, ← Real.exp_mul]
  congr 2; generalize (n : ℝ) = m; ring

include E res in
theorem Eigenframe.exists_uniform (inj : B.mulVec.Injective) (a : α → D × ℝ) (p : 0 < w) (d : 0 < δ) (g₀ : (Full D)ˣ) :
    ∃ C : ℝ, ∀ᶠ g in 𝓝 g₀, ∀ t, 1 ≤ modulus (CM.dilate t * g) →
      ∃ X u H p₀, At ∅ (CM.dilate t * g) a w u δ X ∧ X.frame = B ∧ X.HeightLe p₀ H ∧ 0 ≤ H ∧ H * u < C * modulus (CM.dilate t * g) ∧ p₀ < C := by
  obtain ⟨G, ample, u, u0, above⟩ := exists_above (polarised ∅ g₀ 1) p d
  let X : Problem D Ix α := { Problem.of (polarised ∅ g₀ 1) (fun j => (torsion g₀ (a j).1, 0)) ample 1 with frame := B, injective := inj }
  obtain ⟨H, H0, p₀, height⟩ := E.exists_heightLe res X rfl rfl
  obtain ⟨C, lt, large⟩ := ((eventually_gt_atTop (H * u / modulus g₀ ^ (2 / finrank ℚ x.K : ℝ))).and (eventually_gt_atTop (p₀ : ℝ))).exists
  have pol (g) : (polarised ∅ g 1).pol = polar ∅ (realMat g.1) := by simp
  rw [pol] at above
  have one := (continuous_const_mul g₀⁻¹).tendsto' g₀ 1 (inv_mul_cancel _)
  refine ⟨C, ?_⟩
  filter_upwards [(Continuous.tendsto (f := fun g : (Full D)ˣ => polar ∅ (realMat g.1)) (by fun_prop) g₀).eventually above, one.eventually eventually_mul_mem,
    eventually_all.2 fun j => (isOpen_integers.preimage (f := fun g : (Full D)ˣ => Alg.of FullAdeleRing (torsion g₀ (a j).1) * g.1 - Alg.of FullAdeleRing (a j).1) (by fun_prop)).mem_nhds (torsion_spec ..),
    (tendsto_const_nhds.div ((continuous_modulus.tendsto g₀).rpow_const (.inl (modulus_pos g₀).ne')) (Real.rpow_pos_of_pos (modulus_pos g₀) _).ne').eventually_lt_const lt]
    with g above same site lt t ratio
  have m := modulus_pos g
  have r := modulus_pos (CM.dilate t * g)
  refine ⟨_, Real.exp t ^ (2 / finrank ℚ x.K : ℝ) * u, _, p₀, ?_, ?_, height _ ratio (fun _ => by positivity) fun j => (a j).2 / (Real.exp t ^ (2 / finrank ℚ x.K : ℝ) * u),
    by positivity, ?_, large⟩
  · refine ⟨p, by positivity, by simp, rfl, Submodule.ext fun z => ?_, fun j => (mem_integers_congr fun v h => by rw [map_sub, map_sub, fin_mul_dilate]; rfl).2 (site j),
      fun _ => rfl, fun _ => rfl, ?_⟩
    · refine (same _).symm.trans (mem_integers_congr (y := Alg.of FullAdeleRing z * (CM.dilate t * g).1) fun v h => ?_); rw [fin_mul_dilate]; congr 1; simp [mul_assoc]
    rw [polar_dilate, smul_comm, mul_smul, ← finrank_mul_finrank ℚ F x.K, x.finrank_eq, Nat.cast_mul]
    exact (above (pol g ▸ (Polarised.posDef _).1)).smul (by positivity)
  · rfl
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_right lt r)
  have e : modulus (CM.dilate t) = Real.exp t := by simpa [x.idele_real] using x.modulus_idele (realIdele _ (-t))
  rw [Real.rpow_sub r, Real.rpow_one, map_mul, e, Real.mul_rpow (Real.exp_nonneg t) m.le, Pi.div_apply]; field

theorem reduces_sharp {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) [HasAdic W] (a : α → D × ℝ) (x : CM.Special) (g) (p : 0 < w) :
    Reduces W (fun b : {u // 1 ≤ modulus (x.idele u * g)} × GaussianFoundations.Motives.GalQ × ℝ => conf W w a ∅ (x.idele b.1 * g) x.frame b.2.1 b.2.2)
      (fun b : Idele x.K × _ × ℝ => conf W w a ∅ (x.idele b.1 * g) x.frame b.2.1 b.2.2) (fun b => Real.exp b.2.2 * inorm b.1.1)
      fun b b' P s => b' = (b.1.1 / primeIdele ((b.2.1⁻¹ • P).under x.emb), b.2) ∧ s = Real.exp b.2.2 * inorm b.1.1 ∧ pnorm ((b.2.1⁻¹ • P).under x.emb) = P.p := by
  obtain ⟨B, χ, E, inj, line, res⟩ := exists_eigenframe x
  obtain ⟨c, bound⟩ := exists_bounded (polarised ∅ 1 1) p (a · |>.2)
  obtain ⟨S, compact, cover⟩ := GaussianFoundations.Ideles.exists_compact (K := x.K)
  have m := modulus_pos g
  refine Problem.reduces (V := D) (ι := Ix) W fun ε e => ?_
  filter_upwards [Problem.eventually_gives D Ix α c W e, Ioo_mem_nhdsGT one_pos] with δ near d
  obtain ⟨h, h0, spec⟩ := E.exists_specialises (w := w) g a d
  obtain ⟨p₁, spec⟩ := exists_of_large spec
  choose b uniform using E.exists_uniform res inj a p d.1
  obtain ⟨T, -, sub⟩ := (compact.image (x.continuous_idele.mul_const g)).elim_nhds_subcover _ fun g _ => uniform g
  obtain ⟨C, l₁, all⟩ := ((eventually_gt_atTop (p₁ : ℝ)).and (T.eventually_all.2 fun t _ => (eventually_ge_atTop (b t)).and (eventually_ge_atTop (b t * modulus g)))).exists
  refine ⟨C, h * modulus g, by positivity, fun ⟨⟨v, ratio⟩, γ, t⟩ => ?_⟩
  have r := GaussianFoundations.Ideles.inorm_pos v
  obtain ⟨q, mem⟩ := cover (realIdele _ (Real.log (inorm v)) * v) (by simp [Real.exp_neg, Real.exp_log r, r.ne'])
  obtain ⟨g₀, mT, k⟩ := Set.mem_iUnion₂.1 (sub ⟨_, mem, rfl⟩)
  have k := k (Real.log (inorm v))
  have mod : modulus (x.idele (GaussianFoundations.Ideles.diag q * v) * g) = inorm v * modulus g := by simp
  rw [map_mul, x.modulus_idele] at ratio
  beta_reduce at k
  rw [← neg_neg (Real.log _), ← x.idele_real, neg_neg, ← mul_assoc, ← map_mul, GaussianFoundations.Ideles.realIdele_neg, mul_assoc, inv_mul_cancel_left, mul_comm v, mod] at k
  obtain ⟨X, u, H, p₀, A, frame, height, H0, lt, large⟩ := k ratio
  have gives {v X} (A : At ∅ (x.idele (GaussianFoundations.Ideles.diag q * v) * g) a w u δ X) (frame : X.frame = B) (l : 1 ≤ inorm v * modulus g) :
      X.Near W (conf W w a ∅ (x.idele v * g) x.frame γ t) γ (Real.exp t * u) δ ε :=
    (near (A.gives W bound (B := x.frame) (.inr ⟨by simpa, 1, by simpa only [frame, one_mul]⟩) γ t)).congr (by rw [map_mul, mul_assoc]; exact (family_diag W p x q _ γ t).symm.comap a)
  refine ⟨X, γ, _, H, p₀, gives A frame ratio, height, H0, ?_, large.trans_le (all _ mT).1, ?_⟩
  · grw [← (all _ mT).2]; nlinarith [mul_lt_mul_of_pos_left lt (Real.exp_pos t)]
  rintro _ P _ ⟨rfl, rfl, deg⟩ le
  obtain ⟨Q, has⟩ := (γ⁻¹ • P).exists_has
  obtain ⟨Y, A', frame, k⟩ := spec (γ⁻¹ • P) (Nat.cast_lt.1 (l₁.trans_le le)) deg Q has _ u X A frame
  have := A.u_pos
  refine ⟨γ, Q, has, by simp, Y, _, 1, ?_, by positivity, ?_, by rw [inv_mul_cancel]; exact k⟩
  · rw [one_mul]; refine gives (mul_div_assoc (G := Idele x.K) .. ▸ A') frame (ratio.trans ?_)
    gcongr; simpa [r] using (GaussianFoundations.Ideles.one_lt_pnorm _).le
  rw [mod]; apply le_of_eq; field

end SteinbergForms.Legs.Heights
