import Gln.GaussianModel.SteinbergForms.Legs.Heights.Points.ConjugatingIdeleClasses
import Gln.GaussianModel.SteinbergForms.Legs.Heights.Points.SharpHeight
import Gln.GaussianModel.SteinbergForms.Legs.Congruences.InertPrimeExchange
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Points.IsogenyAction

noncomputable section
namespace SteinbergForms.Legs.Heights
open NumberField Abelian CM Matrix Filter Topology Theta Maass MeasureTheory
open GaussianFoundations (Lin World)
open GaussianFoundations.Ideles (Idele Place ev inorm realIdele)
open scoped Classical ComplexOrder

variable [Datum] {s s' : Set Col} {g : (Full D)ˣ} {G H : Matrix Ix Ix ℂ} {w u δ : ℝ}

theorem size_type (s s') : (polarised s 1 1).size = (polarised s' 1 1).size := by
  let U := (coords s).symm.trans (coords s')
  obtain ⟨c, scale⟩ : ∃ c, ∀ S, volume.real (U ⁻¹' S) = c * volume.real S :=
    ⟨_, fun S => by rw [Measure.real, Measure.addHaar_preimage_linearEquiv, ENNReal.toReal_mul]; rfl⟩
  have covol : (point s).covol (lattice 1) = c * (point s').covol (lattice 1) := by
    obtain ⟨S, m, e, h⟩ := exists_cell (point s') (lattice 1)
    have k (a z) : U ((point s).emb a + z) = (point s').emb a + U z := by simp [U, emb_point]
    rw [← e, ← scale]
    refine ZLattice.covolume_eq_measure_fundamentalDomain ((point s).lattice (lattice 1)) _
      (.mk' (m.preimage U.toContinuousLinearEquiv.continuous.measurable).nullMeasurableSet fun z => ?_)
    obtain ⟨⟨_, a, i, rfl⟩, x, only⟩ := h (U z)
    refine ⟨⟨_, a, i, rfl⟩, Set.mem_of_eq_of_mem (s := S) (k a z) x, ?_⟩
    rintro ⟨_, b, j, rfl⟩ y
    obtain rfl : b = a := (point s').emb_injective congr($(only ⟨_, b, j, rfl⟩ (Set.mem_of_eq_of_mem (k b z).symm y)).1)
    rfl
  let B (s) : Set (Ix → ℂ) := Set.univ.pi fun k => Metric.closedBall 0 ‖(period s k.1).1‖
  have det (s) : (polar s 1).det.re * volume.real (B s) = Real.pi ^ Fintype.card Ix := by
    have : mulMat s 1 1 = 1 := mulVec_injective (funext ((coords s).surjective.forall.2 fun a => by simp [mulMat_mulVec (holo_one s)]))
    simp only [polar, this, conjTranspose_one, one_mul, mul_one, diagonalClassOfWeights, det_diagonal, ← Complex.ofReal_prod, Complex.ofReal_re, Measure.real, B, volume_pi_pi,
      ENNReal.toReal_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_pow_card fun _ _ => by simp
  have e : U ⁻¹' B s' = B s := Set.ext ((coords s).surjective.forall.2 fun a => by
    simp only [Set.mem_preimage, U, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]; simp [B, coords_apply])
  have k := (det s).trans (det s').symm
  rw [← e, scale, ← mul_assoc, mul_left_inj' (right_ne_zero_of_mul ((det s').trans_ne (by positivity)))] at k
  have (s : Set Col) : (polarised s 1 1).size = (point s).covol (lattice 1) * (polar s 1).det.re := by
    have := vol_eq (one_mem (fits s))
    rw [modulus.map_one, one_pow, one_mul, Units.val_one, realMat.map_one] at this
    rw [← this, Torus.vol]; congr!
  rw [this, this, covol, ← k]; ring

theorem above_iff (s) (g : G.IsHermitian) (h : H.IsHermitian) :
    Above δ (w • G) (u • H) ↔ ∀ a, w * quad s G a ≤ u * quad s H a ∧ u * quad s H a ≤ (1 + δ) * (w * quad s G a) := by
  have key {G H : Matrix Ix Ix ℂ} (g : G.IsHermitian) (h : H.IsHermitian) : (H - G).PosSemidef ↔ ∀ a, quad s G a ≤ quad s H a := by
    rw [posSemidef_iff_dotProduct_mulVec, and_iff_right (h.sub g), (coords s).surjective.forall]
    change (∀ a, 0 ≤ herm (H - G) (coords s a) (coords s a)) ↔ _
    simp [Complex.le_def, im_herm_self g, im_herm_self h, Abelian.quad]
  rw [Above, key (g.smul (.all w)) (h.smul (.all u)), key (h.smul (.all u)) ((g.smul (.all w)).smul (.all _))]; simp only [smul_quad, forall_and]

theorem quad_polar (f : g ∈ fits s) (a) : quad s (polar s (realMat g.1)) a = quad ∅ (polar ∅ 1) (a * realMat g.1) := by
  simp only [Abelian.quad, herm_polar_self (holo_of_fits f), herm_polar_self (holo_one ∅), mul_one]

variable (s g w δ u) in
def Floor : Prop := ∃ H, (point s).Ample (lattice g) H ∧ ∃ v ≥ u, ∀ a, w * quad ∅ (polar ∅ 1) (a * realMat g.1) ≤ v * quad s H a ∧
  v * quad s H a ≤ (1 + δ) * (w * quad ∅ (polar ∅ 1) (a * realMat g.1))

theorem isHermitian_polar (f : g ∈ fits s) : (polar s (realMat g.1)).IsHermitian := pol_of_fits f 1 ▸ (Polarised.posDef _).1

theorem exists_floor (f : g ∈ fits s) (p : 0 < w) (d : 0 < δ) : ∃ u > 0, ∀ t : Idele M, 1 ≤ inorm t → Floor s (Special.std.idele t * g) w u δ := by
  obtain ⟨S, compact, cover⟩ := GaussianFoundations.Ideles.exists_compact (K := M)
  have fit (t) := mul_mem (Special.idele_mem_fits s t) f
  have (t : Idele M) : ∃ u > 0, ∀ᶠ t in 𝓝 t, Floor s (Special.std.idele t * g) w u δ := by
    obtain ⟨H, ample, u, u0, above⟩ := exists_above (polarised s (Special.std.idele t * g) 1) p d
    rw [pol_of_fits (fit t)] at above
    have c := Special.std.continuous_idele.mul_const g
    refine ⟨u, u0, ?_⟩
    filter_upwards [(((continuous_polar s).comp (continuous_realMat.comp (Units.continuous_val.comp c))).tendsto t).eventually above,
      ((c.const_mul _).tendsto' t 1 (inv_mul_cancel _)).eventually eventually_mul_mem] with v above same
    refine ⟨H, ample.mono fun z m => (same _).1 (by simpa [mem_lattice, mul_assoc] using m), u, le_rfl, ?_⟩
    simpa only [quad_polar (fit v)] using (above_iff s (isHermitian_polar (fit v)) ample.posDef.1).1 (above (isHermitian_polar (fit v)))
  choose b pos near using this
  obtain ⟨T, -, sub⟩ := compact.elim_nhds_subcover _ fun t _ => near t
  obtain ⟨u, le, u0⟩ := ((T.eventually_all.2 fun t _ => (Ioo_mem_nhdsGT (pos t) : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Set.Ioo 0 _)).and self_mem_nhdsWithin).exists
  refine ⟨u, u0, fun t l => ?_⟩
  have r := GaussianFoundations.Ideles.inorm_pos t
  obtain ⟨q, mem⟩ := cover (realIdele _ (Real.log (inorm t)) * t) (by simp [Real.exp_neg, Real.exp_log r, r.ne'])
  obtain ⟨i, mT, H, ample, v, lv, k⟩ := Set.mem_iUnion₂.1 (sub mem)
  rw [mul_right_comm, map_mul, map_mul, Special.idele_real, Special.idele_diag, mul_assoc, mul_assoc] at ample k
  generalize Special.std.idele t * g = g at ample k
  obtain ⟨c, c1, real⟩ : ∃ c ≥ (1 : ℝ), realMat (CM.dilate (-Real.log (inorm t))).1 = c⁻¹ • 1 :=
    ⟨.exp (Real.log (inorm t) / n / Module.finrank ℚ F), Real.one_le_exp (by have := Real.log_nonneg l; positivity), by rw [realMat_dilate, neg_div, neg_div, Real.exp_neg]⟩
  let φ := mulHom s 1 (ofM q⁻¹.1) (.inr ⟨_, rfl⟩)
  have inv : (ofM q⁻¹.1 : D) * (Units.map (Special.std.incl : M →* D) q).1 = 1 := ((map_mul ofM ..).symm.trans congr(ofM $q.inv_mul)).trans (map_one _)
  have cls := quad_cls φ (g := (· * mats (ofM q⁻¹.1 : D))) (by fun_prop) (by simp [φ]) H
  have into {a} (m : a ∈ lattice g) : φ.map a ∈ lattice (CM.dilate (-Real.log (inorm t)) * (Alg.unitOf FullAdeleRing (Units.map Special.std.incl q) * g)) :=
    by rwa [mem_lattice, mem_integers_congr (fin_mul_dilate _ _ _), ← mem_lattice, mem_lattice_unitOf, mulHom_map, one_mul, mul_assoc, inv, mul_one]
  refine ⟨φ.cls H, ⟨posDef_of_quad (isHermitian_conjTranspose_mul_mul _ ample.posDef.1) ample.posDef ((q⁻¹.isUnit.map _).map _) cls,
    fun a x b y => φ.form_cls H a b ▸ ample.divisible _ (into x) _ (into y)⟩, c ^ 2 * v, ?_, fun a => ?_⟩
  · have := (le i mT).2.le.trans lv; exact this.trans (le_mul_of_one_le_left (le_trans (le_of_lt u0) this) (one_le_pow₀ c1))
  have e : c • (a * mats (ofM q⁻¹.1 : D)) * realMat (CM.dilate (-Real.log (inorm t)) * (Alg.unitOf FullAdeleRing (Units.map Special.std.incl q) * g)).1 = a * realMat g.1 := by
    rw [Units.val_mul, map_mul, real, smul_one_mul, smul_mul_smul_comm, mul_inv_cancel₀ (by positivity), one_smul, Units.val_mul, map_mul, val_unitAddr, realMat_of_eq,
      mul_assoc, ← mul_assoc (mats _), ← map_mul, inv, map_one, one_mul]
  simpa only [e, quad_smul, cls, mul_comm _ v, mul_assoc v] using k (c • (a * mats (ofM q⁻¹.1 : D)))

theorem modulus_twist {Q : QPlace} (I : Inert s s' Q) (one : (symmDiff s s').ncard = 1) (f : g ∈ fits s) (real : realMat g.1 = realMat I.twist.1)
    (X : Abelian.Model (point s) (lattice g) Q) (Y : Abelian.Model (point s') (lattice 1) Q) (x : Standard Q.p (lattice g)) (y : Standard Q.p (lattice 1))
    (a : Carries (lattice g) (lattice 1) Q.p I.twist.1) (b : Carries (lattice 1) (lattice g) Q.p I.twist⁻¹.1) : modulus g = Q.p := by
  obtain ⟨φ, h⟩ := I.exists_hom X Y x y a b
  have size : 0 < (polarised s 1 1).size := mul_pos (Torus.vol_pos (Polarised.posDef _)) (Finset.prod_pos fun _ _ => Polarised.weight_pos ..)
  have key (δ : ℝ) (d : 0 < δ) : modulus g ^ n ≤ (1 + δ) ^ Fintype.card Ix * Q.p ^ n ∧ Q.p ^ n ≤ (1 + δ) ^ Fintype.card Ix * modulus g ^ n := by
    obtain ⟨u, z, A, -, col⟩ := exists_at_columns (g := 1) (by simp) s' Empty.elim one_pos d
    obtain ⟨H, k, k0, ample, -, pull, vol, -⟩ := h.2.2.2.2.1 z.H (A.torus ▸ A.lattice ▸ z.ample) col
    have above : Above δ ((1 : ℝ) • polar s (realMat g.1)) ((u / k) • H) := (above_iff s (isHermitian_polar f) ample.posDef.1).2 fun a => by
      rw [pull, ← Nat.cast_smul_eq_nsmul ℝ, smul_quad, ← mul_assoc, div_mul_cancel₀ _ (by positivity), ← real, quad_polar f]
      have := (above_iff s' (isHermitian_polar A.fits) z.ample.posDef.1).1 A.above (a * realMat g.1)
      rwa [quad_polar A.fits, Units.val_one, map_one, mul_one] at this
    have both {s g H} (f : g ∈ fits s) (h : Above δ ((1 : ℝ) • polar s (realMat g.1)) H) : modulus g ^ n * (polarised s 1 1).size ≤ (point s).vol (lattice g) H ∧
        (point s).vol (lattice g) H ≤ (1 + δ) ^ Fintype.card Ix * (modulus g ^ n * (polarised s 1 1).size) := by
      have p := pol_of_fits f 1 ▸ (polarised s g 1).posDef
      rw [one_smul] at h
      rw [← vol_eq f, ← Torus.vol_smul]; exact ⟨Congr.vol_mono p h.1, Congr.vol_mono (by simpa using p.add_posSemidef h.1) h.2⟩
    have e : (point s).vol (lattice g) ((u / k) • H) = Q.p ^ n * (point s').vol (lattice 1) (u • z.H) := by
      rw [Torus.vol_smul, Torus.vol_smul, vol, Torus.vol_nsmul, h.2.2.2.1, one, mul_one, div_pow, Nat.cast_pow]; field
    obtain ⟨a, b⟩ := both f above
    obtain ⟨c, d⟩ := both A.fits A.above
    rw [map_one, one_pow, one_mul, size_type s' s] at c d
    constructor <;> refine le_of_mul_le_mul_right ?_ size
    · grw [a, e, d, mul_assoc, mul_left_comm]
    grw [mul_assoc, ← b, e, ← c]
  have lim {a b : ℝ} (h : ∀ δ > 0, a ≤ (1 + δ) ^ Fintype.card Ix * b) : a ≤ b :=
    ge_of_tendsto (tendsto_nhdsWithin_of_tendsto_nhds (s := .Ioi 0) (Continuous.tendsto' (by fun_prop) 0 b (by simp))) (eventually_nhdsWithin_of_forall h)
  exact (pow_left_inj₀ (modulus_pos g).le (Nat.cast_nonneg _) n_ne_zero).1 (le_antisymm (lim (key · · |>.1)) (lim (key · · |>.2)))

theorem point_twist {p} [Fact p.Prime] {k l : Full D} (h : Agree p k l) (Λ : Submodule ℤ D) [Λ.IsLattice ℚ] (z) :
    (omits_empty (p := p)).point Λ (z * l) = omits_empty.point Λ (z * k) := omits_empty.point_congr fun v n m => by rw [map_mul, map_mul, h v n m]

theorem carries_twist {p} [Fact p.Prime] {k l : (Full D)ˣ} (h : Agree p k.1 l.1) (g) :
    Carries (lattice (k * g)) (lattice g) p l.1 ∧ Carries (lattice g) (lattice (k * g)) p l⁻¹.1 := by
  have inv : Agree p k⁻¹.1 l⁻¹.1 := fun v n m => congr((($(Units.ext (u := Units.map (Addr.fin v n).toMonoidHom k) (v := Units.map (Addr.fin v n).toMonoidHom l) (h v n m)))⁻¹).1)
  simp only [omits_empty.carries_iff, point_twist h, point_twist inv]
  constructor <;> exact fun a m => point_eq_zero (by simpa [mem_lattice, mul_assoc] using m)

theorem At.exchange {α : Type} {a : α → D × ℝ} {x y : Problem D Ix α} {Q} {I : Inert s' s Q} {k : (Full D)ˣ} {N} {r δ' ε : ℝ} (A : At s g a w u δ x)
    (B : At s' (k * g) a w r δ' y) (diff : symmDiff s' s = {column}) (frame : y.frame = 1) (fine : Fine g a N) (l : N < Q.p) (mod : modulus k = Q.p)
    (agree : Agree Q.p k.1 I.twist.1) (target : Standard Q.p (CM.lattice g)) (source : Standard Q.p (CM.lattice (k * g)))
    (near : ∀ a, u * quad s x.H (a * realMat I.twist.1) ≤ r * quad s' y.H a ∧ r * quad s' y.H a ≤ (1 + ε) * (u * quad s x.H (a * realMat I.twist.1))) :
    Congr.Exchange I (r / u) ε y x := by
  refine ⟨B.torus, frame, B.lattice ▸ source, A.lattice ▸ target, ?_, ?_, fun j => ?_, fun j => ?_, fun i => ?_, fun j => ?_, fun a => ?_, fun a => ?_⟩
  · simp only [A.lattice, B.lattice]; exact (carries_twist agree g).1
  · simp only [A.lattice, B.lattice]; exact (carries_twist agree g).2
  · rw [B.lattice, Submodule.mkQ_apply, (Submodule.Quotient.eq _).2 (sub_torsion_mem.2 (B.site j))]
    exact ⟨N, (Nat.coprime_of_lt_prime fine.pos.ne' l Q.prime).symm, (Submodule.Quotient.mk_eq_zero _).2 (smul_torsion_mem.2 (fine.order j))⟩
  · have (Λ : Submodule ℤ D) [Λ.IsLattice ℚ] (e : Λ = CM.lattice g) {z} (m : z * g.1 ∈ integers) : (omits_empty (p := Q.p)).point Λ z = 0 := by subst e; exact point_eq_zero m
    refine (omits_empty (p := Q.p)).eventually_iff.2 ?_
    rw [point_twist agree, ← (omits_empty (p := Q.p)).point_of, ← sub_eq_zero, ← map_sub]
    exact this _ A.lattice (by simpa [sub_mul, mul_assoc] using sub_mem (B.site j) (A.site j))
  · by_cases c : i.1 = column <;> simp [A.weight, B.weight, diff, c, mod, div_eq_mul_inv]
  · rw [B.order, A.order, div_div_div_cancel_right₀ A.u_pos.ne']
  · rw [div_mul_eq_mul_div, le_div_iff₀ A.u_pos]; linarith [near a]
  rw [div_mul_eq_mul_div, div_le_iff₀ A.u_pos]; linarith [near a]

theorem exists_twist (one : (symmDiff s s').ncard = 1) : ∀ᶠ P in Prime.large, P.Inert → ∃ (t : Idele M) (Q : QPlace) (I : Inert s s' { Q with K := Congr.inertField }), P.Has Q ∧
    inorm t = P.p ∧ (∀ v : Place M, (Q.p : 𝓞 M) ∈ v.asIdeal → ev v t.1 = 1) ∧ realMat (Special.std.idele t).1 = realMat I.twist.1 ∧ Agree Q.p (Special.std.idele t).1 I.twist.1 := by
  obtain ⟨N, h⟩ := large_iff.1 (Congr.exists_inertField.choose_spec.and (eventually_standard 1))
  filter_upwards [eventually_lt N] with P l ⟨σ, frob, conj⟩
  obtain ⟨Q, has⟩ := P.exists_has
  obtain ⟨⟨-, model, inert⟩, standard⟩ := h Q (has.p_eq ▸ l)
  obtain ⟨I⟩ := inert σ (has.frobenius frob) (fun τ => RingHom.ext fun m => by
    let _ := (type ∅ column).toAlgebra
    obtain ⟨f, e⟩ : ∃ f : M ≃ₐ[ℚ] M, ∀ m, type ∅ column (f m) = τ m := ⟨τ.toRatAlgHom.restrictNormal' M, τ.toRatAlgHom.restrictNormal_commutes M⟩
    rw [RingHom.comp_apply, RingHom.comp_apply, ← e, ← e]
    exact ((conj _).trans (type_of_mem (Set.mem_singleton _) _)).trans
      congr(type ∅ column ($(mul_comm' ((IsCMField.complexConj M).restrictScalars ℚ) f) m))) s s'
  obtain ⟨t, e⟩ := exists_ideleM I.commute
  obtain ⟨t, triv, real, agree⟩ := e ▸ exists_agree Q.prime.ne_zero t
  have x := standard t triv
  have y := standard 1 (by simp)
  have c := carries_twist agree 1
  simp only [mul_one, map_one] at x y c
  refine ⟨t, Q, I, has, ?_, triv, real, agree⟩
  rw [← has.p_eq, ← Special.std.modulus_idele]; exact modulus_twist (Q := { Q with K := Congr.exists_inertField.choose }) I one (Special.idele_mem_fits ..) real (model _ _ x).some (model _ _ y).some x y c.1 c.2

theorem exists_exchange {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) [HasAdic W] (diff : symmDiff s' s = {column}) : ∃ t : Prime → Idele M, (∀ P, inorm (t P) = P.p) ∧
    ∀ {α : Type} [Finite α] {w} (a : α → D × ℝ) {g}, 0 < w → g ∈ fits {column} →
      Precedes W (conf W w a s g 1) (fun u => conf W w a s' (Special.std.idele u * g) 1) fun P u => P.Inert ∧ t P = u := by
  obtain ⟨p₀, h⟩ := exists_of_large (exists_twist (s := s') (s' := s) (by simp [diff]))
  choose t twist using h
  refine ⟨fun P => if h : p₀ < P.p.1 ∧ P.Inert then t P h.1 h.2 else realIdele M (-Real.log P.p), fun P => ?_, fun {α _ w} a g p f => ?_⟩
  · dsimp only; split; exacts [let ⟨_, _, _, h, _⟩ := twist P (‹_ ∧ _›).1 (‹_ ∧ _›).2; h, by simpa using Real.exp_log (Nat.cast_pos.2 P.p.2.pos)]
  have f := f.resolve_left (Set.singleton_ne_empty _)
  obtain ⟨C, bound⟩ := exists_bounded (polarised s 1 1) p (a · |>.2)
  obtain ⟨N, fine⟩ := exists_fine g a
  refine precedes W bound fun δ m => ?_
  obtain ⟨ε, spec, ε0, εδ⟩ := ((Congr.Exchange.specialises α s m.1 m.2.le).and (Ioo_mem_nhdsGT m.1)).exists
  have sq : (1 + ε / 3) * (1 + ε / 3) ≤ 1 + ε := by nlinarith [m.2]
  obtain ⟨u, x, A, frame, col⟩ := exists_at_columns (δ := ε / 3) f s a p (by positivity)
  obtain ⟨v, v0, floor⟩ := exists_floor (s := s') (w := (1 + ε / 3) * w) (δ := ε / 3) (.inr f) (by positivity) (by positivity)
  have u0 := A.u_pos
  obtain ⟨h, h0, spec⟩ := spec x A.torus (frame.trans axes_one) col (fun i j e => by rw [A.weight, A.weight, e]) (v / u) (by positivity)
  obtain ⟨p₁, spec⟩ := large_iff.1 (spec.and (eventually_standard g))
  have near := (above_iff s (isHermitian_polar A.fits) x.ample.posDef.1).1 A.above
  simp only [quad_polar A.fits] at near
  have pos (a) : 0 ≤ w * quad ∅ (polar ∅ 1) a := mul_nonneg p.le (re_herm_nonneg (posDef_polar (holo_one _) isUnit_one) _)
  refine ⟨u, x, { A with above := (above_iff s (isHermitian_polar A.fits) x.ample.posDef.1).2 fun a => ?_ }, frame, h, h0, ?_⟩
  · rw [quad_polar A.fits]; exact ⟨(near a).1, (near a).2.trans (mul_le_mul_of_nonneg_right (by linarith) (pos _))⟩
  filter_upwards [eventually_lt p₀, eventually_lt p₁, eventually_lt N] with P l₀ l₁ lN _ ⟨inert, e⟩
  rw [← e, dite_eq_left ⟨l₀, inert⟩]
  specialize twist P l₀ inert
  generalize t P l₀ inert = t at twist
  obtain ⟨Q, I, has, norm, triv, real, agree⟩ := twist
  rw [← has.p_eq] at l₁ lN norm
  obtain ⟨spec, standard⟩ := spec Q l₁
  obtain ⟨H, ample, r, le, close⟩ := floor t (norm ▸ mod_cast Q.prime.pos)
  have fit : Special.std.idele t * g ∈ fits s' := mul_mem (Special.idele_mem_fits s' t) (.inr f)
  have upper (a) := (close a).2.trans (le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_right sq (pos (a * realMat (Special.std.idele t * g).1))))
  have near (a) := near (a * realMat I.twist.1)
  simp only [mul_assoc _ (realMat I.twist.1), show realMat I.twist.1 * realMat g.1 = realMat (Special.std.idele t * g).1 by simp [real]] at near
  obtain ⟨y, B, frame, rfl⟩ : ∃ y, At s' (Special.std.idele t * g) a w r δ y ∧ y.frame = axes 1 ∧ y.H = H := by
    refine ⟨.of (polarised s' (Special.std.idele t * g) 1) (fun j => (torsion (Special.std.idele t * g) (a j).1, (a j).2)) ample r,
      ⟨p, v0.trans_le le, fit, rfl, rfl, fun _ => torsion_spec .., fun _ => rfl, fun _ => rfl, (above_iff s' (isHermitian_polar fit) ample.posDef.1).2 fun a => ?_⟩, rfl, rfl⟩
    rw [quad_polar fit]
    exact ⟨le_trans (by linarith [mul_nonneg ε0.le (pos (a * realMat (Special.std.idele t * g).1))]) (close a).1, (upper a).trans (mul_le_mul_of_nonneg_right (by linarith) (pos _))⟩
  refine ⟨Q, y, r / u, has, ?_, spec s' I _ _ (by gcongr) (A.exchange B diff (frame.trans axes_one) fine lN ((Special.std.modulus_idele t).trans norm) agree
    (by simpa only [map_one, one_mul] using standard 1 (by simp)) (standard t triv) fun a =>
      ⟨by linarith [(near a).2, (close a).1], (upper a).trans (mul_le_mul_of_nonneg_left (near a).1 (by positivity))⟩)⟩
  rw [div_mul_cancel₀ _ u0.ne']; exact B.gives W (by rwa [Bounded, size_type s' s]) (B := 1) (.inl frame)

end SteinbergForms.Legs.Heights
