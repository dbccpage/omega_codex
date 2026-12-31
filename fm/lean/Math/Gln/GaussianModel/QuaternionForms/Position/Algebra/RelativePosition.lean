import Gln.GaussianModel.QuaternionForms.Position.Variety.ConeCovering
import Gln.GaussianModel.QuaternionForms.Position.QuotientsAndSubgroups.Places

noncomputable section
namespace QuaternionForms.Position
open Set Function Filter Topology MeasureTheory Walls Quaternion
open scoped ENNReal
set_option linter.unusedSectionVars false

variable {F D B R ι : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] [NRing R] [NRing B]
  {d : Const F →ᵣ R} {c : Const F →ᵣ B} {S : Scaling F D} (Δ : Disc S) (Z : Shape D)

def rel (p : Pt R) (x z : Point d) : ℍ := Classical.epsilon fun q => ∃ a, Δ.PlacesAt Z (ConfigurationRing.var F) (conf p ![x, z]) a ∧ q = (a 1)⁻¹ * a 0

variable {Δ Z} {p : Pt R} {x z : Point d} {P : Profile D}

theorem rel_comap {φ : B →ᵣ R} {u w : Point c} (h : ∀ a, φ (u a) = x a) (k : ∀ a, φ (w a) = z a) : rel Δ Z (p.comap φ) u w = rel Δ Z p x z := by
  rw [rel, rel, configuration_comap ![x, z] (fun a => by simpa using h (𝒪.ofConst F a)) (Fin.forall_fin_two.2 ⟨h, k⟩)]

theorem rel_eq (r : Z.Rigid) {x : ι → Point d} {a} (h : Δ.PlacesAt Z x p a) (i j) : rel Δ Z p (x i) (x j) = (a j)⁻¹ * a i := by
  have h : Δ.PlacesAt Z (ConfigurationRing.var F) (conf p (x ∘ ![i, j])) (a ∘ ![i, j]) := Disc.placesAt_comap_lift.2 (h.comp _)
  rw [show x ∘ ![i, j] = ![x i, x j] from (FinVec.map_eq ..).symm] at h
  obtain ⟨b, k, e⟩ := Classical.epsilon_spec (p := fun q => ∃ a, Δ.PlacesAt Z (ConfigurationRing.var F) (conf p ![x i, x j]) a ∧ q = (a 1)⁻¹ * a 0) ⟨_, _, h, rfl⟩
  rw [rel, e, h.eq_mul k r 1 0]; simp [mul_assoc, k.ne_zero]

theorem exists_placesAt (o : Δ.Obeys Z) {x : ι → Point d} (g : ∀ i, Good p (x i)) : ∃ a, Δ.PlacesAt Z x p a := o _ (fun i => (g i).1) fun i => (g i).2

theorem exp_lev {x : ι → Point d} {a} (h : Δ.PlacesAt Z x p a) (i) : Real.exp (lev p (x i)) = (‖a i‖ ^ 2)⁻¹ := by
  have : 0 < (‖a i‖ ^ 2)⁻¹ := by have := h.ne_zero i; positivity
  rw [lev, Point.depthAt, h.depth i, ENNReal.toReal_ofReal this.le, Real.exp_log this]

variable (o : Δ.Obeys Z) (r : Z.Rigid)
include o r

theorem continuousAt_rel (f : Good p x) (g : Good p z) : ContinuousAt (rel Δ Z · x z) p := by
  have this (p) : ∃ a, Good p x ∧ Good p z → Δ.PlacesAt Z ![x, z] p a := by
    by_cases h : Good p x ∧ Good p z; exacts [(exists_placesAt o (x := ![x, z]) (Fin.forall_fin_two.2 h)).imp fun _ h _ => h, ⟨0, (absurd · h)⟩]
  choose b h using this
  have n := Eventually.mono (((isOpen_good x).and (isOpen_good z)).mem_nhds ⟨f, g⟩) h
  refine continuousAt_iff_ultrafilter.2 fun u l => ?_
  obtain ⟨a, k, t⟩ := Disc.exists_tendsto_places (f := id) (l := u) (x := ![x, z]) l (Fin.forall_fin_two.2 ⟨f.1, g.1⟩) (Fin.forall_fin_two.2 ⟨f.2, g.2⟩) (l n)
  have e {p a} (k : Δ.PlacesAt Z ![x, z] p a) : rel Δ Z p x z = (a 1)⁻¹ * a 0 := by simpa using rel_eq r k 0 1
  rw [e k]
  exact (((t 1).inv₀ (k.ne_zero 1)).mul (t 0)).congr' (l (n.mono fun _ k => (e k).symm))

theorem norm_rel (f : Good p x) (g : Good p z) : ‖rel Δ Z p x z‖ = Real.exp ((lev p z - lev p x) / 2) := by
  obtain ⟨a, h⟩ := exists_placesAt o (x := ![x, z]) (Fin.forall_fin_two.2 ⟨f, g⟩)
  have := (⟨rel_eq r h 0 1, exp_lev h 0, exp_lev h 1⟩ : _ ∧ _ ∧ _)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
  simp [Real.exp_half, Real.exp_sub, this]

theorem gr_rel (f : Good p x) (g : Good p z) (off : Off P (lev p x - lev p z)) :
    gr Δ P p x z = Real.exp (lev p z) * ∫ σ, (‖rel Δ Z p x z - (Z.u σ)⁻¹‖ ^ 2)⁻¹ ∂P.measure := by
  obtain ⟨a, h⟩ := exists_placesAt o (x := ![x, z]) (Fin.forall_fin_two.2 ⟨f, g⟩)
  have s : support P ⊆ unequal D (a 0) (a 1) := fun σ m => h.mem_unequal.2 fun e => off σ (subset_closure m) <| by
    have : lev p (S.move σ z) = lev p x := congr(Real.log ($e).toReal)
    rw [← this, (g.move S σ).2]; ring
  have := (⟨rel_eq r h 0 1, exp_lev h 1, h.G_eq s⟩ : _ ∧ _ ∧ _)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
  rw [gr, Δ.greenAt_eq_green_map, this.2.2, this.1, this.2.1, ← integral_toReal (by fun_prop) (P.ae_pos.mono fun σ m => (Z.density_ne_top (s m.ne')).lt_top), ← integral_const_mul]
  congr with σ
  rw [← mul_inv, ← mul_pow, ← norm_mul]; simp [Z.density_of_bot _ _ r.bot, mul_sub, h.ne_zero]

omit o in
theorem exists_dipole (γ : D) (M : ℝ) {ε : ℝ} (e : 0 < ε) : ∃ P : Profile D, P ≠ 0 ∧ ∀ σ ∈ tsupport P, pos σ < -M ∧ ∀ a : ℍ, ‖a‖ ≤ M →
    |(‖a - (Z.u σ)⁻¹‖ ^ 2)⁻¹ - expo σ - 2 * Real.exp (pos σ / 2) ^ 3 * (a * (Z.rot γ).1).re| ≤ 2 * Real.exp (pos σ / 2) ^ 3 * ε := by
  have near := (isCompact_closedBall (0 : ℍ) M).eventually_forall_of_forall_eventually (x₀ := ((0 : ℝ), (Z.rot γ).1))
    (P := fun z a => 1 - 2 * z.1 * (a * z.2).re + z.1 ^ 2 * ‖a‖ ^ 2 ≠ 0 ∧
      |((a * z.2).re - z.1 * ‖a‖ ^ 2 / 2) / (1 - 2 * z.1 * (a * z.2).re + z.1 ^ 2 * ‖a‖ ^ 2) - (a * (Z.rot γ).1).re| < ε) fun a _ => by
    have c {f : (ℝ × ℍ) × ℍ → ℍ} (h : Continuous f) := continuous_re.comp' h
    have u := c (f := fun z => z.2 * z.1.2) (by fun_prop)
    have v := c (f := fun z => z.2 * (Z.rot γ).1) (by fun_prop)
    exact (ContinuousAt.eventually_ne (by fun_prop) (by simp)).and (ContinuousAt.eventually_lt
      (.abs (.sub (.div (by fun_prop) (by fun_prop) (by simp)) v.continuousAt)) continuousAt_const (by simpa))
  obtain ⟨θ, lt⟩ := Scaled.exists_pos (D := D)
  have t : Tendsto (fun n : ℕ => pos (γ * θ⁻¹ ^ n)) atTop atBot := by
    simpa using tendsto_atBot_add_const_left _ (pos γ) (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.atTop_mul_const lt))
  obtain ⟨U, u, V, v, s⟩ := mem_nhds_prod_iff.1 near.eventually_nhds
  obtain ⟨n, v, u, l⟩ := (((mapClusterPt_one_atTop_pow (Z.hom r.bot θ⁻¹)).frequently
    ((show Continuous fun q : S3 => (Z.hom r.bot γ * q).1 by fun_prop).tendsto' 1 _ (by simp) v)).and_eventually
    (((Real.tendsto_exp_atBot.comp (t.atBot_div_const two_pos)).eventually_mem u).and (t.eventually_lt_atBot (-M)))).exists
  have v : (Z.rot (γ * θ⁻¹ ^ n)).1 ∈ V := by rw [← Z.coe_hom r.bot, map_mul, map_pow]; exact v
  have cr : Continuous Z.rot := Z.continuous_hom r.bot
  obtain ⟨P, ne, sub⟩ := ((Profile.thin_ne_zero (γ * θ⁻¹ ^ n)).and (Profile.thin_subset ((continuous_pos.continuousAt.eventually_lt_const l).and
    ((show Continuous fun σ => (Real.exp (pos σ / 2), (Z.rot σ).1) by fun_prop).continuousAt.eventually (s ⟨u, v⟩))))).exists
  refine ⟨P, ne, fun σ m => ⟨(sub m).1, fun a b => ?_⟩⟩
  obtain ⟨z, l⟩ := (sub m).2 a (by simpa)
  have p := Real.exp_pos (pos σ / 2)
  have e : ‖a - (Z.u σ)⁻¹‖ ^ 2 * ‖Z.u σ‖ ^ 2 = 1 - 2 * Real.exp (pos σ / 2) * (a * (Z.rot σ).1).re + Real.exp (pos σ / 2) ^ 2 * ‖a‖ ^ 2 := by
    rw [← mul_pow, ← norm_mul, sub_mul, inv_mul_cancel₀ (by simp), norm_sub_sq_real, norm_mul, Z.norm_u]; simp [Shape.u, inner_def]; ring
  rw [← Z.norm_u_sq, eq_div_of_mul_eq (by simp) e, Z.norm_u]
  dsimp only at z l
  generalize k : 1 - 2 * Real.exp (pos σ / 2) * (a * (Z.rot σ).1).re + Real.exp (pos σ / 2) ^ 2 * ‖a‖ ^ 2 = N at z l ⊢
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left l.le (by positivity))
  conv_rhs => rw [← abs_of_pos (show 0 < 2 * Real.exp (pos σ / 2) ^ 3 by positivity), ← abs_mul]
  congr 1; field_simp; linear_combination k

theorem affineOn_rel {X : Set (Pt R)} {H} (s : greens Δ X x z ⊆ H) {T : Set X} {K : Set (ℝ × ℝ)} (k : IsCompact K)
    (h : ∀ p ∈ T, Good p.1 x ∧ Good p.1 z ∧ (lev p.1 x, lev p.1 z) ∈ K) (t : AffineOn H (fun p => Real.exp (lev p.1 z)) T) (q : ℍ) :
    AffineOn H (fun p => Real.exp (lev p.1 z) * (rel Δ Z p.1 x z * q).re) T := by
  have := r.span.ge (Submodule.mem_top (x := q))
  induction this using Submodule.span_induction with
  | zero => simpa using affineOn_const
  | add _ _ _ _ a b => simpa only [mul_add, re_add] using a.add b
  | smul c _ _ a => simpa only [mul_smul_comm, re_smul, smul_eq_mul, mul_left_comm c] using a.const_mul (r := c)
  | mem _ m =>
  obtain ⟨q, m, rfl⟩ := m
  obtain ⟨γ, -, m⟩ := Z.mem_image.1 m
  obtain rfl := (Z.mem_graph_of_bot r.bot).1 m
  obtain ⟨M, big, bd⟩ := (k.image (f := fun z => (z.2 - z.1, Real.exp ((z.2 - z.1) / 2), Real.exp z.2)) (by fun_prop)).isBounded.exists_pos_norm_le
  simp only [forall_mem_image, Prod.norm_mk, sup_le_iff, Real.norm_eq_abs, Real.abs_exp] at bd
  refine .of_approx fun ε e => ?_
  obtain ⟨P, ne, near⟩ := exists_dipole r γ M (div_pos e big)
  have off (z) (m : z ∈ K) : Off P (z.1 - z.2) := fun σ n e => by linarith [(near σ n).1, (abs_le.1 (bd m).1).2]
  have i : Integrable expo P.measure := P.integrable_measure (by fun_prop)
  have j : Integrable (fun σ => 2 * Real.exp (pos σ / 2) ^ 3) P.measure := P.integrable_measure (by fun_prop)
  have w : 0 < ∫ σ, 2 * Real.exp (pos σ / 2) ^ 3 ∂P.measure := (integral_pos_iff_support_of_nonneg (fun _ => by simp; positivity) j).2 (by simpa [support])
  refine ⟨_, ((affineOn_gr s k off h).add (t.const_mul (r := -∫ σ, expo σ ∂P.measure))).const_mul (r := (∫ σ, 2 * Real.exp (pos σ / 2) ^ 3 ∂P.measure)⁻¹), fun p m => ?_⟩
  obtain ⟨f, g, m⟩ := h p m
  have ae := P.ae_pos.mono fun σ n => (near σ (subset_closure n.ne')).2 _ ((norm_rel o r f g).trans_le (bd m).2.1)
  have cu := Z.continuous_u r.bot
  rw [gr_rel o r f g (off _ m)]
  generalize rel Δ Z p.1 x z = a at ae
  have l : Integrable (fun σ => (‖a - (Z.u σ)⁻¹‖ ^ 2)⁻¹) P.measure := by
    simpa using (((j.mul_const _).mono' (by fun_prop) (ae.mono fun _ => (Real.norm_eq_abs _).trans_le)).fun_add (j.mul_const (a * (Z.rot γ).1).re)).fun_add i
  have := norm_integral_le_of_norm_le (j.mul_const _) (ae.mono fun _ => (Real.norm_eq_abs _).trans_le)
  rw [integral_sub (by exact l.sub i) (j.mul_const _), integral_sub l i, integral_mul_const, integral_mul_const] at this
  generalize ∫ σ, 2 * Real.exp (pos σ / 2) ^ 3 ∂P.measure = W at w this
  refine (le_of_eq_of_le ?_ (mul_le_mul (show |Real.exp (lev p.1 z) / W| ≤ M / W by
    rw [abs_of_pos (by positivity)]; gcongr; exact (bd m).2.2) this (norm_nonneg _) (by positivity))).trans_eq (by field_simp)
  rw [Real.norm_eq_abs, ← abs_mul, abs_sub_comm]; congr 1; field_simp; ring

end QuaternionForms.Position
