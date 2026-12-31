import Gln.GaussianModel.SteinbergForms.Legs.Points.Ideles
import Gln.GaussianModel.SteinbergForms.Legs.Points.Roundness
import Gln.GaussianModel.SteinbergForms.Legs.Points.FlagIdeals
import Gln.GaussianModel.SteinbergForms.Legs.Points.NearbyPolarisations
import Gln.GaussianModel.SteinbergForms.Theta.Torus.PolarisationClasses
import Gln.GaussianModel.SteinbergForms.Theta.Value

noncomputable section
namespace SteinbergForms.CM
open NumberField GaussianFoundations Maass Abelian Theta Filter Topology Matrix
open scoped Classical ComplexOrder

variable [Datum] {τ : Scale} {L : Lin} [World L] (W : AllFields τ L) [HasAdic W] {α : Type} [Finite α] {w ε : ℝ}

def axesOf (B : InfinitePlace F → Mat Qbar) : Matrix Ix Ix Qbar := .of fun k l => if k.1.1 = l.1.1 ∧ k.2 = l.2 then B k.1.1 l.1.2 k.1.2 else 0

theorem axes_eq_axesOf (B) : axes B = axesOf fun w => if w = place then B else 1 := rfl

theorem axesOf_mul (B B') : axesOf (B * B') = axesOf B' * axesOf B := by
  ext ⟨⟨w, j⟩, i⟩ ⟨⟨w', j'⟩, i'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_eq_single w fun _ h => by simp [axesOf, h.symm]]
  by_cases a : w = w' <;> by_cases b : i = i' <;> simp [axesOf, a, b, Matrix.mul_apply, mul_comm]

theorem polar_pullback {s g h} {P : Matrix Ix Ix ℂ} (e : ∀ a, P *ᵥ coords s a = coords s (a * g)) (a : Holo s h) (b : Holo s (g * h)) :
    Pᴴ * polar s h * P = polar s (g * h) := ext_coordsOf s (period s) fun x y => by
  have (H : Matrix Ix Ix ℂ) (x y) : herm (Pᴴ * H * P) x y = herm H (P *ᵥ x) (P *ᵥ y) := by simp only [herm, star_mulVec, dotProduct_mulVec, vecMul_vecMul]
  rw [← coords, this, e, e, herm_polar a, herm_polar b, mul_assoc, mul_assoc]

def typeMat (s : Set Col) (δ : D) (w : InfinitePlace F) : Mat Qbar := .of fun i j => embeddingQbar w ((if (w, j) ∈ s then IsCMField.complexConj M else 1) (matM δ i j))

theorem typeMat_empty (δ) : typeMat ∅ δ place = algebraicMatrixRep δ := by ext; simp [typeMat, algebraicMatrixRep]

theorem family_mul (h : 0 < w) {s g} {δ : Dˣ} {B B' : GL (Fin n) Qbar} (f : g ∈ fits s) (o : s = ∅ ∨ δ.1 ∈ Set.range (ofM : M → D))
    (d : (B'.1 * typeMat s δ place * B⁻¹.1).IsDiag) (γ t) : (family W s (Alg.unitOf FullAdeleRing δ * g) B' γ t w).Equiv (family W s g B γ t w) := by
  have f' : Alg.unitOf FullAdeleRing δ * g ∈ fits s := mul_mem (o.imp_right fun ⟨x, e⟩ w => by simp [← e, mats_ofM]) f
  have mat : (mulHom s 1 δ o).mat = axesOf (typeMat s δ) := by
    ext ⟨⟨w, j⟩, i⟩ ⟨⟨w', j'⟩, i'⟩
    by_cases a : w = w' <;> by_cases b : i = i' <;> simp [mulHom, axesOf, typeMat, eq_comm (a := w'), a, b]
  have pol : (mulHom s 1 δ o).cls (polarised s g B).pol = (polarised s (Alg.unitOf FullAdeleRing δ * g) B').pol := by
    have := holo_of_fits f'
    rw [pol_of_fits f, pol_of_fits f']
    rw [Units.val_mul, map_mul] at this ⊢
    have c : Continuous (coords s) := (coords s).toContinuousLinearEquiv.continuous
    exact polar_pullback (fun a => (dense_mats D).induction_on a (isClosed_eq (by fun_prop) (by fun_prop)) fun a => by
      simpa [emb_point] using ((mulHom s 1 δ o).emb_map a).symm) (holo_of_fits f) this
  have unit : IsUnit (mulHom s 1 δ o).mat := by
    have := isUnit_of_mul_isUnit_right (pol.symm ▸ (Polarised.posDef _).isUnit : IsUnit ((mulHom s 1 δ o).cls _))
    rwa [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det, isUnit_map_iff, ← isUnit_iff_isUnit_det] at this
  let φ : ((polarised s (Alg.unitOf FullAdeleRing δ * g) B').scale t).Isogeny ((polarised s g B).scale t) :=
    ⟨mulHom s 1 δ o, by simp [mem_lattice_unitOf], by rw [Polarised.scale_pol, Polarised.scale_pol, ← pol]; simp only [Torus.Hom.cls, Matrix.mul_smul, Matrix.smul_mul],
    fun ν f => pull_mem_ideal (T := axes B⁻¹.1 * ((mulHom s 1 δ o).mat * axes B')) (funext (by simp)) unit
      (show _ = axes B * _ by rw [← mul_assoc, ← axes_mul, B.inv_mul, axes_one, one_mul]; rfl) <| by
      rintro ⟨⟨w, j⟩, i⟩ ⟨⟨w', j'⟩, i'⟩ l
      simp only [mat, axes_eq_axesOf, ← axesOf_mul]
      refine ite_eq_right_iff.2 fun ⟨(a : w = w'), _⟩ => ?_
      subst a
      obtain rfl : w = place := by_contra fun a => by simp [a] at l
      simpa only [Pi.mul_apply, ↓reduceIte] using d (show j' ≠ j by rintro rfl; exact l.false)⟩
  convert φ.equiv W γ (by simp [φ, mem_lattice_unitOf]) 0 h |>.comap fun a : D × ℝ => (torsion (Alg.unitOf FullAdeleRing δ * g) a.1, a.2) using 1
  exacts [rfl, .symm <| Config.ext rfl <| funext fun a => Polarised.ker_congr W γ _ _ _ <|
    (sub_torsion_mem (g := g)).2 (by simpa [φ, mul_assoc] using torsion_spec (Alg.unitOf FullAdeleRing δ * g) a.1)]

theorem family_unitOf (h : 0 < w) (δ g B γ t) : (family W ∅ (Alg.unitOf FullAdeleRing δ * g) (B * glQ δ⁻¹) γ t w).Equiv (family W ∅ g B γ t w) :=
  family_mul W h (.inl rfl) (.inl rfl) (by
    rw [typeMat_empty]; show (B * glQ δ⁻¹ * glQ δ * B⁻¹).1.IsDiag
    rw [map_inv, inv_mul_cancel_right, mul_inv_cancel]; exact isDiag_one) γ t

theorem family_diag (h : 0 < w) (x : CM.Special) (a g γ t) : (family W ∅ (x.idele (Ideles.diag a) * g) x.frame γ t w).Equiv (family W ∅ g x.frame γ t w) := by
  rw [x.idele_diag]; exact family_mul W h (.inl rfl) (.inl rfl) (by rw [typeMat_empty]; exact x.isDiag a) γ t

theorem family_diag_mixed (h : 0 < w) {g} (f : g ∈ fits {column}) (a γ t) :
    (family W {column} (Special.std.idele (Ideles.diag a) * g) 1 γ t w).Equiv (family W {column} g 1 γ t w) := by
  rw [Special.idele_diag]; exact family_mul W h f (.inr ⟨a.1, rfl⟩) (fun i j e => by simp [typeMat, matM_ofM, e]) γ t

theorem family_scalar (h : 0 < w) {k : (Full D)ˣ} {a : F} (e : k.1 = Alg.of FullAdeleRing (algebraMap F D a)) (g B γ t) :
    (family W ∅ (g * k) B γ t w).Equiv (family W ∅ g B γ t w) := by
  have z : algebraMap F D a ≠ 0 := fun z => k.ne_zero (by rw [e, z, map_zero])
  rw [show g * k = Alg.unitOf FullAdeleRing (.mk0 _ z) * g from Units.ext (by simp [e, Algebra.commutes])]
  exact family_mul W h (.inl rfl) (.inl rfl) (by rw [typeMat_empty, Units.val_mk0, algebraicMatrixRep_algebraMap, ← Algebra.commutes, B.mul_inv_cancel_right]; exact isDiag_diagonal _) γ t

theorem lattice_mul {k : (Full D)ˣ} (fin : ∀ x, x * k.1 ∈ integers ↔ x ∈ integers) (g) : lattice (g * k) = lattice g :=
  Submodule.ext fun a => by rw [mem_lattice, Units.val_mul, ← mul_assoc, fin, mem_lattice]

theorem torsion_mul {k : (Full D)ˣ} (fin : ∀ x, x * k.1 ∈ integers ↔ x ∈ integers) {b} (h : Alg.of FullAdeleRing b * k.1 - Alg.of FullAdeleRing b ∈ integers) (g) :
    torsion g b - torsion (g * k) b ∈ lattice (g * k) :=
  sub_torsion_mem.2 (by simpa [sub_mul, mul_assoc] using add_mem ((fin _).2 (torsion_spec g b)) h)

theorem polarised_mul {k : (Full D)ˣ} (real : ∀ w, realMat k.1 w ∈ Matrix.unitaryGroup _ ℂ) (fin : ∀ x, x * k.1 ∈ integers ↔ x ∈ integers) (g B) :
    polarised ∅ (g * k) B = polarised ∅ g B := by
  have pol : (polarised ∅ (g * k) B).pol = (polarised ∅ g B).pol := ext_coordsOf ∅ (period ∅) fun a b => by
    have (x y : Mats) : ∑ c : Col, ∑ i, Abelian.flip ∅ c (x c.1 i c.2 * starRingEnd ℂ (y c.1 i c.2)) = ∑ w, (x w * star (y w)).trace := by
      rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun w _ => Finset.sum_comm.trans (by simp [Matrix.trace, Matrix.mul_apply])
    rw [pol_of_fits (.inl rfl), pol_of_fits (.inl rfl), ← coords, herm_polar (holo_far _), herm_polar (holo_far _), this, this]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [Units.val_mul, map_mul, Pi.mul_apply, StarMul.star_mul, mul_assoc]
    rw [← mul_assoc (realMat k.1 w), (real w).2, one_mul]
  have := (size_polarised (g := g * k) (.inl rfl) B).trans (size_polarised (g := g) (.inl rfl) B).symm
  rw [Polarised.size, Polarised.size, pol, polarised_Λ, lattice_mul fin, prod_weight, prod_weight] at this
  have := (pow_left_inj₀ (modulus_pos _).le (modulus_pos _).le n_ne_zero).1 <| inv_injective <|
    mul_left_cancel₀ (Torus.vol_pos (Λ := lattice g) (Polarised.posDef _)).ne' this
  exact Polarised.ext (lattice_mul fin g) pol rfl (funext fun _ => by simp only [polarised_weight, this])

theorem val_mul_eq (p : Pattern L D) {k : (Full D)ˣ} (real : ∀ w, realMat k.1 w ∈ Matrix.unitaryGroup _ ℂ) (fin : ∀ x, x * k.1 ∈ integers ↔ x ∈ integers)
    (site : ∀ b ∈ insert p.probe (Set.range p.site), Alg.of FullAdeleRing b * k.1 - Alg.of FullAdeleRing b ∈ integers) (g B γ t) :
    p.value (family W ∅ (g * k) B γ t) = p.value (family W ∅ g B γ t) := by
  have e {b} (m : b ∈ insert p.probe (Set.range p.site)) (w ν) : (family W ∅ (g * k) B γ t w).ker (b, ν) = (family W ∅ g B γ t w).ker (b, ν) := by
    rw [family, family, ← polarised_mul real fin g B]
    exact (Polarised.ker_congr W γ _ w ν (torsion_mul fin (site b m) g)).symm
  have : p.config (family W ∅ (g * k) B γ t) = p.config (family W ∅ g B γ t) := funext₂ fun s ν =>
    Config.ext (by rw [family, polarised_mul real fin]; rfl) (funext fun | none => e (.inl rfl) _ _ | some a => e (.inr ⟨a, rfl⟩) _ _)
  simp only [Pattern.value, Pattern.step, this]

theorem smul_mem_integersAt {v} {r : v.adicCompletion F} (h : ‖r‖ = 1) {x} : r • x ∈ integersAt v ↔ x ∈ integersAt v := by
  by_cases m : v ∈ primesOverEll
  · simp only [mem_integersAt_ell m, reducedNorm_smul₂, norm_mul, norm_pow, h, one_pow, one_mul]
  · simp only [mem_integersAt m, map_smul, norm_smul, h, one_mul]

theorem val_mul_local (p : Pattern L D) {k : (Full D)ˣ} (u : k ∈ units) (real : ∀ w, realMat k.1 w ∈ Matrix.unitaryGroup _ ℂ)
    (fin : ∀ v h, v ∉ primesOverEll → ∃ r : v.adicCompletion F, Addr.fin v h k.1 = algebraMap _ _ r ∧ ‖r‖ = 1)
    (site : ∀ b ∈ insert p.probe (Set.range p.site), ∃ q : ℕ, q.Coprime ℓ ∧ q • b ∈ lattice 1 ∧ ∀ v h, v ∉ primesOverEll → (q : 𝓞 F) ∈ v.asIdeal → Addr.fin v h k.1 = 1)
    (g B γ t) : p.value (family W ∅ (g * k) B γ t) = p.value (family W ∅ g B γ t) := by
  have keep v h x : x * Addr.fin v h k.1 ∈ integersAt v ↔ x ∈ integersAt v := by
    by_cases m : v ∈ primesOverEll
    · simp only [mem_integersAt_ell m, map_mul, norm_mul, Addr.reducedNorm_finiteComponent, show ‖Away.fin v h (reducedNorm₂ k.1)‖ = 1 from u v m, mul_one]
    · obtain ⟨r, e, o⟩ := fin v h m
      rw [e, ← Algebra.commutes, ← Algebra.smul_def, smul_mem_integersAt o]
  refine val_mul_eq W p real (fun x => by simp only [mem_integers_iff, map_mul, keep]) (fun b m => mem_integers_iff.2 fun v h => ?_) g B γ t
  obtain ⟨q, c, l, one⟩ := site b m
  rw [map_sub, map_mul]
  by_cases d : (q : 𝓞 F) ∈ v.asIdeal
  · rw [one v h (fun m => Ideal.IsPrime.notMem_of_isCoprime_of_mem c.cast d (mem_primesOverEll.1 m)) d]; simp
  have := mem_integers_iff.1 (mem_lattice.1 l) v h
  rw [Units.val_one, mul_one, map_nsmul, map_nsmul, ← Nat.cast_smul_eq_nsmul (v.adicCompletion F),
    smul_mem_integersAt ((Ideles.norm_nat_le v q).eq_of_not_lt (by simpa only [← Ideles.norm_int_lt_iff, map_natCast] using d))] at this
  exact sub_mem ((keep v h _).2 this) this

theorem val_mul_units (p : Pattern L D) {k : (Full D)ˣ} (u : k ∈ units) (real : ∀ w, realMat k.1 w ∈ Matrix.unitaryGroup _ ℂ)
    (fin : ∀ v h, v ∉ primesOverEll → Addr.fin v h k.1 = 1) (site : ∀ b ∈ insert p.probe (Set.range p.site), PrimeTo ℓ b) (g B γ t) :
    p.value (family W ∅ (g * k) B γ t) = p.value (family W ∅ g B γ t) :=
  val_mul_local W p u real (fun v h m => ⟨1, by simp [fin v h m]⟩) (fun b m => (site b m).imp fun _ c => ⟨c.1, c.2, fun v h m _ => fin v h m⟩) g B γ t

theorem val_mul_central (p : Pattern L D) {k : (Full D)ˣ} (u : k ∈ units) (real : ∀ w, realMat k.1 w ∈ Matrix.unitaryGroup _ ℂ) {q : ℕ} (c : q.Coprime ℓ)
    (fin : ∀ v h, v ∉ primesOverEll → ∃ r : v.adicCompletion F, Addr.fin v h k.1 = algebraMap _ _ r ∧ ‖r‖ = 1 ∧ ((q : 𝓞 F) ∈ v.asIdeal → r = 1))
    (site : ∀ b ∈ insert p.probe (Set.range p.site), q • b ∈ lattice 1) (g B γ t) : p.value (family W ∅ (g * k) B γ t) = p.value (family W ∅ g B γ t) :=
  val_mul_local W p u real (fun v h m => (fin v h m).imp fun _ e => ⟨e.1, e.2.1⟩)
    (fun b m => ⟨q, c, site b m, fun v h m d => (fin v h m).elim fun _ e => by rw [e.1, e.2.2 d, map_one]⟩) g B γ t

theorem family_near (h : 0 < w) (a : α → D × ℝ) (s) (e : 0 < ε) : ∀ᶠ l : CM.Label in 𝓝 (1, 0), l.1 ∈ fits s → ∀ g ∈ fits s, ∀ B γ t,
    ((family W s (g * l.1) B γ (t + l.2) w).comap a).Below ((family W s g B γ t w).comap a) ε := by
  have := Fintype.ofFinite α
  let d := Fintype.card Ix
  obtain ⟨c, o, small⟩ : ∃ c > (1 : ℝ), 1 - 1 / c ^ d / c ^ d + (1 - 1 / c ^ d) + ∑ k, |((a k).2 - (a k).2 / c) * (a k).2 ^ (d - 1) / (w ^ d * (polarised s 1 1).size)| < ε :=
    Eventually.exists_gt <| ContinuousAt.eventually_lt (.add (by fun_prop (disch := simp)) (tendsto_finsetSum _ fun _ _ => ContinuousAt.tendsto (by fun_prop (disch := simp))))
      continuousAt_const (by simpa)
  have one := (posDef_polar (holo_one s) isUnit_one).smul (sub_pos.2 o)
  have fst := continuous_fst.tendsto ((1, 0) : CM.Label)
  filter_upwards [fst.eventually eventually_mul_mem,
    eventually_all.2 fun k => ContinuousAt.eventually_mem (f := fun l : CM.Label => Alg.of FullAdeleRing (a k).1 * l.1.1 - Alg.of FullAdeleRing (a k).1) (x := (1, 0)) (by fun_prop)
      (isOpen_integers.mem_nhds (by simp)),
    (Continuous.tendsto' (f := fun l : CM.Label => c • polar s 1 - l.2.exp • polar s (realMat l.1.1)) (by fun_prop) (1, 0) _ (by simp [sub_smul])).eventually (eventually_posDef one),
    ContinuousAt.eventually_lt (f := fun _ : CM.Label => 1) (g := fun l => c * l.2.exp) (x₀ := (1, 0)) (by fun_prop) (by fun_prop) (by simpa),
    ContinuousAt.eventually_lt (f := fun _ : CM.Label => 1) (g := fun l => c * l.2.exp * modulus l.1) (x₀ := (1, 0)) (by fun_prop) (by fun_prop) (by simpa)]
    with l fin site pos short long m g f B γ t
  have := below_of_near W γ (y := (polarised s (g * l.1) B).scale (t + l.2)) (z := (polarised s g B).scale t) o.le (lattice_mul fin g) rfl
    (by rw [size_eq f, size_eq (mul_mem f m)]) ?_ (fun k => ?_) h (fun k => torsion g (a k).1) fun k => (a k).2
  · rw [size_eq f] at this
    convert this.mono small.le using 1
    exacts [.symm (Config.ext rfl (funext fun k => Polarised.ker_congr W γ _ w _ (torsion_mul fin (site k) g))), rfl]
  · have e a := (mulMat_mulVec (holo_of_fits f) 1 a).trans (by rw [one_mul])
    have := ((pos (((posDef_polar (holo_one s) isUnit_one).smul (one_pos.trans o)).1.sub
      ((posDef_polar (holo_of_fits m) (l.1.isUnit.map realMat)).smul l.2.exp_pos).1)).posSemidef.conjTranspose_mul_mul_same (mulMat s 1 (realMat g.1))).smul t.exp_pos.le
    simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul] at this
    rw [polar_pullback e (holo_one s) (by simpa using holo_of_fits f), polar_pullback e (holo_of_fits m) (by simpa using holo_of_fits (mul_mem f m)), mul_one, smul_sub] at this
    rwa [Polarised.scale_pol, Polarised.scale_pol, pol_of_fits f, pol_of_fits (mul_mem f m), smul_comm, Real.exp_add, mul_smul, Units.val_mul, map_mul]
  · have := modulus_pos g
    have := modulus_pos l.1
    simp only [Polarised.scale_weight, polarised_weight, map_mul, Real.exp_add]
    split <;> field_simp <;> linarith

theorem exists_regular_all : ∃ d, ∃ c > 0, ∀ {s g B}, s = ∅ ∨ B = 1 → g ∈ fits s → ∀ (p : Pattern L D) γ t, p.Regular (family W s g B γ t) d c :=
  let ⟨C, r⟩ := CM.exists_round
  let ⟨c, o, h⟩ := Polarised.exists_regular Ix C
  ⟨_, c, o, fun k f _ _ t => Pattern.regular_push.1 (h (r k f t) W _ _)⟩

theorem exists_regular : ∃ d, ∃ c > 0, ∀ {s g B}, s = ∅ ∨ s = {column} ∧ B = 1 → g ∈ fits s → 1 ≤ modulus g →
    ∀ (p : Pattern L D) γ t, p.Regular (family W s g B γ t) d c :=
  let ⟨d, c, o, h⟩ := exists_regular_all W
  ⟨d, c, o, fun k f _ => h (k.imp_right And.right) f⟩

theorem exists_regular_point {s g B} (k : s = ∅ ∨ s = {column} ∧ B = 1) (f : g ∈ fits s) : ∃ d c, ∀ (p : Pattern L D) γ t, p.Regular (family W s g B γ t) d c :=
  let ⟨d, c, _, h⟩ := exists_regular_all W
  ⟨d, c, h (k.imp_right And.right) f⟩

end SteinbergForms.CM
