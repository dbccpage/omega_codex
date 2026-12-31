import Gln.GaussianModel.SteinbergForms.Local.Main
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.FilledFibreCovering
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HoweMooreMixing

noncomputable section

namespace SteinbergForms.Local.Choice
open GaussianFoundations.Galois RankTwoForms Filter Set Theta MeasureTheory
open GaussianFoundations (Lin Tensor)
open Maass (Scale)
open scoped Topology MatrixGroups
open SteinbergRankThree.Half (Cl)
open SteinbergForms.Leaf (Shtuka Roots)
open SteinbergForms.Cover.Points (Pos)
open Matrix.SpecialLinearGroup (transvection transvection_coe toGL)

variable [Datum] [SteinbergRankThree.Datum] (c : Choice)

local notation "flip" => Cover.Points.flip

def rat : Gamma D →* Pos c.𝔭 := (flip).toMonoidHom.comp c.𝔭.diag

@[irreducible] def lift : Pos c.𝔭 →* NormOneGroup D FullAdeleRing := c.𝔭.removed.sl.symm.toMonoidHom.comp ((MonoidHom.prodMap (.id _) (Pi.constMonoidHom Unit _)).comp (flip).toMonoidHom)

@[fun_prop] theorem continuous_lift : Continuous c.lift := by
  rw [lift, MonoidHom.coe_comp, MonoidHom.coe_comp]
  exact c.𝔭.removed.sl.symm.continuous.comp ((continuous_id.prodMap (continuous_pi fun _ => continuous_id)).comp (flip).continuous)

theorem sl_lift (a) : c.𝔭.removed.sl (c.lift a) = (a.1, fun _ => (flip a).2) := by rw [lift, MonoidHom.comp_apply]; exact c.𝔭.removed.sl.apply_symm_apply _

theorem toGL_flip (a : Pos c.𝔭) : toGL (flip a).2 = contra (toGL a.2) := Units.ext (by rw [val_contra, ← map_inv]; rfl)

@[simp] theorem away_lift (a) : c.away (c.lift a).1 = a.1.1 := congr($(c.sl_lift a).1.1)

@[simp] theorem mat_lift (a) : c.mat (c.lift a).1 = toGL a.2 := by
  rw [mat, MonoidHom.comp_apply, show c.𝔭.full.glAt (c.lift a).1 = toGL (flip a).2 from Units.ext congr(($(c.sl_lift a).2 ()).1), toGL_flip, contra_contra]

theorem ae_exists_transvection_orbit_mem_nhds {i o : Fin n} (ne : i ≠ o) {U : Set (Pos c.𝔭)} {w} (m : U ∈ 𝓝 w) : ∀ᵐ z, ∃ t γ, U ∈ 𝓝 (c.rat γ * (z * (1, transvection ne t))) := by
  let a (t : ℚ_[ℓ]) : Pos c.𝔭 := flip (1, transvection ne t)
  let A := {z : Pos c.𝔭 | ∃ γ, flip (c.𝔭.diag γ * z) ∈ interior U}
  let B := {z | ∀ t, z * a t ∉ A}
  have oA : IsOpen A := by simpa only [A, ofPred_exists] using! isOpen_iUnion fun γ => isOpen_interior.preimage ((flip).continuous.comp (continuous_const_mul (c.𝔭.diag γ)))
  have cB : IsClosed B := by simpa only [B, ofPred_forall] using! isClosed_iInter fun t => oA.isClosed_compl.preimage (continuous_mul_const (a t))
  have pA (γ z) : c.𝔭.diag γ * z ∈ A ↔ z ∈ A := (Equiv.mulRight γ).exists_congr fun δ => by rw [Equiv.coe_mulRight, map_mul c.𝔭.diag, mul_assoc]
  have null {S : Set (Pos c.𝔭)} (p : ∀ γ z, c.𝔭.diag γ * z ∈ S ↔ z ∈ S) (h : (IsLattice.prob c.𝔭.diag).real S = 0) : volume S = 0 := by
    classical
    simpa using indicator_ae_eq_zero.1 (Howe.ae_eq_of_prob (d := c.𝔭.diag) (f := S.indicator 1) (φ := 0) (fun γ z => by simp only [indicator_apply, p]; rfl) (fun _ _ => rfl)
      (indicator_meas_zero ((measureReal_eq_zero_iff).1 h)))
  have far : Tendsto a (cocompact _) ((cocompact _).comap Prod.snd) := tendsto_comap_iff.2 (Function.LeftInverse.isClosedEmbedding
    (f := fun s : SL(n, ℚ_[ℓ]) => -s.1 o i) (g := (a · |>.2)) (fun t => by simp [a, Cover.Points.flip_snd, Matrix.SpecialLinearGroup.transvection_inv, transvection_coe, ne])
    (Filling.Ergodic.continuous_entry o i).neg ((flip).continuous.comp (continuous_const.prodMk (continuous_induced_rng.2 (continuous_const.add
      (continuous_matrix fun _ _ => continuous_id.if_const _ continuous_const))))).snd).tendsto_cocompact
  have t := (c.𝔭.mixing_snd.tendsto (f := A.indicator 1) (ψ := B.indicator 1) (fun γ z => by classical simp only [indicator_apply, pA]; rfl)
    (measurable_one.indicator oA.measurableSet) ⟨1, fun z => by by_cases h : z ∈ A <;> simp [h]⟩ ((integrable_const 1).indicator cB.measurableSet)).comp far
  have z (t z) : A.indicator 1 (z * a t) * B.indicator 1 z = (0 : ℝ) := by by_cases h : z ∈ B; exacts [by rw [indicator_of_notMem (h t), zero_mul], by simp [h]]
  simp only [Function.comp_def, z, integral_zero, tendsto_const_nhds_iff, integral_indicator_one oA.measurableSet, integral_indicator_one cB.measurableSet, zero_eq_mul] at t
  replace t := null (fun γ z => by simp only [B, mem_ofPred, mul_assoc, pA])
    (t.resolve_left fun h => oA.measure_ne_zero volume ⟨flip w, 1, by simpa only [map_one, one_mul, Cover.Points.flip_flip] using mem_interior_iff_mem_nhds.2 m⟩ (null pA h))
  filter_upwards [(Cover.Points.tendsto_ae _ flip).eventually (measure_eq_zero_iff_ae_notMem.1 t)] with z h
  exact (not_forall_not.1 h).imp fun t => .imp fun γ h => by simpa only [a, map_mul flip, Cover.Points.flip_flip] using! mem_interior_iff_mem_nhds.1 h

theorem frequently_near {l : Filter c.𝔭.G} [l.NeBot] (inv : ∀ h, Tendsto (· * h) l l) (s) {U : Set (Pos c.𝔭)} {z} (m : U ∈ 𝓝 z) : ∃ᶠ g in l, ∃ γ, c.rat γ * (g, s) ∈ U := by
  obtain ⟨A, a, B, b, le⟩ := mem_nhds_prod_iff.1 (((flip).continuous.tendsto' (flip z) z (Cover.Points.flip_flip z)) m)
  obtain ⟨C, k, h⟩ := c.𝔭.exists_compact_G ((continuous_mul_const (flip z).2).tendsto' 1 _ (one_mul _) b)
  choose γ p q using fun g => h g ((flip ((1, s) : Pos c.𝔭)).2 * (flip z).2⁻¹)
  obtain ⟨v, -, cl⟩ := k.exists_mapClusterPt (f := l) (tendsto_principal.2 (.of_forall p))
  refine (inv (v⁻¹ * z.1)).frequently ((cl.frequently ((continuous_mul_const (v⁻¹ * z.1)).tendsto' v z.1 (by simp) a)).mono fun g i => ⟨γ g, ?_⟩)
  have : flip (c.𝔭.diag (γ g) * flip (g * (v⁻¹ * z.1), s)) ∈ U := le ⟨by simpa only [mul_assoc] using! i, by simpa only [mem_preimage, mul_assoc, inv_mul_cancel, mul_one] using! q g⟩
  rwa [map_mul flip, Cover.Points.flip_flip] at this

variable {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [SteinbergRankThree.AdicField σ K] {I : Type} {𝒰 : Ultrafilter I} (V : ValuedPow 𝒰 1 K)

theorem family_move (g z) (a : Pos c.𝔭) : c.family V (g · * a.1.1) (fun m => (z m).translate a.2.1) = c.family V g z ∘ fun l => ((c.lift a).1 * l.1, l.2) := funext fun l => by
  simp only [family, Sections.family, Function.comp, label, map_mul, away_lift, mat_lift, c.ratio_eq_one (c.lift a).2, one_mul, mul_assoc, Units.val_mul, Shtuka.translate_mul]; rfl

variable (o : Fin n) (y : I → Roots Cl)

def fixed (z : Pos c.𝔭) := c.family V (fun _ => z.1.1) fun m => z.2.1 • Shtuka.diag o (y m)

theorem fixed_eq (g s) : c.fixed V o y (g, s) = c.family V (fun _ => 1) (linePt o (toGL s) 1 <| y ·) ∘ fun l => ((c.lift (g, 1)).1 * l.1, l.2) := by
  rw [← family_move]; simp [fixed, linePt]

theorem fixed_eq_conj (z : Pos c.𝔭) : c.fixed V o y z = c.family V (fun _ => 1) (linePt o (toGL z.2) (toGL z.2)⁻¹ <| y ·) ∘ fun l => ((c.lift z).1 * l.1, l.2) := by
  rw [← family_move, ← Matrix.SpecialLinearGroup.coe_GL_coe_matrix]; simp only [translate_linePt]; simp [fixed, linePt]

variable {c V o y} [Unbounded 𝒰] (off : Off (range y) Roots.up)
include off

theorem tame_diag : Tame (range fun m => Shtuka.diag o (y m)) := by simpa [linePt, ← range_comp'] using tame_line off o 1 1

omit off [Unbounded 𝒰] in
theorem rat_snd (γ) : (c.rat γ).2.1 = (contra.comp c.𝔭.unitMat γ.1).1 := congr($((c.toGL_flip (c.𝔭.diag γ)).trans (congrArg contra (Cover.Points.toGL_toSL _ γ))).1)

theorem eventually_lt (T : Test V.K CM.Label Address) {η η' r : ℝ} (l : η < η') {z} (h : T.count (.id _) (lower η' (c.fixed V o y z)) < r) :
    ∀ᶠ v in 𝓝 z, ∀ γ w, c.rat γ * w = v → T.count (.id _) (lower η (c.fixed V o y w)) < r := by
  obtain ⟨⟨t, a, b⟩, s, h, sr⟩ := And.intro (exists_between l) (exists_between h)
  filter_upwards [(c.tame σ).orbit_count_le c.label V (tame_diag (o := o) off) T (.id _) b (sub_pos.2 h) z]
  rintro _ k γ w rfl
  refine lt_of_le_of_lt (le_trans ?_ (k.trans_eq (add_sub_cancel ..))) sr
  have := (c.tame σ).count_le_smul V (fun _ => w.1.1) ((tame_diag (o := o) off).range_smul (toGL w.2)) γ.1 (T.vary (T.param η)) (.id _) c.label (sub_pos.2 a)
  simpa only [T.count_param, lower_lower, ← rat_snd, Matrix.SpecialLinearGroup.det_coe, norm_one, Real.log_one, add_zero, smul_smul, add_sub_cancel, sub_add_cancel] using! this

attribute [irreducible] fixed

end SteinbergForms.Local.Choice
