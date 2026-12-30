import Gln.GaussianModel.SteinbergForms.Local.ThetaSections.LatticeLevels
import Gln.GaussianModel.SteinbergForms.Local.ThetaSections.LevelsAndColumns
import Gln.GaussianModel.SteinbergForms.Legs.Points.Defs
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Points.BasicLattice
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Places.Commuting

noncomputable section
namespace SteinbergForms.Local
open Abelian LocalThetaSections Filter Topology NumberField
open SteinbergRankThree.Half (Cl)
open Fintype (card)
open scoped Matrix Kronecker ComplexOrder

variable [Datum]

structure Large (p : ℕ) : Prop where
  notMem : ∀ v ∈ primesOverEll, (p : 𝓞 F) ∉ v.asIdeal
  separates (P : QPlace) : P.p = p → P.Separates Quad

theorem eventually_large : ∀ᶠ p in atTop, p.Prime → Large p := by
  obtain ⟨N, h⟩ := QPlace.eventually_separates Quad
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop ℓ] with p a b q
  refine ⟨fun v x y => ?_, fun P e => h P (e ▸ a)⟩
  obtain ⟨r, s, e⟩ := ((Nat.coprime_primes q Fact.out).2 b.ne').cast (R := 𝓞 F)
  exact v.isPrime.one_notMem (e ▸ add_mem (Ideal.mul_mem_left _ _ y) (Ideal.mul_mem_left _ _ (mem_primesOverEll.1 x)))

theorem LocalThetaSections.exists_quad : ∃ j : Quad →+* F, ∀ x, algebraMap F M (j x) = algebraMap Quad M x := by
  let f := (algebraMap F M).toRatAlgHom
  have l : Quad ≤ f.fieldRange := IntermediateField.adjoin_simple_le_iff.2 ⟨imag, rfl⟩
  choose j e using fun x : Quad => show ∃ y, algebraMap F M y = algebraMap Quad M x from l x.2
  refine ⟨⟨⟨⟨j, ?_⟩, fun _ _ => ?_⟩, ?_, fun _ _ => ?_⟩, e⟩ <;> apply (algebraMap F M).injective <;> simp only [e, map_one, map_mul, map_zero, map_add]

theorem LocalThetaSections.polar_mul (a b : Mats) : polar ∅ (a * b) = (mulMat ∅ 1 a)ᴴ * polar ∅ b * mulMat ∅ 1 a := by
  have : mulMat ∅ 1 (a * b) = mulMat ∅ 1 b * mulMat ∅ 1 a := Matrix.ext_iff_mulVec.2 <| (coords ∅).surjective.forall.2 fun x => by
    simp only [← Matrix.mulVec_mulVec, mulMat_mulVec (holo_far _), one_mul, mul_assoc]
  simp only [polar, this, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem LocalThetaSections.cls_polar (d g) : (mulHom ∅ 1 d (.inl rfl)).cls (polar ∅ g) = polar ∅ (mats d * g) := by
  have : (mulHom ∅ 1 d (.inl rfl)).mat.map toC = mulMat ∅ 1 (mats d) := Matrix.mulVec_injective <| (point ∅).denseRange_emb.equalizer (by fun_prop) (by fun_prop) <|
    funext fun a => (Torus.Hom.emb_map ..).symm.trans (by simp [emb_point, mulMat_mulVec (holo_far _)])
  rw [polar_mul, Torus.Hom.cls, this]

theorem LocalThetaSections.polar_real (w : ℝ) (g) : w • polar ∅ g ∈ Submodule.span ℝ {H | (point ∅).Rational H} :=
  Submodule.smul_mem _ _ (closure_minimal Submodule.subset_span (Submodule.closed_of_finiteDimensional _) (polar_mem_closure (.inl rfl)))

theorem LocalThetaSections.exists_close {ε : ℝ} (p : 0 < ε) : ∃ h > 0, ∀ᶠ u in 𝓝 (1 : Mats), IsUnit u → ∀ {g} {w w' : ℝ}, IsUnit g → 0 < w → w ≤ (1 + h) * w' → w' ≤ (1 + h) * w →
    Close (point ∅) (w • polar ∅ g) (w' • polar ∅ (g * u)) ε := by
  classical
  have one := posDef_polar (holo_far 1) isUnit_one
  have d : 0 < (polar ∅ 1).det.re := (Complex.pos_iff.1 one.det_pos).1
  obtain ⟨h, q, l⟩ := ((Continuous.tendsto' (f := fun h : ℝ => ((1 + 2 * h) * (1 + h)) ^ card Abelian.Ix) (by fun_prop) 0 1 (by simp)).eventually_lt_const
    (lt_add_of_pos_right 1 p)).exists_gt
  replace l := mul_lt_mul_of_pos_right l d
  refine ⟨h, q, ?_⟩
  filter_upwards [(Continuous.tendsto' (f := fun u => (1 + 2 * h) • polar ∅ 1 - (1 + h) • polar ∅ u) (by fun_prop) 1 _ (by module)).eventually (Theta.eventually_posDef (one.smul q)),
    ((show Continuous fun u => (1 + ε) * (polar ∅ u).det.re by fun_prop).tendsto 1).eventually_const_lt l] with u a b iu g w w' ig pw x y
  have pu := posDef_polar (holo_far u) iu
  have pw' : 0 < w' := pos_of_mul_pos_right (pw.trans_le x) (by positivity)
  have inj : Function.Injective (mulMat ∅ 1 g).mulVec := (coords ∅).surjective.forall₂.2 fun a b e => by simpa [mulMat_mulVec (holo_far g), ig.mul_left_inj] using e
  refine ⟨((1 + 2 * h) * w) • polar ∅ g, polar_real _ _, ?_, ?_, fun Λ _ => ?_⟩
  · convert (posDef_polar (holo_far g) ig).smul (show 0 < 2 * h * w by positivity) using 1; module
  · convert (((a ((one.smul (by positivity)).1.sub (pu.smul (by positivity)).1)).smul pw).add_posSemidef (pu.posSemidef.smul (sub_nonneg.2 y))).conjTranspose_mul_mul_same inj using 1
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, ← polar_mul, mul_one]; module
  obtain ⟨c, v⟩ : ∃ c, ∀ u, (point ∅).vol Λ (polar ∅ (g * u)) = c * (polar ∅ u).det.re := ⟨(point ∅).covol Λ * Complex.normSq (mulMat ∅ 1 g).det, fun u => by
    rw [show ∀ H, (point ∅).vol Λ H = (point ∅).covol Λ * H.det.re from fun _ => by unfold Torus.vol; congr!, polar_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, mul_right_comm (star _), Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
      Complex.re_ofReal_mul, ← mul_assoc]⟩
  have v₁ := mul_one g ▸ v 1
  have pc : 0 < c := pos_of_mul_pos_left (v₁ ▸ Torus.vol_pos (posDef_polar (holo_far g) ig)) d.le
  have k {w' z : ℝ} (p : 0 < w') (x : w ≤ (1 + h) * w') (l : ((1 + 2 * h) * (1 + h)) ^ card Abelian.Ix * (polar ∅ 1).det.re < (1 + ε) * z) :
      ((1 + 2 * h) * w) ^ card Abelian.Ix * (c * (polar ∅ 1).det.re) < (1 + ε) * (w' ^ card Abelian.Ix * (c * z)) := by
    refine lt_of_le_of_lt (b := ((1 + 2 * h) * ((1 + h) * w')) ^ card Abelian.Ix * (c * (polar ∅ 1).det.re)) (by gcongr) ?_
    rw [← mul_assoc (1 + 2 * h), mul_pow]; linarith [mul_lt_mul_of_pos_left l (mul_pos (pow_pos p (card Abelian.Ix)) pc)]
  simp only [Torus.vol_smul, v, v₁]
  exact ⟨k pw (by nlinarith) l, k pw' x b⟩

variable [SteinbergRankThree.Datum]

structure Choice where
  𝔭 : SplitPrime D ℓ
  num : Qbar →+* Cl
  num_embF (a) : num (CM.baseFieldEmbedding₂ a) = algebraMap _ _ (𝔭.emb a)
  integral : 𝔭.full.Integral
  large : Large ℓ

theorem exists_choice (𝔭 : SplitPrime D ℓ) (i : 𝔭.full.Integral) (l : Large ℓ) : ∃ c : Choice, c.𝔭 = 𝔭 := by
  let _ := CM.baseFieldEmbedding₂.toAlgebra
  let _ := ((algebraMap ℚ_[ℓ] Cl).comp 𝔭.emb).toAlgebra
  have : Algebra.IsAlgebraic F Qbar := ⟨fun x => ((AlgebraicClosure.isAlgebraic ℚ).1 x).ringHom_of_comp_eq (algebraMap ℚ F) (RingHom.id Qbar) (RingHom.injective _) (Subsingleton.elim ..)⟩
  let f : Qbar →ₐ[F] Cl := IsAlgClosed.lift
  exact ⟨⟨𝔭, f, f.commutes, i, l⟩, rfl⟩

namespace Choice
variable (c : Choice) {d : D} {g : c.𝔭.Addrˣ} {G : (Full D)ˣ}

def setup : Setup Quad (point ∅) where
  toPower := farPower
  num := c.num
  emb := c.𝔭.emb.comp exists_quad.choose
  num_type i x := .trans (congrArg c.num (congr($(type_quad i.1 CM.column) x).trans (by
    rw [RingHom.comp_apply, ← exists_quad.choose_spec x, type_empty, AlgEquiv.commutes]; rfl))) (c.num_embF (exists_quad.choose x))
  col_eq _ := rfl
  separates _ := c.large.separates _ rfl

theorem emb_eq : c.setup.emb = c.𝔭.emb.comp exists_quad.choose := rfl
theorem act_eq (x d) : c.setup.act x d = exists_quad.choose x • d :=
  show d * ofM (algebraMap Quad M x) = _ by rw [← exists_quad.choose_spec, AlgHom.commutes, Algebra.smul_def, Algebra.commutes]

abbrev away : (Full D)ˣ →* c.𝔭.Addrˣ := Units.map (Alg.map (FullAdeleRing.away _)).toMonoidHom
def full (g : c.𝔭.Addrˣ) : (Full D)ˣ := c.𝔭.removed.units.symm (g, 1)
@[simp] theorem away_full (g) : c.away (c.full g) = g := congr($(c.𝔭.removed.units.apply_symm_apply (g, 1)).1)
@[simp] theorem glAt_full (g) : c.𝔭.full.glAt (c.full g) = 1 := congr($(c.𝔭.removed.units.apply_symm_apply (g, 1)).2 ())

def integers : AddSubgroup c.𝔭.Addr := ⨅ (v) (h), (CM.integersAt v).comap (Addr.fin v h).toAddMonoidHom
theorem mem_integers {x} : x ∈ c.integers ↔ ∀ v h, Addr.fin v h x ∈ CM.integersAt v := by simp [integers, AddSubgroup.mem_iInf]

theorem integers_iff {x} : x ∈ CM.integers ↔ Alg.map (FullAdeleRing.away _) x ∈ c.integers ∧ ∀ i j, ‖c.𝔭.full.mat x i j‖ ≤ 1 := by
  have e (v h) : Addr.fin v h (Alg.map (FullAdeleRing.away {c.𝔭.place}) x) = Addr.fin v (Finset.notMem_empty v) x := Alg.ext_coord fun i => by simp [Alg.coord_map]
  have z : c.𝔭.place ∉ primesOverEll := fun o => c.large.notMem _ o <| (FinitePlace.norm_lt_one_iff_mem F _ _).1 <|
    (c.𝔭.norm_emb _).ge.trans_lt (by simpa using inv_lt_one_of_one_lt₀ one_lt_p)
  have := c.integral 1 (c.𝔭.full.mat x)
  rw [Split.single_mat, (c.𝔭.isAt_split _).idem_eq, ← Addr.single_fin (Finset.notMem_empty _), Addr.single_mem_lattice] at this
  simp only [Nat.cast_one, norm_one] at this
  rw [CM.mem_integers_iff, ← and_forall_ne c.𝔭.place, and_comm, ← this]
  simp [mem_integers, e, CM.mem_integersAt z]

def wide (g : c.𝔭.Addrˣ) : Submodule ℤ D := (c.integers.comap ((AddMonoidHom.mulRight g.1).comp c.𝔭.addr.toAddMonoidHom)).toIntSubmodule
theorem mem_wide : d ∈ c.wide g ↔ c.𝔭.addr d * g.1 ∈ c.integers := .rfl

theorem smul_mem_wide {x : F} (i : IsIntegral ℤ x) (h : d ∈ c.wide g) : x • d ∈ c.wide g := c.mem_wide.2 <| c.mem_integers.2 fun v o => by
  have l : ‖algebraMap F (v.adicCompletion F) x‖ ≤ 1 := FinitePlace.norm_le_one F v ⟨x, i⟩
  obtain ⟨a, b⟩ := c.mem_integers.1 (c.mem_wide.1 h) v o
  rw [Alg.of_smul, smul_mul_assoc, Addr.fin_smul, Away.fin_algebraMap]
  exact ⟨fun z => by rw [map_smul, norm_smul]; exact (mul_le_of_le_one_left (norm_nonneg _) l).trans (a z),
    fun z => by rw [reducedNorm_smul₂, norm_mul, norm_pow]; exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) l)).trans (b z)⟩

@[simps!] def entries (b : GL (Fin n) ℚ_[ℓ]) : D →+ Fin n × Fin n → ℚ_[ℓ] := .mk' (fun d k => (c.𝔭.mat d * b.1) k.1 k.2) fun _ _ => by ext; simp [add_mul]

theorem lattice_eq (G) : CM.lattice G = cut (c.wide (c.away G)) (c.entries (c.𝔭.full.glAt G)) := by
  ext; simp [CM.mem_lattice, c.integers_iff, mem_cut, mem_wide, mem_lev]

theorem dense (G y) : ∃ d ∈ c.wide (c.away G), c.entries (c.𝔭.full.glAt G) d - y ∈ lev _ 0 := by
  obtain ⟨x, a, b⟩ := c.𝔭.removed.exists_full 0 fun _ => .of fun i j => y (i, j)
  replace b : c.𝔭.full.mat x = _ := b ()
  simpa [c.integers_iff, mem_wide, mem_lev, a, b] using CM.exists_torsion G x

theorem framed_of {R : Type} [Fintype R] {ρ : D →+ R → _} (h : c.setup.Rest (c.wide (c.away G)) ρ) : c.setup.Framed (CM.lattice G) (join (c.entries (c.𝔭.full.glAt G)) ρ) := by
  have : (CM.lattice G).IsLattice ℚ := inferInstance
  rw [c.lattice_eq] at this ⊢
  exact h.framed (c.dense G) (fun x d => by ext; simp [act_eq, emb_eq, SplitPrime.mat_smul]) fun x i d o => c.act_eq x d ▸ c.smul_mem_wide (i.map exists_quad.choose.toIntAlgHom) o

abbrev _root_.SteinbergForms.Local.Others := Fin (card Abelian.Ix - n * n)

theorem exists_rest (g) : ∃ ρ : D →+ Others → _, c.setup.Rest (c.wide g) ρ := by
  obtain ⟨r, ρ, h⟩ := c.setup.exists_rest ((c.lattice_eq (c.full g)).trans_le inf_le_left)
  obtain ⟨Q, -, ⟨Z⟩⟩ := (c.framed_of h).exists_atlas
  classical
  have := Matrix.square_of_invertible (jacobian Z.ξ) (jacobian Z.ξ') (by simp [← Germ.jacobian_comp, Z.right]) (by simp [← Germ.jacobian_comp, Z.left])
  obtain rfl : r = card Abelian.Ix - n * n := by rw [this]; simp
  exact ⟨ρ, by simpa using h⟩

def rest (g : c.𝔭.Addrˣ) : D →+ Others → ℚ_[ℓ] := (c.exists_rest g).choose
theorem rest_spec (g) : c.setup.Rest (c.wide g) (c.rest g) := (c.exists_rest g).choose_spec

def frame (G : (Full D)ˣ) (k : ℕ) : D →+ Local.Ix n Others → ℚ_[ℓ] := (ℓ : ℚ_[ℓ])⁻¹ ^ k • join (c.entries (c.𝔭.full.glAt G)) (c.rest (c.away G))
abbrev lat (G : (Full D)ˣ) (k : ℕ) : Submodule ℤ D := cut (CM.lattice G) (c.frame G k)
theorem framed (G k) : c.setup.Framed (c.lat G k) (c.frame G k) := (c.framed_of (c.rest_spec _)).level k

theorem mem_lat {k} (h : c.frame G k d ∈ lev _ 0) : d ∈ c.lat G k ↔ d ∈ c.wide (c.away G) := by
  rw [mem_cut, and_iff_left h, c.lattice_eq, mem_cut, and_iff_left]
  refine (elim_lev (b := c.rest (c.away G) d) |>.1 ?_).1
  convert nsmul_mem h (ℓ ^ k) using 1; ext; simp [frame, join_apply, p_ne]

theorem toTame_wide {k} (h : d ∈ c.wide (c.away G)) : toTame (c.lat G k) ℓ d = 0 :=
  toTame_eq_zero.2 ((eventually_nsmul_lev (c.frame G k d)).exists.imp fun j l => (c.mem_lat (by rwa [map_nsmul])).2 (nsmul_mem h _))

end Choice
end SteinbergForms.Local
