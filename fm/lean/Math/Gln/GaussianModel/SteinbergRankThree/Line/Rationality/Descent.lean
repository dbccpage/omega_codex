import Gln.GaussianModel.SteinbergRankThree.Line.Rationality.PointSeparation
import Gln.GaussianModel.SteinbergRankThree.Line.Diagonals.Main
import Gln.GaussianModel.SteinbergRankThree.Line.Sites.Pullback
import Gln.GaussianModel.SteinbergRankThree.Line.Sites.IdeleModulus
import Gln.GaussianModel.MaassForms.Descent.Main

noncomputable section
namespace SteinbergRankThree.Line
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Descent Filter Topology Set SteinbergRankThree.Line.Embedding
variable {k L : Lin} [Tensor k] [Complete k] [IsRich k] [Tensor L] [Complete L] [IsRich L]

variable {K : Type} [Field K] [NumberField K] {𝔩 : Ideles.Place K} {E : Type} [NontriviallyNormedField E] {F : Embedding 𝔩 E} {C : Curve k (Shift 𝔩) (Away 𝔩)} {C' : Curve k F.Affine (Away 𝔩)}
  (sub : ∀ T ∈ C.frames, F.lift T ∈ C'.frames) {j : SitedFieldEmbedding L k} (c : Coordinates C j)

variable (F) in
def liftModulus (m : Modulus (Shift 𝔩)) : Modulus F.Affine := ⟨fun ε => extend 1 '' m.profiles ε, fun p => map_extend_thin (F := F) ▸ image_mem_map (m.mem p)⟩

include sub

theorem sections_lift {A r h m} (s : HasSections C univ A r h m) : HasSections C' univ A r h (liftModulus F m) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [farIn, far_affine]
  exacts [s.rk_eq, s.on, s.sections.mono fun w s η p => let ⟨T, m, w, o, S, l, r, f⟩ := s η p
    ⟨_, sub T m, w, o, S, l, r, fun ε p => forall_mem_image.2 fun α a => by simpa only [lift_apply_K, about_extend, one_smul, mass_extend, lift_apply_unit] using f ε p α a⟩]

namespace Coordinates

def families : Maass.Descent.Coordinates C' j (Away 𝔩)ˣ where
  φ := ⟨fun n => c.act (c.frob ^ n), by simp [c.act_one], by simp [zpow_add, c.act_mul], Ideles.pnorm 𝔩, Ideles.one_lt_pnorm' 𝔩⟩
  value t u := c.act t (c.A (t • u))
  bound _ := c.bound
  algebraic t := by
    obtain ⟨m₀, s⟩ := c.sections t
    choose m e s using s
    exact ⟨c.rank, fun n => liftModulus F (m n), fun n p => by simp only [e n p, e 0 le_rfl],
      fun n => sections_lift sub (by simpa only [c.act_mul, SitedFieldEmbedding.comp_apply] using s n)⟩

theorem good (s : IsSpecial C' 0) : (c.families sub).Good 0 := ⟨s, fun y z _ => (c.separates z).imp fun t => mt fun lim => by
  have far (y : Away 𝔩) : Tendsto (fun v => F.affine (v, 1)) (cocompact _) (farAt F.Affine y) := by
    simp only [farAt, tendsto_comap_iff, far_affine, far_plane, Function.comp_def, affine_smul, one_smul]
    exact (Homeomorph.addRight y).map_cocompact.le
  simpa [families, Function.comp_def] using lim.comp (tendsto_inf.2 ⟨far y, far 0⟩)⟩

theorem symmetry (t) : (c.families sub).Symmetry (c.act t) (F.conjAffine t) 0 0 1 := by
  have e g := conjAffine_smul (F := F) 0 t g
  simp only [smul_zero] at e
  refine ⟨fun n X => by simpa only [c.act_mul] using! congr(c.act $(mul_comm t (c.frob ^ n)) X), MulAction.mem_orbit_self _,
    fun g => by rw [e, smul_eq_zero_iff_eq], .mulLeft t, fun i => ⟨(one_mul _).symm, 1, .of_forall fun g => ?_⟩⟩
  simp only [families, e, one_smul, Equiv.coe_mulLeft, c.act_mul, SitedFieldEmbedding.comp_apply, mul_smul, smul_comm t i]

omit sub in
theorem exists_frame [IsUltrametricDist E] [CharZero E] {σ : Scale} {𝒜 : Adic σ E k} {r} (line : IsLine F 𝒜 r C) (f : C.IsFull)
    {w : ℝ} (p : 0 < w) {R : Set Site} (cR : R.Countable) : ∃ U : Maass.Frame L (Shift 𝔩) (Away 𝔩), U.width = w ∧ Disjoint U.sites R ∧ ∀ t,
    ∃ T ∈ C.frames, T.width = w ∧ T.sites = U.sites ∧ ∀ A, T.K (modulus t • pull t A) = j (c.act t (U.K A)) := by
  let C' := affineLine F 𝒜 line.level
  have sub : ∀ T ∈ C.frames, F.lift T ∈ C'.frames := fun _ => line.lift_mem
  have full := isFull_affineLine F 𝒜 line.level
  have special := isSpecial_affineLine F 𝒜 line.level 0
  obtain ⟨T, m, rfl, rat, d⟩ : ∃ T ∈ C'.frames, T.width = w ∧ T.Over j.range 0 ∧ Disjoint T.sites R := by
    obtain ⟨T, m, w, o⟩ := ForFamilies.frames full (c.good sub special) p
    obtain ⟨g, d⟩ := Site.exists_disjoint T.countable cR
    exact ⟨_, C'.move_mem m g, w, fun ψ => j.range.perm_mem g (o ψ), d.symm⟩
  have about (A : Div 𝔩) : (extend 1 A).about 0 = F.toDiv.symm A :=
    F.toDiv.injective ((about_extend 0 1 A).trans (Divisor.ext fun u => (about_apply _ _ _).trans (by rw [smul_zero, sub_zero]; rfl)))
  choose K e using fun A : Div 𝔩 => j.range_apply.1 (about A ▸ rat (extend 1 A))
  refine ⟨⟨K, T.width, T.unit, T.sites, T.unit_pos, T.countable, fun A => j.on_iff.1 (e A ▸ T.on_K _),
    fun A => by rw [← j.rk_eq, e, T.rk_K, mass_toDiv_symm], fun A B => j.eq_iff.1 (by rw [j.map_inf, e, e, e, ← T.K_sup]; rfl)⟩, rfl, d, fun t => ?_⟩
  obtain ⟨θ, q, one, takes⟩ := ForFamilies.symmetry full (c.good sub special) (c.symmetry sub t)
  obtain ⟨T', m', w, -, s, k⟩ := takes T m p (fun ψ => K (F.toDiv (ψ.about 0))) fun ψ => (e (F.toDiv (ψ.about 0))).symm
  have prof (α) : (HaarGroup.Level.ofEquiv (F.conjAffine t) θ q).profile (extend 1 α) = extend 1 (θ • pullProfile t α) := by
    ext g; obtain ⟨v, f, rfl⟩ := exists_affine g; simp [q.le]
  obtain rfl : θ = modulus t := by
    obtain ⟨α, a⟩ := (thin_mass_pos (G := Shift 𝔩)).exists
    have b := congr($(prof α).mass); have := modulus_pos t
    rw [HaarGroup.Level.mass_profile, one, mass_extend, mass_extend, Divisor.mass_smul, mass_pullProfile, max_eq_left q.le] at b
    field_simp at b; exact b.symm
  refine ⟨F.lift.symm T', (line.frames_eq f).ge m', w.trans (by rw [one, one_mul]), s, fun A => ?_⟩
  specialize k (extend 1 A)
  rw [prof A, about A] at k
  exact (congrArg T'.K (about _).symm).trans k

end Coordinates
end SteinbergRankThree.Line
