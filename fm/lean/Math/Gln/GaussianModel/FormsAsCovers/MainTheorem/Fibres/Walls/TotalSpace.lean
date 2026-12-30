import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Walls.RankOne
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Walls.MajorantDegrees
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Base.Pencils
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.FibrePowerClasses

noncomputable section
namespace FormsAsCovers.Summit.Total
open Grand Grand.𝔸 Grand.Limit FormsAsCovers.Graph FormsAsCovers.Period NumberField
open GaussianFoundations (Lin World)
open Chow (of)
open scoped Grand.Volume

variable {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {L : Lin} [World L] [Arith L] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S : Surface L n} (T : Total 𝓖 𝓗 S)

theorem exists_polytopes {x : Graph.Cycle T.P} (m : Made IsPoly x) : ∃ (k : ℕ) (Δ : Fin k → _), (∀ i, IsPolytope (Δ i)) ∧ x = ∏ i, cl fun p => Δ i (T.val p) := by
  induction m with
  | one => exact ⟨0, finZeroElim, finZeroElim, rfl⟩
  | @cons H _ q _ k =>
    obtain ⟨s, ne, unit, e⟩ := q
    obtain ⟨k, Δ, poly, rfl⟩ := k
    choose! φ eq using fun v i => (T.mem_units v).1 (unit v i)
    refine ⟨k + 1, Matrix.vecCons (fun G => s.sup' ne (G <| φ ·)) Δ, by exact Fin.cases (.fun_finsetSup' ne fun v _ => isPolytope_unit (φ v)) poly, ?_⟩
    rw [Fin.prod_univ_succ]
    exact congrArg (· * _) (cl_congr fun p => (e p).trans (Finset.sup'_congr ne rfl fun v i => (congrFun (eq v i) p).symm))

abbrev second : Exponent (Graph.base n) →+ Exponents 𝓖 𝓗 S := .single (fun j => (Over.factors 𝓖 𝓗 S.factor j).E) (some false)

theorem val_second (p) : ((T.val p).comp second).comp (-.id _) = (T.place p).1.det.val := AddMonoidHom.ext fun φ => by
  have : second (-φ) = exponent 𝓖 𝓗 S ((0, φ), 0) := (Over.exponents_right 𝓖 𝓗 S.factor (.inr ..) (-φ)).symm.trans (by rw [neg_neg])
  change T.val p (second (-φ)) = _
  rw [this, val_exponent]; simp [Over.val, Pair.val]

theorem projection {A B A' B' : Val (Exponent (Graph.base n)) → ℝ} {r : ℝ} (a : IsPolytope A) (b : IsPolytope B) (a' : IsPolytope A') (b' : IsPolytope B')
    (h : 𝓗.numbers.num (Chow.map (-.id _) (of A * of B)) = r * 𝓗.numbers.num (Chow.map (-.id _) (of A' * of B'))) (x) :
    letI π (Δ : Val _ → ℝ) := cl fun p => Δ (T.place p).1.det.val; deg (π A * (π B * x)) = r * deg (π A' * (π B' * x)) := by
  have cv {Δ} (q : IsPolytope Δ) : IsConvex fun p => Δ (T.place p).1.det.val := by simpa only [one_smul] using Summit.Cover.convex_polytope T.places.dets 1 q
  refine Summit.Cover.deg_eq_of_poly (cv a) (cv a') (by simpa only [pow_one] using Made.pow (cv b) 1) (by simpa only [pow_one] using Made.pow (cv b') 1) (fun x m => ?_) x
  obtain ⟨k, Δ, poly, rfl⟩ := T.exists_polytopes m
  have key {A B} (a : IsPolytope A) (b : IsPolytope B) : deg (cl (fun p => A (T.place p).1.det.val) * (cl (fun p => B (T.place p).1.det.val) * ∏ i, cl fun p => Δ i (T.val p))) =
      T.source.numbers.num (Chow.map second (Chow.map (-.id _) (of A * of B)) * ∏ i, of (Δ i)) := by
    have := T.computes (D := Fin.cons (fun G => A ((G.comp second).comp (-.id _))) (Fin.cons (fun G => B ((G.comp second).comp (-.id _))) Δ))
      (Fin.cases ((a.comp _).comp _).toric (Fin.cases ((b.comp _).comp _).toric (poly · |>.toric)))
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] at this
    simp only [← T.val_second]
    rw [map_mul (Chow.map _), map_mul (Chow.map _), Chow.map_of _ a.toric, Chow.map_of _ b.toric, Chow.map_of _ (a.comp _).toric, Chow.map_of _ (b.comp _).toric, mul_assoc]; exact this
  have mem {A B : Val (Exponent (Graph.base n)) → ℝ} (a : IsPolytope A) (b : IsPolytope B) : Chow.map (-.id _) (of A * of B) ∈ Square.degree _ (1 + 1) := by
    rw [map_mul, Chow.map_of _ a.toric, Chow.map_of _ b.toric]; exact SetLike.mul_mem_graded (Square.toric_mem (a.comp _).toric) (Square.toric_mem (b.comp _).toric)
  have covers : Square.Covers T.source.numbers 𝓗.numbers second :=
    Square.covers_factor T.source.𝓚 T.source.𝓢 T.source.dim (some false) two_pos (show 2 ≤ _ by have := T.rank; omega)
  have := covers.null (sub_mem (mem a b) (Submodule.smul_mem _ r (mem a' b'))) (by rw [map_sub, map_smul, h]; exact sub_self _) (∏ i, of (Δ i))
  rw [map_sub, map_smul, sub_mul, smul_mul_assoc, map_sub, map_smul, sub_eq_zero] at this
  rw [key a b, key a' b']; exact this

variable (n) in
theorem exists_legs : ∃ A B, IsPolytope A ∧ IsPolytope B ∧ ∀ {c : Chain n}, c.IsFixed → A c.val = c.z ∧ B c.val = c.mirror.z := by
  have one {c : Chain n} (f : c.IsFixed) : max (-(Real.log 2)⁻¹ * c.fieldAnomaly (JointVariety.two _)) 0 = c.z := by
    rw [neg_mul_comm, ← mul_zero (Real.log 2)⁻¹, ← mul_max_of_nonneg _ _ (by positivity), FormsAsCovers.Cover.Thick.poles_two f, inv_mul_cancel_left₀ (by positivity)]
  have smul (c : Chain n) (t : ℝ) (φ : Exponent n) : Toric.seg (t • φ) c.val = max (t * c.val φ) 0 := congrArg (max · 0) (map_smul c.G t φ.val)
  refine ⟨_, _, Toric.isPolytope_seg (-(Real.log 2)⁻¹ • anomalyExponent (JointVariety.two n)), Toric.isPolytope_seg (-(Real.log 2)⁻¹ • (anomalyExponent (JointVariety.two n)).exponentFieldMirror), fun f => ?_⟩
  rw [smul, smul, val_anomalyExponent, val_fmirror_anomalyExponent, one f, one f.isFixed_fieldMirror, Chain.fieldMirror_z]; exact ⟨rfl, rfl⟩

variable (𝓖) in
theorem num_move (rank : frank n = 1) {Δ : Val (Exponent n) → ℝ} (q : IsPolytope Δ) {g} (m : g ∈ linearGL n) :
    letI D := of fun G : Val (Exponent n) => Δ (G.comp (DistribSMul.toAddMonoidHom (Exponent n) g))
    𝓖.numbers.num (Chow.map (-.id _) (D * D)) = absDet g * 𝓖.numbers.num (Chow.map (-.id _) (of Δ * of Δ)) := by
  rw [← Summit.Cover.num_map_one rank 𝓖 m]
  simp only [map_mul (Chow.map _)]
  rw [Chow.map_of _ q.toric, Chow.map_of _ (q.comp _).toric, Chow.map_of _ (q.comp _).toric]
  simp only [AddMonoidHom.comp_neg, AddMonoidHom.neg_comp, AddMonoidHom.comp_id]

theorem isSurface : Summit.Cover.IsSurface fun p => (T.place p).1.det := by
  refine ⟨T.places.dets, T.arePencils, fun {Δ} q => ?_⟩
  obtain ⟨A, B, a, b, legs⟩ := exists_legs (Graph.base n)
  replace legs p := legs (T.places.dets.fixed p)
  have ne : 𝓗.numbers.num (Chow.map (-.id _) (of A * of B)) ≠ 0 := fun z => by
    obtain ⟨g, _, pos⟩ := T.arePencils.pos
    have := T.projection (r := 0) a b a b (by rw [z, mul_zero])
    simp only [legs, zero_mul] at this
    rw [mul_assoc, this] at pos; exact pos.false
  refine ⟨𝓗.numbers.num (Chow.map (-.id _) (of Δ * of Δ)) / 𝓗.numbers.num (Chow.map (-.id _) (of A * of B)), fun g x => ?_⟩
  have move := q.comp (DistribSMul.toAddMonoidHom (Exponent (Graph.base n)) g.1⁻¹)
  have e (c : Chain (Graph.base n)) : (g.1 • c).val = c.val.comp (DistribSMul.toAddMonoidHom _ g.1⁻¹) := AddMonoidHom.ext (c.smul_val _)
  simp only [e, ← (legs _).1, ← (legs _).2]
  refine T.projection move move a b ?_ x
  rw [div_right_comm, div_mul_cancel₀ _ ne, div_eq_inv_mul, ← map_inv]
  exact num_move 𝓗 rfl q (inv_mem g.2)

end FormsAsCovers.Summit.Total
