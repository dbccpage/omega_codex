import Gln.GaussianModel.SteinbergForms.Legs.Points.ResidueAvoidingHyperplanes
import Gln.GaussianModel.SteinbergForms.Legs.Points.DualNeighbours
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HasseSchilling
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.Places.FiniteCompletion

noncomputable section
namespace SteinbergForms.Legs.Hecke
open NumberField GaussianFoundations GaussianFoundations.Motives CM Filter Topology Matrix Howe
open GaussianFoundations.Ideles (pnorm primeClass atFin)
open scoped MatrixGroups

variable [Datum] {p : ℕ} [Fact p.Prime]

theorem realMat_gl {s : Split D FullAdeleRing ℚ_[p]} {v} (a : s.IsAt v) (m) : realMat (s.gl m).1 = 1 := funext fun w => (a.apart_real w).symm.mat_gl m

theorem exists_idele_reducedNorm_norm_eq_det {s : Split D FullAdeleRing ℚ_[p]} {v} (a : s.IsAt v) (m) : ∃ y, Away.idele (unitReducedNorm (s.gl m)) = atFin v y ∧ ‖y.1‖ = ‖m.1.det‖ := by
  refine ⟨_, SteinbergRankThree.eq_atFin (inf_ext fun w => (cmTwist w).injective ?_) fun w h => ?_, ?_⟩
  · rw [val_fullIdele, ← Away.inf_apply, ← val_realSplit (B := D), val_unitNrd, ← Split.det_mat, (a.apart_real w).symm.mat_gl]; simp
  · rw [val_fullIdele, ← Away.fin_apply (Finset.notMem_empty w), val_unitNrd, ← Addr.reducedNorm_finiteComponent, a.fin_gl _ h, map_one]
  · rw [Ideles.fin_eq_ev, val_fullIdele, ← a _, val_unitNrd, ← s.det_mat, s.mat_gl]

theorem mem_tilde {g} (h : CM.det g = 1) : g ∈ Tilde D FullAdeleRing := by
  obtain ⟨a, e⟩ := (QuotientGroup.eq_one_iff _).1 h
  exact mem_tilde_iff_nrd.2 ⟨a, by simpa [val_fullIdele] using congr(Away.proj ∅ $(e.symm).1)⟩

theorem eventually_isNeighbour (B : GL (Fin n) Qbar) : ∀ᶠ P in Prime.large, pnorm (P.under baseFieldEmbedding₂) = P.p → ∀ (p : ℕ) [Fact p.Prime] (s : Split D FullAdeleRing ℚ_[p]), P.p.1 = p →
    s.IsAt (P.under baseFieldEmbedding₂) → s.Integral → ∀ a : GL (Fin n) ℚ_[p], a.1 = diagonal (Pi.mulSingle 0 (p : ℚ_[p])) →
    ∃ (A : Type) (_ : Field A) (φ : ℤ_[p] →+* A) (e : Fin n → A), e ≠ 0 ∧
      ∀ k : SL(n, ℤ_[p]), ∑ j, φ (k.1 j 0) * e j ≠ 0 → Neighbour P B (s.gl ((ofInt k).toGL * a⁻¹)) B := by
  filter_upwards [eventually_transversal B, (Prime.tendsto_under baseFieldEmbedding₂).eventually primesOverEll.eventually_cofinite_notMem] with P h ell deg p _ s hp at_ int a ha
  obtain ⟨A, _, φ, e, o, h⟩ := h p s hp at_ int
  let d : Mat ℤ_[p] := diagonal (Pi.mulSingle 0 p)
  have hd : PadicInt.Coe.ringHom.mapMatrix d = a.1 := by
    rw [ha, RingHom.mapMatrix_apply, diagonal_map (map_zero _)]; congr 1; ext i; by_cases z : i = 0 <;> simp [z]
  refine ⟨A, _, φ, e, o, fun k z => ?_⟩
  have inv : PadicInt.Coe.ringHom.mapMatrix (d * k⁻¹.1) = ((ofInt k).toGL * a⁻¹)⁻¹.1 := by rw [map_mul, hd, _root_.mul_inv_rev, inv_inv, ← map_inv, ← map_inv]; rfl
  refine ⟨deg, realMat_gl at_ _, fun v h z => at_.fin_gl h z _, ?_, ?_, ?_, 1, fun j => by simpa using (show P.Integral 0 from (ring P).zero_mem)⟩
  · rw [← map_inv, s.val_gl, add_sub_cancel_left, ← inv, ← map_one PadicInt.Coe.ringHom.mapMatrix, ← map_sub]
    exact ((int 1 _).2 fun i j => ((d * k⁻¹.1 - 1) i j).2.trans (by simp)).2
  · obtain ⟨y, e, l⟩ := exists_idele_reducedNorm_norm_eq_det at_ ((ofInt k).toGL * a⁻¹)
    refine (congrArg Ideles.inorm e).trans ?_
    rw [SteinbergRankThree.inorm_atFin, l, Units.val_mul, det_mul, show (ofInt k).toGL.1.det = 1 from (ofInt k).2]; simp [ha, hp]
  obtain ⟨ξ, i, one, h⟩ := h (k.1 · 0) z
  refine ⟨ξ, i, one, fun b m => ?_⟩
  rw [hp]
  obtain ⟨x, e⟩ : ∃ x, PadicInt.Coe.ringHom.mapMatrix x = s.mat (Alg.of FullAdeleRing b * (s.gl ((ofInt k).toGL * a⁻¹)).1) :=
    ⟨of fun i j => ⟨_, (norm_mat_iff at_ int (Finset.notMem_empty _) _).2 ((mem_integersAt ell).1 (mem_integers_iff.1 (mem_lattice.1 m) _ _)) i j⟩, rfl⟩
  refine h b (x * (d * k⁻¹.1)) (by rw [map_mul, inv, e, map_mul s.mat, s.mat_gl, Units.mul_inv_cancel_right]) fun i => ?_
  show _ ∣ (x * (d * k⁻¹.1) * k.1) i 0
  rw [mul_assoc, mul_assoc, show k⁻¹.1 * k.1 = 1 from congr($(inv_mul_cancel k).1), mul_one]; simp [d]

theorem exists_neighbour {U : Set (Full D)ˣ} (h : U ∈ 𝓝 1) : ∃ V ∈ 𝓝 (1 : Ideles.Class F), ∀ g B, ∀ᶠ P in Prime.large, pnorm (P.under baseFieldEmbedding₂) = P.p →
    ∀ g', CM.det g / CM.det g' / primeClass (P.under baseFieldEmbedding₂) ∈ V → ∃ k δ, ∃ u ∈ U, Neighbour P B k B ∧ k * g * u = Alg.unitOf FullAdeleRing δ * g' := by
  obtain ⟨U', h, mul⟩ := exists_nhds_one_split4 h
  obtain ⟨V, nhd, prod⟩ := exists_nhds_one_split (map_one CM.det ▸ isOpenMap_det.image_mem_nhds (inv_mem_nhds_one _ h))
  obtain ⟨N, o, level⟩ := exists_level_subset h
  obtain ⟨N', o', unit⟩ := Ideles.exists_U_subset nhd
  refine ⟨V, nhd, fun g B => ?_⟩
  filter_upwards [eventually_isNeighbour B, (Prime.tendsto_under baseFieldEmbedding₂).eventually <| (eventually_split_padic D ∅).and <| (eventually_dual (inv_mem_nhds_one _ h)).and <|
    (Ideles.eventually_norm_nat F o).and <| (SteinbergRankThree.eventually_atFin_mem_U F o').and <| (Addr.eventually_integral g.1).and (Ideles.eventually_unit (Away.idele (unitReducedNorm g)))]
    with P nb ⟨split, dense, prime, small, whole, one⟩ deg g' mem
  obtain ⟨p, _, hp⟩ : ∃ p : ℕ, Fact p.Prime ∧ P.p.1 = p := ⟨_, ⟨P.p.2⟩, rfl⟩
  obtain ⟨s, at_, int⟩ := split p (deg.trans hp)
  replace one : ‖(s.glAt g).1.det‖ = 1 := by rwa [s.val_glAt, s.det_mat, at_ _, ← val_unitNrd, ← val_fullIdele]
  obtain ⟨a, ha⟩ : IsUnit (diagonal (Pi.mulSingle (0 : Fin n) (p : ℚ_[p]))) := (isUnit_iff_isUnit_det _).2 (by simp [(Fact.out : p.Prime).ne_zero])
  have dual : dualGL s a = s.gl a⁻¹ := congrArg s.gl (inv_injective (by rw [← map_inv, inv_inv]; exact Units.ext (show a.1ᵀ = a.1 by simp [ha])))
  obtain ⟨A, _, φ, e, z, nb⟩ := nb deg p s hp at_ int a ha
  obtain ⟨y, q, l⟩ := exists_idele_reducedNorm_norm_eq_det at_ (a * s.glAt g)
  obtain ⟨y, l, r⟩ := SteinbergRankThree.exists_atFin_eq_pow (a := y) (n := 1) (by rw [l, Units.val_mul, det_mul, norm_mul, one]; simp [ha, deg, hp])
  replace q : CM.det (s.gl (a * s.glAt g)) = primeClass (P.under baseFieldEmbedding₂) * (atFin _ y : Ideles.Class F) := congrArg QuotientGroup.mk (q.trans (r.trans (by rw [pow_one])))
  obtain ⟨u, m, d⟩ := prod _ mem _ (unit (inv_mem (small y l)))
  obtain ⟨k, z, δ, near⟩ := dense _ s at_ int a ha (g * (s.gl (s.glAt g))⁻¹) (g' * u) (mem_tilde <| by
    rw [dual, map_inv, mul_assoc g, ← _root_.mul_inv_rev, ← map_mul s.gl, map_mul, map_mul, map_inv, map_inv, q, map_mul, d, mul_inv_eq_one, ← mul_assoc,
      ← mul_div_assoc, mul_div_cancel, mul_inv, div_eq_mul_inv, mul_assoc]) A φ e z
  refine ⟨_, δ⁻¹, _, mul (level (inv_mem (int.gl_mem_level (m := s.glAt g) ((norm_mat_iff at_ int (Finset.notMem_empty _) _).2 (whole _)) one ?_))) near m (mem_of_mem_nhds h),
    nb k⁻¹.transpose z, ?_⟩
  · simpa only [← Away.fin_apply (Finset.notMem_empty _), map_natCast, prime] using at_ N
  have c := s.commute_gl (h := g * (s.gl (s.glAt g))⁻¹) (m := (ofInt k⁻¹.transpose).toGL * a⁻¹) (by simp)
  rw [dualGL_ofInt, dual, mul_assoc (g * _), ← map_mul s.gl, c.eq]
  simp [mul_assoc]

end SteinbergForms.Legs.Hecke
