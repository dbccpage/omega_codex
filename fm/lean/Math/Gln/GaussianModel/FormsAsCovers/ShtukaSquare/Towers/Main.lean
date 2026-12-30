import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.ThetaHodgeClass
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Volume.HodgeClassBig
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Volume.Main

noncomputable section
namespace FormsAsCovers.Blur.True
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Count Grand.Lower Filter Topology Powers FarHeightComposite 𝔸
open GaussianFoundations.Laurent (Op OpHom)
open Grand.Variety (late)
open Grand.Volume (Exact vol ofMap)
open Grand.Toric (points)
open scoped Pointwise Grand.Volume
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {g : GL (Fin n) 𝔸} {P Q : Val (Exponent n) → ℝ} {δ : ℝ}

theorem exists_hodgeModel (two : 2 ≤ frank n) (𝓔 : Ground L n) {𝔾 : Subgroup (GL (Fin n) 𝔸)} [Countable 𝔾] (lin : 𝔾 ≤ linearGL n) (det : ∀ g ∈ 𝔾, absDet g = 1)
    (fix : ∀ g ∈ 𝔾, 𝓔.Fixes g) (suits : Suits 𝓖 𝔾) {T : Set (Test (Fin n) ℝ)} (count : T.Countable) {A : Set (Op (Sht (matrices L) n))} (count' : A.Countable) :
    ∃ (V : Submodule ℚ (Test (Fin n) ℝ)) (stable : _), T ⊆ V ∧ Nonempty (HodgeModel 𝓔 𝓖 𝔾 V stable A) := by
  classical
  obtain ⟨φ₀, theta, zero, mass, Φ, o, all, big⟩ := Blur.Volume.exists_big 𝓖
  have c := ((count.union (Φ.countable_toSet.image Exponent.val)).insert φ₀).to_subtype
  let V := Submodule.span ℚ (.range fun p : 𝔾 × ↥(insert φ₀ (T ∪ Exponent.val '' Φ)) => p.1.1 • p.2.1)
  have sub : insert φ₀ (T ∪ Exponent.val '' Φ) ⊆ V := fun φ m => Submodule.subset_span ⟨(1, ⟨φ, m⟩), one_smul _ φ⟩
  have stable (g : 𝔾) (v : V) : g.1 • v.1 ∈ V := (Submodule.span_le (p := V.comap (DistribSMul.toAddMonoidHom _ g.1).toRatLinearMap)).2
    (Set.range_subset_iff.2 fun p => Submodule.subset_span ⟨(g * p.1, p.2), mul_smul g.1 p.1.1 p.2.1⟩) v.2
  obtain ⟨R⟩ : Nonempty (Unit → 𝓖.factor.Ruler) := inferInstance
  obtain ⟨𝓢⟩ : Nonempty ((𝓔.fibre 𝓖).smallness.Stable late ((𝓔.fibre 𝓖).ruler R)) := inferInstance
  have e := Ground.dim_eq 𝓢 suits.sees two
  have le (Φ : Finset (Exponent n)) (h) : ∀ ψ ∈ Φ, ∀ G : Val _, G ψ ≤ Φ.sup' h G := fun ψ m G => Finset.le_sup' G m
  have top (Φ : Finset (Exponent n)) (h) (G : Val _) : ∃ ψ ∈ Φ, G ψ = Φ.sup' h G := (Finset.exists_mem_eq_sup' h G).imp fun _ h => ⟨h.1, h.2.symm⟩
  have poly (Φ h) := isPolytope_iff.2 ⟨Φ, le Φ h, top Φ h⟩
  have pos {Φ : Finset (Exponent n)} (o : 0 ∈ Φ) : 0 ≤ fun G : Val _ => Φ.sup' ⟨0, o⟩ G := fun G => (map_zero G).ge.trans (le Φ _ 0 o G)
  obtain ⟨Q₀, q, q0, h⟩ := Blur.Volume.finite_volume 𝓖 two zero mass
  replace q := q.add (isPolytope_cube 𝓖.edge)
  obtain ⟨C, h⟩ := h _ q (le_add_of_nonneg_right (cube_nonneg _))
  refine ⟨V, stable, fun _ m => sub (.inr (.inl m)), nonempty_of_volume two lin det suits fix 𝓢 stable ⟨theta, zero, mass⟩ (sub (.inl rfl)) (poly Φ ⟨0, o⟩) ?_
    (Ground.volume_pos 𝓢 e (poly ..) (pos o) big) (C := Ground.volume 𝓢 e (Q₀ + Lower.cube 𝓖.edge) * C) (fun P p l => ?_) count'⟩
  · exact (Toric.points_eq (le Φ _) (top Φ _)).trans_subset <| convexHull_min (t := {ψ : Exponent n | ψ.val ∈ V ∧ φ₀ + ψ.val ∈ thetas n})
      (fun ψ m => ⟨sub (.inr (.inr ⟨ψ, m, rfl⟩)), show φ₀ + ψ.val ∈ thetas n from ⟨all ψ m, by simp [zero, ψ.apply_zero],
      by simp [MeasureTheory.integral_add φ₀.integrable ψ.val.integrable, mass, ψ.integral_eq]⟩⟩)
      ((V.convex.inter (convex_thetas.translate_preimage_right φ₀)).linear_preimage Exponent.incl.toAddMonoidHom.toRatLinearMap)
  obtain ⟨s, a, b⟩ := isPolytope_iff.1 p
  obtain ⟨t, h⟩ := (h (insert 0 s) (by simp) fun ψ m x =>
    have k : Hodge.IsTheta (φ₀ + ψ.val) := (Finset.mem_insert.1 m).elim (fun e => by rwa [e, show (0 : Exponent n).val = 0 from rfl, add_zero]) fun m => (l ψ (a ψ m)).1
    ⟨k.nonneg x, k.mirror_nonneg x⟩).exists
  rw [← Nat.cast_smul_eq_nsmul ℝ] at h
  have same := Ground.volume_legs 𝓢 e (a := Graph.JointVariety.two n) (fun _ _ => by simp [Graph.JointVariety.two, map_ofNat]) q t
  have q' := q.add ((isPolytope_cube ![Graph.anomalyExponent (Graph.JointVariety.two n), (Graph.anomalyExponent (Graph.JointVariety.two n)).exponentFieldMirror]).natCast_smul t)
  have wide := le_add_of_le_of_nonneg (le_add_of_nonneg_left (a := Lower.cube 𝓖.edge) q0)
    (smul_nonneg (t.cast_nonneg (α := ℝ)) (cube_nonneg ![Graph.anomalyExponent (Graph.JointVariety.two n), (Graph.anomalyExponent (Graph.JointVariety.two n)).exponentFieldMirror]))
  have z := (one_pos.trans_eq 𝓖.vol_cube.symm).trans_le (Lower.vol_mono _ (isPolytope_cube _) q' wide)
  have z' := Ground.volume_pos 𝓢 e q' ((cube_nonneg _).trans wide) z
  have below (G : Val _) : P G ≤ (insert 0 s).sup' (s.insert_nonempty 0) G := let ⟨ψ, m, e⟩ := b G; e.ge.trans (le _ _ ψ (Finset.mem_insert_of_mem m) G)
  exact le_trans (Lower.vol_mono _ (isPolytope_lift p) (isPolytope_lift (poly ..)) fun _ => below _)
    ((Ground.volume_le 𝓢 e q' (poly ..) ((cube_nonneg _).trans wide) (pos (s.mem_insert_self 0)) z).trans
      ((mul_le_mul_of_nonneg_left h (div_pos z' z).le).trans_eq (by rw [same, mul_comm C, ← mul_assoc, div_mul_cancel₀ _ z.ne'])))

theorem exists_geometry (two : 2 ≤ frank n) {𝔾 : Subgroup (GL (Fin n) 𝔸)} [Countable 𝔾] (le : 𝔾 ≤ special n)
    {T : Set (Test (Fin n) ℝ)} (count : T.Countable) {A : Set (Op (Sht (matrices L) n))} (count' : A.Countable) : haveI : NeZero (2 * frank n - 2) := ⟨by omega⟩
    ∃ (𝓖 : Setting L n) (V : Submodule ℚ (Test (Fin n) ℝ)) (stable : _) (M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A), T ⊆ V ∧
      M.X.geometry.Symmetric (ℕ → 𝔾) ∧ M.X.geometry.Strong (ℕ → 𝔾) ∧ M.X.geometry.Ample ∧ ∃ c > 0, ∀ t > 0, M.X.geometry.len (M.X.geometry.Γ t) = c * t ^ (2 * frank n - 2) := by
  have : NeZero (2 * frank n - 2) := ⟨by omega⟩
  have lin := le.trans special_le
  obtain ⟨𝓖, suits, -⟩ := exists_suits (L := L) two lin ∅ Set.countable_empty
  obtain ⟨V, stable, sub, ⟨M⟩⟩ := exists_hodgeModel two (ground 𝓖) lin (fun g m => absDet_special g (le m)) (fun g m => fixes_special g (le m)) suits count count'
  exact ⟨𝓖, V, stable, M, sub, (M.X.symmetric 𝔾).1, (M.X.symmetric 𝔾).2, M.X.ample, _, M.X.tower.v_pos, fun t p => by rw [M.X.len_Γ p, Fintype.card_unit, mul_one]⟩

end FormsAsCovers.Blur.True
