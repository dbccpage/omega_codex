import Gln.GaussianModel.FormsAsCovers.NearClass.Matrices.Module
import Gln.GaussianModel.FormsAsCovers.NearClass.Matrices.DirectSums
import Gln.GaussianModel.AllRanks.Variety.FreePolytopes

noncomputable section
namespace FormsAsCovers.Near.Cells
open GaussianFoundations.Laurent QuaternionForms Filter Topology Grand Grand.Variety
open GaussianFoundations.TestsBoundedBy (even odd)

variable {K F R G E : Type} [OpField K] [OpField F] [OpField R] [Consts K F] [AddCommGroup G] [PartialOrder G] [AddCommGroup E] [Module ℚ E] {d : ℕ}
  (C : Cells K F G) (X : Variety K E d) (φ : F →ₒ X.F) (deg : G → Val E → ℝ)

def IsTailTerm : Prop := ∀ ⦃w⦄, 0 ≤ w → w ≤ C.top → ∀ U ∈ X.sections (deg w), ∀ᶠ i in C.thin, ∀ ⦃n : ℕ⦄ (a : Fin n → K), n * ‖C.p i‖ ≤ 1 →
  (Set.range fun l => φ (emb K F (a l) * C.pad i w)) ∈ U

theorem eventually_move_off (D) {t ε : ℝ} (p : 0 < t) (q : 0 < ε) : ∀ᶠ N in X.sections D, ∀ {n} {s : Fin n → X.F} {T T' : Set GaussianFoundations.Site}, Set.range s = N →
    T.Countable → T'.Countable → Disjoint T' T → Lies T' s → ∃ (τ y : X.Lim) (β : Fin n → X.Lim), τ ∈ X.𝒜 (t • X.H) ∧ IsUnit τ ∧ ‖y‖ ≤ ε ∧ Lies T'ᶜ τ ∧
      Lies Tᶜ (τ, β) ∧ ∀ l, β l ∈ X.𝒜 (D + t • X.H) ∧ y ∣ UltraPower.diag late (s l) * τ - β l := by
  filter_upwards [X.eventually_move D p q] with N ⟨τ, m, u, y, ny, h⟩ n s T T' rfl c c' dis o
  choose β mem dvd using Set.forall_mem_range.1 h
  obtain ⟨g, e⟩ := GaussianFoundations.Site.exists_extend c' even.injective.injOn
  obtain ⟨f, fix, off⟩ := exists_fix c' c dis (g⁻¹ • od τ, g⁻¹ • β)
  have unit (g : 𝔖) {x : X.Lim} (u : IsUnit x) : IsUnit (g • x) := u.map (MulSemiringAction.toRingHom _ _ g)
  refine ⟨f • g⁻¹ • od τ, f • g⁻¹ • y, f • g⁻¹ • β, X.copy_mem _ (X.copy_mem _ (X.axioms.move_mem _ m)), unit _ (unit _ (u.map _)), by simpa, ?_, off, fun l =>
    ⟨X.copy_mem _ (X.copy_mem _ (mem l)), ?_⟩⟩
  · refine (((lies_range_odd_oddEmbedding τ).image _).image _).mono ?_
    rintro _ ⟨_, ⟨a, k, rfl⟩, rfl⟩ m
    rw [f.injective (fix _ m)] at m
    exact Set.disjoint_left.1 disjoint_halves ⟨_, (e _ m).symm.trans (by simp)⟩ k
  obtain ⟨z, k⟩ := dvd l
  have o := (UltraPower.diag late).lies_iff.2 (o.apply l)
  rw [show ev _ = _ from move_eq even o e] at k
  exact ⟨f • g⁻¹ • z, by simpa [smul_sub, o.fixed fix] using congr(f • g⁻¹ • $k)⟩

variable [IsOrderedAddMonoid G] {C X φ deg} {j : K →ₒ R} {O T : Set GaussianFoundations.Site} {σ : F →+* R} {ρ : X.Lim →+* R} {M : G → ℝ → R}

theorem IsTailTerm.isModule (h : C.IsTailTerm X φ deg) (sym : C.Symmetric) (A : IsAmbient j σ O) (e : ∀ s, ρ (UltraPower.diag late (φ s)) = σ s) (cT : T.Countable)
    (dT : Disjoint C.S T) (idem : ∀ v t, M v t * M v t = M v t) (lies : ∀ v t, Lies (Set.range odd ∪ even '' T) (M v t))
    (sites : ∀ ⦃U s⦄, Lies Uᶜ s → Lies (even '' U)ᶜ (ρ s))
    (act : ∀ ⦃v w t s⦄, 0 ≤ v → 0 ≤ w → v + w ≤ C.top → t ∈ Set.Ioo 0 1 → s ∈ X.𝒜 (deg w + t • X.H) → Lies Tᶜ s → M (v + w) t * (ρ s * M v 0) = ρ s * M v 0)
    (zero : deg 0 = 0) (cont : ∀ v, 0 ≤ v → v ≤ C.top → Tendsto (‖M v ·‖) (𝓝[>] 0) (𝓝 ‖M v 0‖)) : C.IsModule σ T (M · 0) := by
  refine ⟨fun _ => idem .., fun _ => lies .., fun {v w η} v0 w0 l p => ?_⟩
  obtain ⟨t, near, t0⟩ := (((cont _ (add_nonneg v0 w0) l).eventually_lt_const (lt_add_of_pos_right _ (show 0 < η / 4 by positivity))).and (Ioo_mem_nhdsGT one_pos)).exists
  filter_upwards [h w0 ((le_add_of_nonneg_left v0).trans l) _ (eventually_move_off X (deg w) t0.1 (show 0 < η / 4 by positivity)), sym.pos] with i move μ0
  obtain ⟨n, lo, hi⟩ : ∃ n : ℕ, 1 ≤ 2 * (n * ‖C.p i‖) ∧ n * ‖C.p i‖ ≤ 1 := by
    have a : (1 : ℝ) ≤ ⌊1 / ‖C.p i‖⌋₊ := Nat.one_le_cast.2 (Nat.floor_pos.2 ((one_le_div μ0).2 (rank_le_one _)))
    exact ⟨_, by nlinarith [(div_lt_iff₀ μ0).1 (Nat.lt_floor_add_one (1 / ‖C.p i‖))], (le_div_iff₀ μ0).1 (Nat.floor_le (by positivity))⟩
  obtain ⟨B, oB⟩ := exists_copies (C.idem_p i) hi cT ((C.lies_p i).mono dT.subset_compl_right)
  obtain ⟨W, sW, cW, oW⟩ := (lies_prod.1 oB).1.exists_countable
  have os l : Lies (C.S ∪ W) (φ (emb K F (B.a l) * C.pad i w)) :=
    φ.lies_iff.2 (on_mul (on_emb ((oW.apply l).mono Set.subset_union_right)) ((C.lies_pad ..).mono Set.subset_union_left))
  obtain ⟨τ, y, β, mem, u, ny, oτ, off, k⟩ :=
    move B.a hi rfl cT (C.countable.union cW) (dT.union_left (Set.subset_compl_iff_disjoint_right.1 sW)) (lies_pi.2 os)
  obtain ⟨z, oz, inv⟩ := exists_quasi (C.countable.union cW) oτ
  replace inv x : ρ z * (ρ τ * x) = x := by rw [← mul_assoc, ← map_mul, u.mul_left_cancel (b := z * τ) (c := 1) (by rwa [← mul_assoc, mul_one])]; simp
  have oM {U} (d : Disjoint U T) v t : Lies (even '' U)ᶜ (M v t) :=
    (lies v t).mono (Set.union_subset odd_off ((Set.disjoint_image_iff even.injective).2 d).subset_compl_left)
  have extra := rank_one_sub_mul (x := ρ z * M (v + w) t) (y := ρ τ * M (v + w) 0) (idem (v + w) 0) (by
    have := act (add_nonneg v0 w0) le_rfl (by simpa) t0 (by simpa [zero]) (lies_prod.1 off).1
    rw [add_zero] at this
    rw [mul_assoc, this, inv])
  obtain ⟨Y, dvd, nY⟩ := exists_dvd_all .univ ![(1 - M (v + w) 0) * (ρ z * M (v + w) t), (1 - M (v + w) 0) * ρ z * ρ y]
  simp only [Finset.mem_univ, forall_const, Fin.forall_fin_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at dvd nY
  grw [extra, rank_mul_le_right, rank_mul_le_right, norm_hom, ny] at nY
  have comm {U a} (d : Disjoint U T) (o : Lies U (a : K)) := ((lies_cst A o).apart (on_sub on_one (oM d (v + w) 0)) disjoint_compl_right).commute
  have := Copies.le_of_dvd (P := cst σ (C.p i)) (x := (1 - M (v + w) 0) * σ (C.pad i w) * M v 0) (y := Y)
    ⟨(cst σ <| B.a ·), (cst σ <| B.b ·), fun k l => by rw [← map_mul, B.mul, apply_ite (cst σ), map_zero]⟩
    (by rw [← mul_assoc, (comm dT (C.lies_p i)).left_comm]; congr 2; exact (map_mul σ (emb K F _) _).symm.trans (by rw [pad, ← mul_assoc, sym.target]))
    (by rw [← map_mul, C.idem_p]) fun a => by
      obtain ⟨mem, x, f⟩ := k a
      rw [(((UltraPower.diag late).lies_iff.2 (os a)).apart oτ disjoint_compl_right).commute] at f
      convert dvd_add (dvd.1.mul_right (ρ (β a) * M v 0)) (dvd.2.mul_right (ρ x * M v 0)) using 1
      replace f := congr(ρ z * ((ρ $f) * M v 0))
      rw [map_sub, map_mul ρ, e] at f
      simp only [map_mul, mul_sub, sub_mul, mul_assoc, inv] at f
      simp only [mul_assoc, (comm (Set.subset_compl_iff_disjoint_right.1 sW) (oW.apply a)).left_comm, ← f, ← mul_add,
        act v0 w0 l t0 mem ((lies_prod.1 off).2.apply a), add_sub_cancel]; rfl
  nlinarith [mul_le_mul_of_nonneg_right (this.trans (show _ ≤ η / 2 by linarith)) μ0.le, norm_nonneg ((1 - M (v + w) 0) * σ (C.pad i w) * M v 0)]

end FormsAsCovers.Near.Cells
