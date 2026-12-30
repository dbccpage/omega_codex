import Gln.GaussianModel.SteinbergForms.Leaf.PotentialTheory.GenericMargin
import Gln.GaussianModel.SteinbergForms.Leaf.Weight.VertexCoordinates
import Gln.GaussianModel.SteinbergForms.Leaf.Weight.CutoffIdeal
import Gln.GaussianModel.SteinbergForms.Leaf.Hartogs.LocallyNearlyAnalytic

noncomputable section
namespace SteinbergForms.Leaf.Vertex
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Filter Set Potential
open MvPolynomial (aeval eval)
open scoped NNReal MatrixGroups Topology Matrix
variable [SteinbergRankThree.Datum] {m : ℕ} (v : Vertex m) {F : MvPolynomial (Option (Fin 2 × Fin m)) ℤ} {K V : Set (Pt (m + 1))} {μ ν : ℝ}

private theorem piece_le (l : μ ≤ ν) : v.piece F μ ⊆ v.piece F ν := fun _ h =>
  ⟨h.1, fun j => Icc_subset_Icc (negPower_anti l) (by simpa) (h.2.1 j), (negPower_anti l).trans h.2.2⟩

private theorem exists_le_wall (h : Bounded K) (k) : Above (K ∩ v.piece 1 1) (·.wall k (v.basis k 0)) := by
  obtain ⟨U, s, l⟩ := h.exists_steady
  choose C b using fun j => s.leg_le k (algebraMap _ _ ∘ (v.basis k)⁻¹.1 j)
  let D := Finset.univ.sup C * (Finset.univ.sup (fun i => pw (v.height k i)) * (pw (-1) / pw (v.height k 0)))
  refine ⟨(D + 1)⁻¹, by simp, fun z ⟨x, o, y, _⟩ => (inv_le_iff_one_le_mul₀' (by simp)).2 (le_trans ?_ (mul_le_mul_left le_self_add _))⟩
  obtain ⟨j, e, -⟩ := z.cross o k
  have E : z.vector k = (algebraMap _ Curve).mapMatrix (v.basis k)⁻¹.1 *ᵥ (algebraMap _ Curve).mapMatrix (v.basis k).1 *ᵥ z.vector k := by
    rw [Matrix.mulVec_mulVec, ← map_mul, Units.inv_mul, map_one, Matrix.one_mulVec]
  rw [← e, E, Matrix.mulVec, dotProduct]; refine Valuation.map_sum_le _ fun i _ => (Valuation.map_mul ..).trans_le ?_
  rw [mul_assoc]; refine mul_le_mul' (Finset.le_sup_of_le (Finset.mem_univ j) (b j z (l x) i)) (((z.wall_eq o k (v.basis k i)).trans (Roots.nnnorm_sharp _)).ge.trans ?_)
  grw [← Finset.le_sup (Finset.mem_univ i), mul_assoc, ← div_le_iff₀' (negPower_pos _), mul_comm_div, ← v.nnnorm_form o, ← v.nnnorm_form o]
  refine i.cases (le_mul_of_one_le_left' (negPower_zero ▸ negPower_anti (by simp))) fun i => ?_
  have := y (some (k, i)); rw [coord, nnnorm_div] at this
  exact (div_le_iff₀ (pos_iff_ne_zero.2 fun e => by simp [e] at this)).1 this.2

private theorem eventually_near (F : MvPolynomial (Option (Fin 2 × Fin m)) ℤ) {q} (l : q < 1) : ∃ r < 1, ∀ᶠ μ in 𝓝[>] 0, ∀ s : _ → ℂ_[ℓ], ∀ t : _ → Cl,
    (∀ i, ‖s i‖₊ ≤ pw (-μ) ∧ ‖s i - toC (t i)‖₊ ≤ q * pw (-μ)) → ‖aeval s F - toC (aeval t F)‖₊ ≤ r * pw μ := by
  obtain ⟨r, a, b⟩ := exists_between l
  obtain ⟨D, o, c⟩ := ((tendsto_id.const_mul q).eventually_lt_const (u := r) (v := q * 1) (by simpa)).exists_gt
  use r, b
  filter_upwards [eval_margin (algebraMap ℤ ℂ_[ℓ]) F (fun _ => by simpa using IsUltrametricDist.nnnorm_intCast_le_one ..) o,
    (tendsto_negPower_nhdsGT.const_mul r).eventually_const_le (u := q * D) (by simpa)] with μ h k s t e
  rw [show toC (aeval t F) = _ from MvPolynomial.map_aeval t (toC (K := Cl)).toRingHom F, Subsingleton.elim (RingHom.comp ..) (algebraMap ℤ ℂ_[ℓ])]
  exact ((h s (e · |>.1)).2 _ q l.le (e · |>.2)).trans k

private theorem eventually_walled (h : ∀ j, Leading V (v.coord j)) (F) : ∀ᶠ μ : ℝ in 𝓝[>] 0, ∀ q : ℚ, q = μ → Edge (v.piece F μ) V ∅ →
    Walled (v.piece F μ) (V ∩ v.piece F μ) {z | ∀ ν < μ, z ∉ v.piece F ν} ∧ Modulus (V ∩ v.piece F μ) fun z => ‖aeval (v.coord · z) F‖₊ := by
  choose q l k using id h; choose g a k using fun j => k j 1 one_pos
  obtain ⟨r, o, H⟩ := eventually_near F ((Finset.sup_lt_iff (s := .univ) one_pos).2 fun j _ => l j)
  filter_upwards [H, self_mem_nhdsWithin]; rintro _ H p μ rfl E; rw [mem_Ioi] at p
  have A : Analytic V fun z => aeval (g · z) F := by simpa [MvPolynomial.aeval_def] using analytic_mvPolynomial_eval a (F.map (algebraMap ..))
  replace H (z) (m : z ∈ V) (b : ∀ j, ‖v.coord j z‖₊ ≤ pw (-μ)) : Akin (pw μ) (aeval (v.coord · z) F) (toC (aeval (g · z) F)) :=
    .of_lt <| (H _ _ fun j => ⟨b j, (k j z m).trans (mul_le_mul' (Finset.le_sup (Finset.mem_univ j)) (max_le (negPower_zero ▸ negPower_anti (by linarith)) (b j)))⟩).trans_lt
      (mul_lt_of_lt_one_left (negPower_pos _) o)
  refine ⟨?_, _, (Leading.of_analytic A).subset inter_subset_left, fun z m => ((H z m.1 (m.2.2.1 · |>.2)).cases.resolve_right fun h => h.1.not_ge m.2.2.2).symm⟩
  have W : Walled (v.piece F μ) V {z | ∀ ν < (μ : ℝ), z ∉ v.piece F ν} := ⟨∅, E, by simp⟩
  convert ((W.ge (fun _ => μ) (fun j => .of_leading (h j)) fun z _ j e ν l m => l.not_ge (negPower_le_negPower.1 ((m.2.1 j).1.trans e.le))).all
    (fun j => ⟨.of_leading ((h j).subset fun _ => And.left), .pw (-μ), .const (negPower_pos _)⟩) fun z _ _ j e ν l m => l.not_ge (by simpa using e.ge.trans (m.2.1 j).2)).ge
    (fun _ : Unit => μ) (fun _ => (Modulus.of_analytic A).subset fun _ m => m.1.1) fun z x _ e ν l m =>
      l.not_ge (negPower_le_negPower.1 (m.2.2.trans ((H z x.1.1 (by simpa using x.2)).le_iff.2 (by simp [e])))) using 1
  ext z; simp only [piece, mem_inter_iff, mem_ofPred_eq, mem_Icc, forall_and, Rat.cast_neg, forall_const, and_assoc, ← nnnorm_toC]
  exact and_congr_right fun m => by rw [and_iff_right (E.1.1.log_ne m)]; exact and_congr_right' (and_congr_right fun b => (H z m b).ge_iff)

theorem exists_corners (h : Bounded K) {N} (n : N ∈ close K) : ∃ F₀ : MvPolynomial _ ℤ, F₀.map (Int.castRingHom (ZMod ℓ)) ≠ 0 ∧ ∀ F, F₀ ∣ F →
    ∀ᶠ μ : ℚ in 𝓝[>] 0, ∀ (ι : Type) [Finite ι] (a b : ι → Pt (m + 1) → ℝ≥0) U, U = {z ∈ v.piece F μ | ∀ i, a i z ≤ b i z} →
      (∀ i, a i ∈ v.monomials F ∧ b i ∈ v.monomials F ∧ Above U (b i)) → ∃ t : Finset (Set (Pt (m + 1))), K ∩ U ⊆ ⋃₀ t ∧
        ∀ V ∈ t, Affinoid V ∧ V ⊆ U ∧ (∃ x ∈ K, ∀ z ∈ V, (x, z) ∈ N) ∧ (∀ g ∈ v.monomials F, Above V g → Harmonic V fun z => lg (g z)) ∧
          ∀ φ, Psh V φ → ∀ x ∈ V, ∀ ε > 0, ∃ z ∈ V ∩ v.corners F μ a b, φ x ≤ φ z + ε := by
  have b := h.subset (inter_subset_left (t := v.piece 1 1))
  have P : ∀ᶠ V in fine (K ∩ v.piece 1 1), (∀ j, Leading V (v.coord j)) ∧ (∀ k a, Leading V fun z => z.form k a / v.form k 0 z) ∧ ∃ x ∈ K, ∀ z ∈ V, (x, z) ∈ N := by
    filter_upwards [fine_bounded b, fine_ratio b, eventually_all.2 fun k => (slow_wall b k _).above (v.exists_le_wall h k), fine_mono inter_subset_left (fine_of n)] with V b r p n
    have o (k z) (m : z ∈ V) : v.form k 0 z ≠ 0 := by rw [← nnnorm_pos, v.nnnorm_form (b.log_ne m)]; exact div_pos ((p k).pos m) (negPower_pos _)
    have L (k a) : Leading V fun z => z.form k a / v.form k 0 z :=
      ((r k a _ ((p k).mono fun z m => (z.wall_eq (b.log_ne m) ..).le)).mul (.const (toC (scalar (v.height k 0))))).near (powNeg_lt_one_iff.2 one_pos) fun z m => by
        rw [Pi.mul_apply, div_mul]; exact nn_div_sub_le (o k z m) (powNeg_lt_one_iff.2 one_pos) (by simp) (v.form_near k 0) le_rfl
    refine ⟨?_, L, n⟩; rintro (_ | ⟨k, i⟩)
    · exact ((b.leading_coord v.centre).mul (.const (toC (scalar v.depth))⁻¹)).congr fun _ _ => (div_eq_mul_inv ..).symm
    refine ((L k (algebraMap ℚ_[ℓ] _ ∘ v.basis k i.succ)).mul (.const (toC (scalar (v.height k i.succ)))⁻¹)).near (powNeg_lt_one_iff.2 one_pos) fun z m => ?_
    grw [Pi.mul_apply, ← div_eq_mul_inv, div_right_comm, coord, ← sub_div, nnnorm_div, v.form_near, nnnorm_div, mul_div_assoc]
  obtain ⟨F, p, H⟩ := exists_splits b (by simp; omega) (P.mono fun _ h j => leading_rounded (h.1 j)) P
  refine ⟨F, p, fun F d => ?_⟩
  obtain ⟨ν, ⟨t, f, c, H⟩, (o : 0 < ν)⟩ := ((H F d).and self_mem_nhdsWithin).exists
  obtain ⟨⟨t, rfl⟩, r, l, R⟩ := And.intro f.exists_finset_coe (eventually_near F (powNeg_lt_one_iff.2 one_pos))
  have T : Tendsto (Rat.cast : ℚ → ℝ) (𝓝[>] 0) (𝓝[>] 0) := (Rat.continuous_coe_real.tendsto' 0 0 (by simp)).inf (by simp)
  filter_upwards [T.eventually (R.and (.and (Ioo_mem_nhdsGT (lt_min o one_pos)) (t.eventually_all.2 fun V m => v.eventually_walled (H V m).1.1 F)))]
  rintro μ ⟨R, ⟨-, o⟩, W⟩ ι _ a b U e M
  rw [lt_min_iff] at o
  have u : U ⊆ v.piece F μ := e ▸ fun _ => And.left
  refine cover_bind (fun z m => c ⟨m.1, (u m.2).1, (v.piece_le o.2.le (u m.2)).2.1, by simp⟩) fun V m => ?_
  obtain ⟨⟨-, L, n⟩, E⟩ := H V m
  obtain ⟨⟨T, W, B⟩, f⟩ := W V m μ rfl <| E.subset fun z ⟨_, m⟩ => ⟨fun j => by simpa using ((v.piece_le o.1.le m).2.1 j).2, (negPower_anti o.1.le).trans <| by
    simpa only [nnnorm_toC] using (Akin.of_lt ((R _ (rounded <| v.coord · z) fun j => ⟨(m.2.1 j).2, (sub_rounded _).trans (mul_le_mul_right (m.2.1 j).2 _)⟩).trans_lt
      (mul_lt_of_lt_one_left (negPower_pos _) l))).ge_iff.1 m.2.2⟩
  have G {g} (m : g ∈ v.monomials F) : Modulus (V ∩ v.piece F μ) g := by
    refine Submonoid.closure_induction ?_ ⟨1, .const 1, by simp⟩ (fun _ _ _ _ => .mul) m
    rintro _ (⟨q, rfl⟩ | ⟨k, a, rfl⟩ | ⟨y, rfl⟩ | rfl)
    exacts [.pw q, .of_leading ((L k a).subset inter_subset_left), ⟨_, W.1.1.leading_tilt y, by simp⟩, f]
  choose q Q using fun i => show ∃ q : ℚ, ∀ z ∈ U, pw q < b i z from
    let ⟨_, p, l⟩ := (M i).2.2; let ⟨q, _, h⟩ := exists_btwn p; ⟨q, fun z m => h.trans_le (l z m)⟩
  have W := Walled.ge (S := U) (B := {z | z ∈ U → ∀ ν < (μ : ℝ), z ∉ v.piece F ν}) ⟨T, W.subset fun _ m => u m.2, fun t m z x e _ => B t m z x e⟩ q
    (fun i => G (M i).2.1) fun z _ i e m => ((Q i z m).ne' e).elim
  obtain ⟨A, P⟩ := W.peak (V := V ∩ U) (fun i => ⟨(G (M i).1).subset fun _ => And.left, (G (M i).2.1).subset fun _ => And.left, _, negPower_pos _, fun _ m => m.2 i⟩)
    (Subset.antisymm (fun z m => ⟨⟨⟨m.1, u m.2⟩, fun i => (Q i z m.2).le⟩, (e ▸ m.2).2⟩) fun z m => ⟨m.1.1.1, e ▸ ⟨m.1.1.2, m.2⟩⟩) inter_subset_right
  exact ⟨{V ∩ U}, fun z m => ⟨_, Finset.mem_singleton_self _, m.2, m.1.2⟩, fun _ m => Finset.mem_singleton.1 m ▸ ⟨A, inter_subset_right,
    n.imp fun _ h => ⟨h.1, fun z m => h.2 z m.1⟩, fun g m => ((G m).subset (inter_subset_inter_right _ u)).harmonic,
    fun φ h x m ε p => (P φ h x m ε p).imp fun z h => ⟨⟨h.1, h.2.1.imp_left (· h.1.2)⟩, h.2.2⟩⟩⟩

end Vertex

namespace Setting
open GaussianFoundations Maass RankTwoForms MeasureTheory Potential Filter Set
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Topology
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] (L : Setting K (m + 1) Γ G)

variable {L} in
theorem Fun.IsBoundedByPow.of_peak {φ : L.Fun} {Z V B w} {Ψ : Pt (m + 1) → ℝ} (h : φ.IsBoundedByPow Z (V ∩ B) w) (a : φ.Near V w) (H : Harmonic V Ψ) (e : ∀ z ∈ V, w z = pw (-Ψ z))
    (P : ∀ φ, Psh V φ → ∀ x ∈ V, ∀ ε > 0, ∃ z ∈ V, z ∈ B ∧ φ x ≤ φ z + ε) : φ.IsBoundedByPow Z V w := by
  classical
  obtain ⟨χ, a, l⟩ := a
  replace l := l.mono (Z' := Z) le_top le_rfl fun _ _ => le_rfl
  replace h := sub_sub_cancel φ χ ▸ h.sub (l.subset inter_subset_left)
  obtain ⟨⟨C, b⟩, ⟨A, up⟩, D, lo⟩ := And.intro χ.exists_le (And.intro H.bdd (H.const_mul (-1)).bdd)
  have k : χ.IsBoundedByPow Z V fun z => if z ∈ B then w z else C :=
    ((h.mono (by simp) le_rfl (by simp +contextual)).union (b.mono (V := Bᶜ) le_top le_top (by simp +contextual))).subset (by grind)
  refine sub_add_cancel φ χ ▸ l.add (k.transfer a fun ε p => ?_)
  obtain ⟨η, u, (o : 0 < η)⟩ := ((((tendsto_negPower_neg_nhdsGT.sub_const 1).const_mul (pw (-A))).eventually_le_const (u := ε) (by simpa)).and self_mem_nhdsWithin).exists
  have o : 1 < pw (-η) := negPower_zero ▸ powNeg_lt_powNeg_iff.2 (by simpa)
  have E (z) (m : z ∈ V) (N : ℕ) : pw (-(N * (Ψ z + η))) = (w z + pw (-Ψ z) * (pw (-η) - 1)) ^ N := by
    rw [e z m, ← mul_one_add, add_tsub_cancel_of_le o.le, ← pw_add, negPower_pow]; ring_nf
  refine ⟨_, mul_pos (negPower_pos D) (tsub_pos_of_lt o), fun s => .of_forall fun N f a b z m => ?_⟩
  grw [le_of_peak P ((H.add (.const η)).const_mul N) ⟨s, a⟩ (fun z m x => by grw [b z m, E z m, ← lo z m]; simp [x]) m, E z m, up z m, u]

theorem corners (v : Vertex m) {Y} (h : Bounded Y) : ∃ Ω, Bounded Ω ∧ ∃ F₀ : MvPolynomial _ ℤ, F₀.map (Int.castRingHom (ZMod ℓ)) ≠ 0 ∧ ∀ F, F₀ ∣ F →
    ∀ᶠ μ : ℚ in 𝓝[>] 0, ∀ (ι : Type) [Finite ι] (a b : ι → Pt (m + 1) → ℝ≥0) U, U = {z ∈ v.piece F μ | ∀ i, a i z ≤ b i z} →
      (∀ i, a i ∈ v.monomials F ∧ b i ∈ v.monomials F ∧ Above U (b i)) → ∀ w : Pt (m + 1) → ℝ≥0,
        (∃ Ψ ∈ Submodule.span ℝ ((fun g z => lg (g z)) '' {g ∈ v.monomials F | Above U g}), ∀ z ∈ U, w z = pw (-Ψ z)) → ∀ (φ : L.Fun) Z θ,
          (∀ z ∈ Ω ∩ U, pw θ ≤ w z) → (∀ V ⊆ Ω ∩ U, Affinoid V → φ.Near V fun _ => pw θ) → φ.IsBoundedByPow Z (Ω ∩ U ∩ v.corners F μ a b) w → φ.IsBoundedByPow Z (Y ∩ U) w := by
  obtain ⟨Ω, n, A⟩ := around_bounded h
  obtain ⟨F, p, H⟩ := v.exists_corners h n
  refine ⟨Ω, A.1, F, p, fun F d => (H F d).mono fun μ H ι _ a b U e M w ⟨Ψ, s, E⟩ φ Z θ l N B => ?_⟩
  obtain ⟨t, c, H⟩ := H ι a b U e M
  refine .cover (V := id) fun z m => (c m).imp fun V ⟨m, y⟩ => ⟨m, y, ?_⟩
  obtain ⟨A, u, ⟨_, -, o⟩, H, P⟩ := H V m
  have i : V ⊆ Ω ∩ U := subset_inter o u
  exact (B.subset (inter_subset_inter_left _ i)).of_peak ((N V i A).mono le_rfl fun z m => l z (i m))
    (.span s (forall_mem_image.2 fun g m => H g m.1 (m.2.subset u))) (fun z m => E z (u m)) (by simpa only [mem_inter_iff, and_assoc] using! P)

end SteinbergForms.Leaf.Setting
