import Gln.GaussianModel.Varieties.CycleClasses.Norm
import Gln.GaussianModel.Varieties.CycleClasses.SplitComplexProduct
import Gln.GaussianModel.Varieties.Jets.DiagonalClass
import Gln.GaussianModel.Cohomology.Weil.Nilpotent

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace GaussianVarieties.Class
open Filter GaussianCohomology ClassSpace GaussianFoundations.Laurent RamanujanBound RamanujanBound.Variety Jets
open Fintype (card)

structure Stages (S : Blocks) (I : Type*) where
  u : I → S.ι → ℕ
  pos (i j) : 0 < u i j

variable {R σ : Type} {I : Type*} [OpField R] [Algebra Qbar R] {X Y : Variety Qbar} {S T : Blocks} [e : Embedded X S] [e' : Embedded Y T]
  (s : Stages S I) {x : X.System σ} {c : ℕ} {N : ℝ} {B : X.Mod}

abbrev Stages.comap {J : Type*} (f : J → I) : Stages S J := ⟨fun j => s.u (f j), fun j => s.pos (f j)⟩

def Stages.vol (i : I) : ℝ := S.vol (s.u i ·)

theorem Stages.vol_pos (i) : 0 < s.vol i := S.vol_pos fun j => Nat.cast_pos.2 (s.pos i j)

variable (X) in
abbrev Stages.axes (i : I) := e.axes (s.u i)

variable (X) in
abbrev Stages.axes₂ (i : I) := (Embedded.prod (e := e) (e' := e)).axes (Sum.elim (s.u i) (s.u i))

theorem Stages.ample (i) : X.Ample (s.axes X i).deg := (e.polarises (s.pos i)).ample

variable (σ) in
theorem exists_split_complex_presents [Fintype σ] (c : ℕ) : ∃ tw : ℕ → ℤ, ∀ {X : Variety Qbar} {x : X.System σ} {N B}, IsBundle x c N B → 0 ≤ N → ∃ L : Cx x.scale tw,
    (∀ n, L.Split (2 * c) n) ∧ (∃ v, L.tail.Presents B v) ∧ ∀ p, card (L.V p) ≤ (card σ + 1) ^ (p + 1) * N :=
  ⟨fun p => c + 2 * c * ((0 : ℕ) - (0 + p : ℕ)), fun h p =>
    have ⟨L, a, b, l⟩ := h.exists_complex_frames_card_le p 0
    ⟨L.drop 0, fun _ => (a _).drop, b.1, fun p => (l (0 + p)).trans (by simp)⟩⟩

omit e in
theorem bundle_of [Module.Finite X.A B] (h : IsBundle x c N B) : X.Bundle B := ⟨‹_›, h.flatOn⟩

omit e e' in
theorem isBundle_pull (h : IsBundle x c N B) (f : Map Y X) [f.Linear] : IsBundle (x.along f) c N (f.pull B) := fun j => by
  obtain ⟨ι, v, φ, l, a, b, k⟩ := h j
  let ψ (i) : f.pull B ⟶ Y.O.twist (c • f.deg x.deg) := f.pullDesc B _ (f.ring.toSemilinearMap.comp (φ i)) fun _ _ m => by
    simpa using f.map_mem (b i _ _ m)
  have z (i m) : ψ i (f.toPull B m) = f.ring (φ i m) := f.descLin_toPull ..
  refine ⟨ι, fun i => f.toPull B (v i), fun i => (ψ i).hom, l, fun i => map_nsmul f.deg .. ▸ f.toPull_mem (a i), fun i _ _ => (ψ i).map_mem, ?_⟩
  refine Map.Pull.induction f (fun m => ?_) (fun _ _ a b => ?_) fun r _ a => ?_
  · simpa [z, f.toPull_smul, System.along] using congrArg (f.toPull B) (k m)
  · simp only [map_add, add_smul, Finset.sum_add_distrib, a, b, smul_add]
  · simp only [map_smul, smul_assoc, ← Finset.smul_sum, a]; exact smul_comm ..

variable (X R) in
theorem exists_diagonal : ∃ (c : ℕ) (C : ℝ), 0 < C ∧ ∀ i, ∃ (r : ℝ) (V : X.Mod) (B B' : (X.prod X).Mod), 0 < r ∧ IsNilpotent (r⁻¹ • ord R V - 1) ∧
    Module.Finite X.A V ∧ Module.Finite (X.prod X).A B ∧ Module.Finite (X.prod X).A B' ∧
    IsBundle (s.axes X i) c (C * r) V ∧ IsBundle (s.axes₂ X i) c (C * (r / s.vol i)) B ∧ IsBundle (s.axes₂ X i) c (C * (r / s.vol i)) B' ∧
    CorrespondenceSpace.mult (ord R V) = ord R B - ord R B' := by
  obtain ⟨c, C, H⟩ := Jets.exists_diagonal (X := X) (R := R)
  refine ⟨c, max C 1, by positivity, fun i => ?_⟩
  obtain ⟨r, V, B, B', r0, k, v, b, q⟩ := H _ (s.pos i)
  have l : C * r / s.vol i ≤ max C 1 * (r / s.vol i) := by have := s.vol_pos i; rw [mul_div_assoc]; gcongr; simp
  refine ⟨r, V, B, B', Nat.cast_pos.2 r0, ?_, k.finite, (b B (by simp)).1, (b B' (by simp)).1, v.mono le_rfl (by gcongr; simp),
    (b B (by simp)).2.mono le_rfl l, (b B' (by simp)).2.mono le_rfl l, q⟩
  have := (Weil.isNilpotent_ord_sub R k).smul (r : ℝ)⁻¹
  rwa [smul_sub, ← nsmul_one (A := ClassSpace X R), ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (by positivity)] at this

variable (X R) in
def multipliers : Subalgebra ℝ (I → ClassSpace X R) where
  carrier := {z | ∃ C ≥ 0, ∀ i x, e.norm R (s.u i) (z i * x) ≤ C * e.norm R (s.u i) x}
  mul_mem' := fun ⟨A, A0, a⟩ ⟨B, B0, b⟩ => ⟨A * B, by positivity, fun i x => by grw [Pi.mul_apply, mul_assoc, a, b, mul_assoc]⟩
  add_mem' := fun ⟨A, A0, a⟩ ⟨B, B0, b⟩ => ⟨A + B, by positivity, fun i x => by grw [Pi.add_apply, add_mul, map_add_le_add, a, b, add_mul]⟩
  algebraMap_mem' r := ⟨|r|, abs_nonneg r, fun i x => by simp [← Algebra.smul_def, map_smul_eq_mul]⟩

variable [IsHard (lin R)] [AlgClosed R] {s}

theorem exists_inverse {z : I → ClassSpace X R} (h : z ∈ multipliers R X s) (n : ∀ i, IsNilpotent (z i - 1)) : ∃ w ∈ multipliers R X s, w * z = 1 := by
  refine ⟨∑ j ∈ .range (Module.finrank ℝ (ClassSpace X R)), (1 - z) ^ j, sum_mem fun j _ => pow_mem (sub_mem (Subalgebra.one_mem _) h) j, ?_⟩
  refine ((congrArg _ (sub_sub_cancel 1 z).symm).trans (geom_sum_mul_neg ..)).trans (sub_eq_self.2 (funext fun i => Algebra.lmul_injective (R := ℝ) ?_))
  have := LinearMap.aeval_self_charpoly (Algebra.lmul ℝ _ (-(z i - 1)))
  rwa [((n i).neg.map _).charpoly_eq_X_pow_finrank, Polynomial.aeval_X_pow, ← map_pow, neg_sub, ← map_zero (Algebra.lmul ℝ (ClassSpace X R))] at this

theorem bundle_mem [Fintype σ] {x : I → X.System σ} {m : ℕ} {C : ℝ} {N : I → ℝ} {B : I → X.Mod} [∀ i, Module.Finite X.A (B i)] (C0 : 0 < C) (N0 : ∀ i, 0 < N i)
    (h : ∀ i, IsBundle (x i) c (C * N i) (B i)) (g : ∀ i, X.Generated (m • e.unit (s.u i) - (x i).deg)) : (fun i => (N i)⁻¹ • ord R (B i)) ∈ multipliers R X s := by
  obtain ⟨tw, H⟩ := exists_split_complex_presents σ c
  obtain ⟨a, pos⟩ := ((eventually_all_finset (.Iic X.width)).2 fun j _ => tendsto_natCast_atTop_atTop.eventually_ge_atTop (-tw (j + 1))).exists
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a + tw 1 by linarith [pos 0 (by simp)])
  obtain ⟨A, A0, tws⟩ := exists_norm_twist_le R X m (-a)
  obtain ⟨D, D0, dim⟩ := exists_dimH_le (X := X) (R := R) (S.width + 1 + b * m)
  refine ⟨A * ((card σ + 1) ^ 2 * C * D), by positivity, fun i => ?_⟩
  refine le_norm _ (.mulLeft ℝ ((N i)⁻¹ • ord R (B i))) (by positivity) fun E p => ?_
  have := N0 i
  obtain ⟨L, sp, ⟨v, pr⟩, l⟩ := H (h i) (by positivity)
  have gx := generated_system (x i)
  have sp (n) := (sp (n + 1)).tail
  have f {g} (h : X.Generated g) (j) (l : j ≤ X.width) : E.Fine (g + a • (x i).deg + tw (j + 1) • (x i).deg) := by
    obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a + tw (j + 1) by linarith [pos j (by simpa)])
    exact p.fine (generated_cast (h.add (gx.nsmul b)) (by rw [← natCast_zsmul, ← hb]; module))
  have q : e.Positive ((syz E L.tail 0).twist (a • (x i).deg)) := fun v => Rep.fine_twist.2 <|
    fine_syzygy sp p.isSheaf fun j _ => f (generated_unit X v) _ (by omega)
  have k : ord R (B i) * E.cl = twist ((-a : ℤ) • (x i).deg) ((syz E L.tail 0).twist (a • (x i).deg)).cl := by
    rw [← twist_cl, twist_twist, (syzygy_zero_like_tensor E pr).cl, ← times_cl (bundle_of (h i)) p.isSheaf, times_eq_mul (bundle_of (h i))]; simp
  rw [LinearMap.mulLeft_apply, smul_mul_assoc, map_smul_eq_mul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ this, k]
  grw [tws _ _ gx (g i), q.norm_le, Rep.dimH_twist, dimH_syzygy_le sp p.isSheaf (f ((generated_unit X _).nsmul _)),
    mul_le_mul (l 1) (dim (s.u i) E _ p (generated_cast ((g i).nsmul b) (by rw [show tw (0 + 1) = b - a by linarith]; module))) (E.dimH_nonneg ..) (by positivity)]
  exact le_of_eq (by ring)

theorem diagonal_mem (t : Stages T I) (f : Map Y (X.prod X)) [f.Linear] {m : ℕ} (g : ∀ i, Y.Generated (m • e'.unit (t.u i) - f.deg (s.axes₂ X i).deg)) :
    (fun i => s.vol i • pull f (CorrespondenceSpace.Δ X)) ∈ multipliers R Y t := by
  obtain ⟨c, C, C0, H⟩ := Class.exists_diagonal R X s
  choose r V B B' r0 nil _ _ _ v b b' eq using H
  have k {Z : Variety Qbar} {U} [Embedded Z U] {w} {x : Z.System (Fin w)} {N} {B : Z.Mod} [Module.Finite Z.A B] (h : IsBundle x c N B) (f : Map Y Z) [f.Linear] : ord R (f.pull B) = pull f (ord R B) := by
    rw [← times_one (bundle_of h), pull_times _ f (bundle_of h), pull_one, times_one (bundle_of (isBundle_pull h f))]
  obtain ⟨w, m, inv⟩ := exists_inverse (bundle_mem (R := R) (s := t) (m := m) C0 r0 (fun i => isBundle_pull (v i) ((X.snd X).comp f)) fun i =>
    generated_cast ((g i).add (((generated_unit X (s.u i)).comap (X.fst X)).comap f)) (by
      rw [sub_add, ← map_sub]; exact congrArg (_ - f.deg ·) (Prod.ext (sub_self _) (sub_zero _)))) fun i => by
      simpa [k (v i)] using (nil i).map (pullHom R ((X.snd X).comp f))
  have p (i) := div_pos (r0 i) (s.vol_pos i)
  convert mul_mem m (sub_mem (bundle_mem C0 p (fun i => isBundle_pull (b i) f) g) (bundle_mem C0 p (fun i => isBundle_pull (b' i) f) g)) using 2 with i
  rw [Pi.mul_apply, Pi.sub_apply, k (b i), k (b' i), ← smul_sub, ← map_sub, ← eq, ← CorrespondenceSpace.comp_Δ (CorrespondenceSpace.mult _), CorrespondenceSpace.mult_comp, pull_mul, pull_pull, ← k (v i),
    inv_div, div_eq_mul_inv, mul_smul, ← smul_mul_assoc, mul_smul_comm, ← mul_assoc, show w i * _ = 1 from congrFun inv i, one_mul]

variable (X R) in
theorem exists_norm_cl_le (m : ℤ) : ∃ C > 0, ∀ u (E : X.Rep R), e.Positive (E.twist (m • e.unit u)) →
    e.norm R u E.cl ≤ C * E.dimH 0 ((S.width + 1 + m) • e.unit u) := by
  obtain ⟨C, C0, h⟩ := exists_norm_twist_le R X 1 (-m)
  refine ⟨C, C0, fun u E p => ?_⟩
  have := (h u _ (generated_unit X u) (by simpa using Variety.Generated.zero) _).trans (mul_le_mul_of_nonneg_left (p.norm_le u) C0.le)
  rw [← twist_cl, twist_twist] at this
  simpa [add_smul, -twist_cl] using this

variable (X R) in
theorem exists_norm_ord_le (m : ℕ) : ∃ C > 0, ∀ u (V : X.Mod), X.Coherent V → e.GoodFrom V (m • e.unit u) →
    e.norm R u (ord R V) ≤ C * Module.finrank Qbar (V.deg ((m + (S.width + 1)) • e.unit u)) := by
  obtain ⟨C, C0, h⟩ := exists_norm_cl_le R X m
  refine ⟨C, C0, fun u V c g => ?_⟩
  have f (v) : (V.times R R).Fine (m • e.unit u + e.unit v) := Rep.fine_times R c (g v).higher
  refine (h u _ fun v => Rep.fine_twist.2 (f v).cast).trans_eq (congrArg _ ?_)
  rw [add_nsmul, ← unit_nsmul (S.width + 1), ← Int.cast_natCast (R := ℝ), ← (g _).euler, show (S.width + 1 + m : ℤ) • e.unit u = m • e.unit u + e.unit ((S.width + 1) • u) by
    rw [unit_nsmul]; module, ← (f _).chi, ← chi_twist_cl (Rep.isSheaf_times R c), ← ord, twist_ord, chi_ord (M := V.twist _) c]
  simp

end GaussianVarieties.Class
