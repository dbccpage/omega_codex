import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.KoszulHomology

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Ranks
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Finset GenericFibreTheory.Rational HomologicalComplex
open CochainComplex (mappingCone)
open Infinity.True.Inverse.Down (kl rl koszul twistMulHom twistMulComplexHom tri_cone kl_iso gradedHomologyLength_koszul_le gradedHomologyLength_twist gradedHomologyLength_eq_elength_part cone_exact kl_saturated plain coneIso)
open Diagonal.PartialClassEmbedding (one total total_ext total_le total_one ext_one kl_ext kl_one rl_one_obj_eq_ite)
open Rate.Roof (serreQuotientRank serreQuotientRank_eq serreQuotientRank_map)
open scoped ENNReal

variable {R : Type} [Ring R] [BigLength R] {r : ℕ} {K L : GradedComplex (spaceDeg r) R} {M N : GrMod (spaceDeg r) (ModuleCat.{0} R)} {a n j : ℤ} {c : ℝ≥0∞}
  {l : List (Subring.center (MvPolynomial (Fin (r + 1)) ℤ))}

attribute [local instance] HasDerivedCategory.standard

local notation "𝐃" => Functor.obj DerivedCategory.Q
local notation "𝐱" => Infinity.True.Inverse.Down.all (plain r)

abbrev tot (M : GrMod (spaceDeg r) (ModuleCat.{0} R)) (a : ℤ) : ℝ≥0∞ := total 𝐱 (one.obj M) a

theorem total_sum (e : n + (r + 1) = a) : total 𝐱 K a ≤ 2 ^ (r + 1) * ∑ k ∈ range (r + 2), total [] K (n + k) := by
  simpa using total_le (l := 𝐱) (K := K) (a := a) (c := ∑ k ∈ range (r + 2), total [] K (n + k)) fun b p q => by
    obtain ⟨k, rfl⟩ := Int.le.dest (show n ≤ b by simp at p; omega)
    exact single_le_sum (f := fun k : ℕ => total [] K (n + k)) (by simp) (mem_range.2 (by omega))

theorem total_koszul (y) (K : GradedComplex (spaceDeg r) R) (e : n + 1 = a) : total [] K a ≤ total [] K n + total [] (koszul y K) a ∧
    total [] (koszul y K) a ≤ total [] K a + total [] K n ∧ total [] K n ≤ total [] (koszul y K) a + total [] K a := by
  simpa only [Diagonal.PartialClassEmbedding.total, kl, gradedHomologyLength_twist, ← e, add_sub_cancel_right] using total_ext (Serre.isTri_cone (twistMulComplexHom y K)).isExt [] a

theorem total_first (h : ∀ b, a < b → b ≤ a + l.length → total [] K b ≤ c) : total [] K a + c ≤ total l K (a + l.length) + 2 ^ l.length * c := by
  induction l generalizing K a c with
  | nil => simp
  | cons y l ih =>
    rw [List.length_cons] at h ⊢
    grw [(total_koszul y K rfl).2.2, h (a + 1) (by omega) (by omega), add_assoc,
      ih fun b _ _ => (total_koszul y K (sub_add_cancel b 1)).2.1.trans (add_le_add (h _ (by omega) (by omega)) (h _ (by omega) (by omega)))]
    exact add_le_add (congrArg _ (by omega)).le (le_of_eq (by ring))

theorem total_last (h : ∀ b, a - l.length ≤ b → b < a → total [] K b ≤ c) : total [] K a + c ≤ total l K a + 2 ^ l.length * c := by
  induction l generalizing K c with
  | nil => simp
  | cons y l ih =>
    rw [List.length_cons] at h ⊢
    grw [(total_koszul y K (sub_add_cancel a 1)).1, h (a - 1) (by omega) (by omega), add_comm c, add_assoc,
      ih fun b _ _ => (total_koszul y K (sub_add_cancel b 1)).2.1.trans (add_le_add (h _ (by omega) (by omega)) (h _ (by omega) (by omega)))]
    exact add_le_add le_rfl (le_of_eq (by ring))

theorem rowLength_le_of_forall_eq_zero (z : ∀ b, ∀ k > j, rl K b k = 0) : rl K a j ≤ kl l K a j + l.length * rl K (a - 1) j := by
  induction l generalizing K with
  | nil => simp [kl]
  | cons y l ih =>
    grw [(gradedHomologyLength_koszul_le y K a j).1, ih (K := koszul y K) fun b k p => by simpa [z _ k p, z _ (k + 1) (by omega)] using (gradedHomologyLength_koszul_le y K b k).2,
      (gradedHomologyLength_koszul_le y K (a - 1) j).2, z _ (j + 1) (by omega), kl]
    exact le_of_eq (by simp; ring)

theorem rl_le_kl_add_of_vanishing_below (z : ∀ b, ∀ k < j, rl K b k = 0) : rl K a j ≤ kl l K (a + l.length) (j - l.length) + l.length * rl K (a + 1) j := by
  induction l generalizing K a j with
  | nil => simp [kl]
  | cons y l ih =>
    have : rl K a j ≤ rl (koszul y K) (a + 1) (j - 1) + rl K (a + 1) j := by simpa [kl, gradedHomologyLength_twist] using (tri_cone (twistMulComplexHom y K)).le_left [] (a + 1) j
    grw [this, ih (K := koszul y K) fun b k p => by simpa [z _ k (by omega), z _ (k + 1) (by omega)] using (gradedHomologyLength_koszul_le y K b k).2,
      (gradedHomologyLength_koszul_le y K (a + 1 + 1) _).2, z _ (j - 1) (by omega), kl]
    exact le_of_eq (by simp; ring_nf)

theorem kl_twist : kl l ((twistComplex _ R n).obj K) a j = kl l K (a + n) j := by
  induction l generalizing K with
  | nil => exact gradedHomologyLength_eq_elength_part.trans (gradedHomologyLength_eq_elength_part (K := K) (a := a + n)).symm
  | cons y l ih =>
    rw [kl, kl]
    refine .trans (congrFun₂ (kl_iso (.symm (CochainComplex.mappingCone.mapHomologicalComplexIso (twistMulComplexHom y K) (GrMod.twistF _ (ModuleCat.{0} R) n) ≪≫ coneIso (f' := twistMulComplexHom y ((twistComplex _ R n).obj K))
      (Hom.isoOfComponents (fun j => Axes.Hom.isoMk' (fun b => castIso (K.X j) (add_right_comm b n (-1))) fun a b _ _ => ?_) fun _ _ _ => GrMod.hom_ext fun _ => ?_) (.refl _)
      (hom_ext _ _ fun j => GrMod.hom_ext fun a => ?_)))) a j) (ih (K := koszul y K))
    · exact Axes.Hom.cast_comm (K.X j) (add_right_comm a n (-1)) (add_right_comm b n (-1)) rfl rfl rfl
    · exact (K.d _ _).comm ..
    · exact ((K.X j).act_comp (by simpa [add_right_comm a] using SetLike.one_mem_graded (spaceDeg r)) _ _).trans (congrArg _ (mul_one _)) |>.symm

theorem kl_sum {𝓜 : Type*} [Category 𝓜] [Abelian 𝓜] (F : 𝓜 ⥤ GradedComplex (spaceDeg r) R) [F.Additive] (M N : 𝓜) :
    kl l (F.obj (M ⊞ N)) a j = kl l (F.obj M) a j + kl l (F.obj N) a j := by
  induction l generalizing F with
  | nil => exact serreQuotientLength_add ((ShortComplex.Splitting.ofHasBinaryBiproduct M N).map (F ⋙ homologyFunctor _ _ j ⋙ GrMod.eval _ _ a ⋙ toQuot R)).shortExact
  | cons y l ih => exact ih (F ⋙ naturalConeFunctor (twistMulHom y))

theorem exists_parts (f : M ⟶ N) : ∃ K I C, IsExt (𝐃 (one.obj K)) (𝐃 (one.obj M)) (𝐃 (one.obj I)) ∧ IsExt (𝐃 (one.obj I)) (𝐃 (one.obj N)) (𝐃 (one.obj C)) ∧
    ∀ a, erank (f.app a) = elen (I.obj a) ∧ elen (M.obj a) = elen (K.obj a) + elen (I.obj a) ∧ elen (N.obj a) = elen (I.obj a) + elen (C.obj a) :=
  have u := shortExact_kernel (factorThruImage f); have v := shortExact_cokernel (image.ι f)
  ⟨_, _, _, ext_one u, ext_one v, fun a => ⟨(serreQuotientRank_map _).symm.trans (serreQuotientRank_eq ((toQuot R).map ((factorThruImage f).app a)) ((toQuot R).map ((image.ι f).app a))
    (by rw [← Functor.map_comp, ← GrMod.comp_app, image.fac])), serreQuotientLength_add ((u.map_of_exact (GrMod.eval _ _ a)).map_of_exact (toQuot R)),
    serreQuotientLength_add ((v.map_of_exact (GrMod.eval _ _ a)).map_of_exact (toQuot R))⟩⟩

theorem tot_near (f : M ⟶ N) {x : ℤ → ℝ≥0∞} (fin : ∀ b, erank (f.app b) ≠ ∞) (l : ∀ b, elen (M.obj b) + elen (N.obj b) ≤ 2 * erank (f.app b) + x b) (e : n + (r + 1) = a) :
    tot M a ≤ tot N a + 2 ^ (r + 1) * ∑ k ∈ range (r + 2), x (n + k) ∧ tot N a ≤ tot M a + 2 ^ (r + 1) * ∑ k ∈ range (r + 2), x (n + k) := by
  obtain ⟨K, I, C, u, v, h⟩ := exists_parts f
  have : tot K a + tot C a ≤ 2 ^ (r + 1) * ∑ k ∈ range (r + 2), x (n + k) := by
    unfold tot; grw [total_sum (K := one.obj K) e, total_sum (K := one.obj C) e, ← mul_add, ← sum_add_distrib]
    gcongr with k
    refine ENNReal.le_of_add_le_add_left (by have := fin (n + k); finiteness) (le_trans (le_of_eq ?_) (l _))
    rw [total_one, total_one, (h _).1, (h _).2.1, (h _).2.2]; ring
  obtain ⟨⟨u₁, u₂, -⟩, v₁, -, v₃⟩ := And.intro (total_ext u 𝐱 a) (total_ext v 𝐱 a)
  unfold tot at *
  exact ⟨by grw [← this, u₁, v₃]; exact le_of_eq (by ring), by grw [← this, v₁, u₂]; exact le_of_eq (by ring)⟩

theorem kl_congr (f : M ⟶ N) (fin : ∀ b, elen (N.obj b) ≠ ∞) (le : ∀ b, elen (M.obj b) ≤ elen (N.obj b) ∧ elen (N.obj b) ≤ erank (f.app b)) :
    kl l (one.obj M) a j = kl l (one.obj N) a j := by
  obtain ⟨K, I, C, u, v, h⟩ := exists_parts f
  have z {K : GrMod (spaceDeg r) (ModuleCat.{0} R)} (k : ∀ b, elen (I.obj b) + elen (K.obj b) ≤ elen (N.obj b)) j : kl l (one.obj K) a j = 0 :=
    Infinity.True.Inverse.Down.kl_eq_zero fun b _ _ _ _ _ => by
      simp [rl_one_obj_eq_ite, le_zero_iff.1 (ENNReal.le_of_add_le_add_left (ne_top_of_le_ne_top (fin b) (le_self_add.trans (k b)))
        ((k b).trans ((le b).2.trans_eq ((h b).1.trans (add_zero _).symm))))]
  have k := z fun b => (add_comm ..).trans_le ((h b).2.1.ge.trans (le b).1); have c := z fun b => (h b).2.2.ge
  have := (kl_ext v l a (j - 1)).2.2; rw [sub_add_cancel] at this
  exact le_antisymm (by grw [(kl_ext u ..).1, this]; simp [k, c]) (by grw [(kl_ext v ..).1, (kl_ext u ..).2.1]; simp [k, c])

theorem erank_app_succ_le (f : M ⟶ N) : erank (f.app (r + 1)) ≤ (r + 1) * erank (f.app r) + tot M (r + 1) := by
  obtain ⟨K, I, _, u, -, h⟩ := exists_parts f
  have := rowLength_le_of_forall_eq_zero (K := one.obj I) (l := 𝐱) (a := r + 1) (j := 0) fun _ _ p => by simp [rl_one_obj_eq_ite, p.ne']
  grw [(kl_ext u ..).2.1, kl_one (M := K) (by omega), Diagonal.PartialClassEmbedding.le_total, add_sub_cancel_right] at this
  simpa [rl_one_obj_eq_ite, (h _).1, add_comm] using this

theorem erank_earlier (f : N ⟶ M) : erank (f.app 0) ≤ (r + 1) * erank (f.app 1) + kl 𝐱 (one.obj M) (r + 1) (-(r + 1)) := by
  obtain ⟨_, I, C, -, v, h⟩ := exists_parts f
  have := rl_le_kl_add_of_vanishing_below (K := one.obj I) (l := 𝐱) (a := 0) (j := 0) fun _ _ p => by simp [rl_one_obj_eq_ite, p.ne]
  grw [← sub_add_cancel (0 - _ : ℤ) 1, (kl_ext v ..).2.2, kl_one (M := C) (.inr (by simp))] at this
  simpa [rl_one_obj_eq_ite, (h _).1, add_comm] using this

theorem exists_halves (K : GradedComplex (spaceDeg r) R) : ∃ T P N, IsExt (𝐃 T) (𝐃 K) (𝐃 P) ∧ IsExt (𝐃 T) (𝐃 (one.obj (K.homology 0))) (𝐃 N) ∧
    (∀ a, ∀ j > 0, rl T a j = 0) ∧ (∀ a, rl P a = (Set.Ioi 0).indicator (rl K a)) ∧ ∀ a, total [] N a ≤ ∑' j : Set.Iio (0 : ℤ), rl K a j := by
  let ι := K.ιTruncLE 0
  have z : ι.f 0 ≫ K.d 0 1 = 0 := by rw [ι.comm, ((K.truncLE 0).isZero_of_isStrictlyLE 0 1 one_pos).eq_of_src (ι.f 1) 0, comp_zero]
  let w : K.truncLE 0 ⟶ one.obj (K.homology 0) := mkHomToSingle (K.liftCycles (ι.f 0) 1 (by simp) z ≫ K.homologyπ 0) fun j _ => by
    rw [comp_liftCycles_assoc]; exact K.liftCycles_homologyπ_eq_zero_of_boundary _ _ _ (ι.f j) (ι.comm ..).symm
  have iso j (l : j ≤ 0) : IsIso (homologyMap ι j) := (quasiIsoAt_iff_isIso_homologyMap ..).1 (K.quasiIsoAt_ιTruncLE 0 j l)
  have e : homologyMap w 0 ≫ (singleObjHomologySelfIso ..).hom = homologyMap ι 0 := (cancel_epi (homologyπ ..)).1 <| by
    have : (K.truncLE 0).iCycles 0 ≫ K.liftCycles (ι.f 0) 1 (by simp) z = cyclesMap ι 0 := (cancel_mono (K.iCycles 0)).1 (by simp)
    simp [w, singleObjCyclesSelfIso_hom, mkHomToSingle_f, reassoc_of% this]
  have := iso 0 le_rfl; have i : IsIso (homologyMap w 0) := .of_isIso_fac_right e
  have top j l := (K.truncLE 0).isZero_of_isLE 0 j l
  have none a j l : rl (K.truncLE 0) a j = 0 := elength_zero (GrMod.isZero_iff.1 (top j l) a)
  have zero {K L : GradedComplex (spaceDeg r) R} (f : K ⟶ L) a j (_ : Epi (homologyMap f j)) (_ : Mono (homologyMap f (j + 1))) : rl (mappingCone f) a j = 0 := by
    obtain ⟨_, _, u, _, w, -, e, -⟩ := cone_exact f j
    exact elength_zero (GrMod.isZero_iff.1 (e.isZero_X₂ (zero_of_epi_comp _ u) (zero_of_comp_mono _ w)) a)
  refine ⟨_, _, _, (Serre.isTri_cone ι).isExt, (Serre.isTri_cone w).isExt, none, fun a => funext fun j => ?_, fun a => ?_⟩
  · obtain l | l := le_or_gt j 0
    · refine (zero ι a j (have := iso j l; inferInstance) ?_).trans (by simp [l])
      obtain l | l := le_or_gt (j + 1) 0; exacts [have := iso _ l; inferInstance, (top _ l).mono _]
    simpa [kl, none a j l, none a (j + 1) (by omega), l, le_antisymm_iff, and_comm] using ((tri_cone ι).le [] a j).imp_right And.left
  rw [_root_.tsum_subtype, ← (Equiv.addRight 1).tsum_eq]
  refine ENNReal.tsum_le_tsum fun j => ?_
  obtain rfl | p := eq_or_ne j 0
  · exact (zero w a 0 inferInstance ((top _ one_pos).mono _)).trans_le zero_le
  obtain rfl | q := eq_or_ne j (-1)
  · exact (zero w a (-1) ((isZero_single_obj_homology _ _ _ _ p).epi _) (IsIso.mono_of_iso (homologyMap w 0))).trans_le zero_le
  refine ((tri_cone w).le [] a j).2.1.trans ?_
  obtain l | l : j + 1 < 0 ∨ 0 < j + 1 := by omega
  · have := iso _ l.le; simpa [kl, rl_one_obj_eq_ite, p, l] using! objectLength_le_of_mono ((homologyMap ι (j + 1)).app a)
  · simp [kl, rl_one_obj_eq_ite, p, none a _ l]

theorem tot_homology (s : ∀ a, (space r).Saturated K a) (e : n + (r + 1) = a) :
    tot (K.homology 0) a ≤ 2 ^ (r + 1) * ∑ k ∈ range (r + 2), (∑' j : Set.Iio (0 : ℤ), rl K (n + k) j + ∑' j : Set.Ioi (0 : ℤ), rl K (n + k) j) := by
  obtain ⟨T, P, N, u, v, -, p, q⟩ := exists_halves K
  grw [tot, (total_ext v _ a).1, (total_ext u _ a).2.2, show total 𝐱 K a = 0 by simp [Diagonal.PartialClassEmbedding.total, kl_saturated (plain r) s], total_sum (K := P) e, total_sum (K := N) e, add_zero,
    add_comm, ← mul_add, ← sum_add_distrib]
  gcongr; exacts [q _, by rw [_root_.tsum_subtype, ← p]; rfl]

theorem total_neg (q : ∀ a, total [] L a ≤ ∑' j : Set.Iio (0 : ℤ), rl K a j) (neg : ∀ k < r + 2, ∀ j < 0, rl K (n + (k : ℕ)) j = 0) (e : n + (r + 1) = a) : total 𝐱 L a = 0 :=
  le_zero_iff.1 ((total_sum e).trans_eq (mul_eq_zero_of_right _ (sum_eq_zero fun k m =>
    le_zero_iff.1 ((q _).trans_eq (ENNReal.tsum_eq_zero.2 fun j => neg k (mem_range.1 m) j j.2)))))

theorem socle_homology (s : ∀ a, (space r).Saturated K a) (neg : ∀ k < r + 2, ∀ j < 0, rl K (k : ℕ) j = 0) : kl 𝐱 (one.obj (K.homology 0)) (r + 1) (-(r + 1)) = 0 := by
  obtain ⟨T, P, N, u, v, -, p, q⟩ := exists_halves K
  have := (kl_ext u 𝐱 (r + 1) (-(r + 1) - 1)).2.2; rw [sub_add_cancel] at this
  grw [← le_zero_iff, (kl_ext v ..).1, this, Diagonal.PartialClassEmbedding.le_total (K := N), total_neg q (by simpa) (zero_add _), kl_saturated (plain r) s,
    Infinity.True.Inverse.Down.kl_eq_zero fun b k _ _ _ l => by rw [p, Set.indicator_of_notMem]; simp at l ⊢; omega]
  simp

theorem exists_resolved (L : GradedComplex (spaceDeg r) R) (k : ℕ) :
    ∃ K T, IsExt (𝐃 K) (𝐃 L) (𝐃 T) ∧ (∀ a > (k : ℤ), ∀ j, kl 𝐱 K a j = 0) ∧ ∀ a ≤ k, ∀ j, rl T (a : ℕ) j = 0 := by
  have step {T F T' : GradedComplex (spaceDeg r) R} : Infinity.True.Inverse.Down.Tri F T T' → IsExt (𝐃 F) (𝐃 T) (𝐃 T')
    | ⟨f, ⟨e⟩⟩ => (Serre.isTri_cone f).isExt.of_iso (.refl _) (.refl _) (Functor.mapIso _ e.symm)
  induction k with
  | zero =>
    obtain ⟨F, T, t, x, -, z⟩ := Infinity.True.Inverse.Down.exists_free 0 L
    exact ⟨F, T, step t, fun a l => z a (by omega), by simpa⟩
  | succ k ih =>
    obtain ⟨K, T, e, u, v⟩ := ih
    obtain ⟨F, T', t, x, y, z⟩ := Infinity.True.Inverse.Down.exists_free (k + 1 : ℕ) T
    obtain ⟨W, p, q⟩ := e.assoc' (step t)
    have i := (DerivedCategory.Q.objObjPreimageIso W).symm
    refine ⟨_, T', q.iso₁ i, fun a l j => by simpa [u a (by omega), z a (by omega)] using (kl_ext (p.iso₂ i) 𝐱 a j).1, fun a l j => ?_⟩
    obtain rfl | l := l.eq_or_lt
    exacts [x j, by simpa [kl, y a (by omega), v a (by omega)] using (t.le [] a j).2.1]

theorem exists_beilinson {b : ℕ} (s : ∀ a, (space r).Saturated L a) (fin : ∀ a, rl L a 0 ≠ ∞) (neg : ∀ k ≤ b + r, ∀ j < 0, rl L (k : ℕ) j = 0)
    (reg : ∀ k < b, tot (L.homology 0) (r + 1 + (k : ℕ)) ≤ c) : ∃ (K : (space r).Mod R) (W : _), IsExt K.obj (((space r).Q R).obj L) W ∧ ∀ n ≤ b,
      ∑' j : Set.Ioi (0 : ℤ), K.obj.hl n j ≤ (2 ^ (r + 1) + 1) ^ b * c ∧ ∑' j : Set.Iio (0 : ℤ), W.hl n (j + 1) ≤ (2 ^ (r + 1) + 1) ^ b * c := by
  obtain ⟨T, P, N, u, v, top, p, q⟩ := exists_halves L
  obtain ⟨K, E, t, ends, first⟩ := exists_resolved T r
  have small (m : ℕ) : ∀ n ≤ m, n ≤ b → total [] E (n : ℕ) ≤ (2 ^ (r + 1) + 1) ^ m * c := by
    induction m with
    | zero => exact fun n l _ => (ENNReal.tsum_eq_zero.2 (first n (by omega))).trans_le zero_le
    | succ m ih =>
      intro n l k
      obtain z | z := le_or_gt n r
      · exact (ENNReal.tsum_eq_zero.2 (first n z)).trans_le zero_le
      obtain ⟨n, rfl⟩ : ∃ k, n = r + 1 + k := Nat.exists_eq_add_of_le z
      refine (le_self_add.trans (total_last (l := 𝐱) (c := (2 ^ (r + 1) + 1) ^ m * c) fun a x y => ?_)).trans ?_
      · simp at x; lift a to ℕ using (by omega); exact ih a (by omega) (by omega)
      grw [(total_ext t ..).2.1, (total_ext v ..).2.2, show total 𝐱 K _ = 0 from ENNReal.tsum_eq_zero.2 (ends _ (by omega)),
        total_neg (n := n) q (fun k _ => neg (n + k) (by omega)) (by omega), show total 𝐱 _ (r + 1 + n : ℕ) ≤ c from reg n (by omega)]
      rw [zero_add, add_zero, pow_succ' _ m, add_one_mul, add_mul, mul_assoc, add_comm]
      exact add_le_add (by simp) (le_mul_of_one_le_left' (one_le_pow₀ le_add_self))
  obtain ⟨V, x, y⟩ := t.assoc u
  have i := (DerivedCategory.Q.objObjPreimageIso V).symm
  obtain ⟨K', f, e⟩ := Diagonal.PartialClassEmbedding.exists_strict_cone (x.iso₃ i)
  have h₁ (n : ℕ) j : (((space r).Q R).obj K').hl n j ≤ rl E n (j - 1) + rl T n j := by
    rw [show (((space r).Q R).obj K').hl n j = _ from Infinity.True.Inverse.Down.cohomologyLength_eq_gradedHomologyLength_of_koszul (plain r) (K := K') (a := n) (j := j) fun _ l _ _ => by rw [(e _).1, ends _ (by omega)]]
    exact (congrFun₂ (e []).1 ..).trans_le (by simpa [kl] using (kl_ext t [] n (j - 1)).2.2)
  have h₂ (n : ℕ) j (l : j ≤ 0) : (((space r).Q R).obj (mappingCone f)).hl n j ≤ rl E n j :=
    (Infinity.True.Inverse.Down.cohomologyLength_eq_gradedHomologyLength_of_koszul (plain r) fun _ l _ _ => ((tri_cone f).kl_cone fun _ => by rw [(e _).1, ends _ (by omega)]).trans (kl_saturated (plain r) s)).trans_le
      ((congrFun₂ (e []).2 ..).trans_le (by simpa [kl, p, l] using (kl_ext (y.iso₂ i) [] n j).1))
  refine ⟨⟨_, Grand.GradedComplexes.isFin_of_homologyLength_lt_top fun n l => ?_⟩, _, ((space r).isTri_cone f).isExt, fun n l => ⟨le_trans ?_ (small b n l l), le_trans ?_ (small b n l l)⟩⟩
  · have le j : (((space r).Q R).obj K').hl n j ≤ if j = 0 then rl L n 0 else 0 := by
      grw [h₁, first n (by omega), zero_add]
      obtain k | k := lt_or_ge 0 j
      · simp [top _ _ k]
      refine le_trans (b := rl L n j) (by simpa [kl, p, show j ≤ 1 by omega] using (kl_ext u [] n (j - 1)).2.2) ?_
      obtain rfl | k := k.eq_or_lt; exacts [by simp, by simp [neg n (by omega) j k]]
    have : (((space r).Q R).obj K').hl (n • (space r).h) = fun j => if j = 0 then (((space r).Q R).obj K').hl n 0 else 0 := funext fun j => by
      rw [show n • (space r).h = n from nsmul_one n]; split_ifs with k; exacts [by rw [k], by simpa [k] using le j]
    rw [this, finiteSupportSum, ite_eq_left ⟨0, by simp +contextual⟩]; simpa using (le 0).trans_lt (fin n).lt_top
  · exact (ENNReal.tsum_le_tsum fun j : Set.Ioi (0 : ℤ) => (h₁ n j).trans_eq (by rw [top _ _ j.2, add_zero]; rfl)).trans
      (ENNReal.tsum_comp_le_tsum_of_injective (sub_left_injective (b := 1) |>.comp Subtype.val_injective) (rl E n))
  · exact (ENNReal.tsum_le_tsum fun j : Set.Iio (0 : ℤ) => h₂ n _ j.2).trans (ENNReal.tsum_comp_le_tsum_of_injective ((add_left_injective 1).comp Subtype.val_injective) (rl E n))

theorem pos_le_tot (s : ∀ a, (space r).Saturated K a) (neg : ∀ k < r + 2, ∀ j < 0, rl K (k : ℕ) j = 0) (pos : ∀ k ∈ Icc 1 (r + 1), ∑' j : Set.Ioi (0 : ℤ), rl K (k : ℕ) j ≤ c) :
    ∑' j : Set.Ioi (0 : ℤ), rl K 0 j ≤ tot (K.homology 0) (r + 1) + 2 ^ (r + 1) * c := by
  obtain ⟨T, P, N, u, v, -, p, q⟩ := exists_halves K
  have e a : total [] P a = ∑' j : Set.Ioi (0 : ℤ), rl K a j := by rw [_root_.tsum_subtype, ← p]; rfl
  have := le_self_add.trans <| total_first (K := P) (l := 𝐱) (a := 0) (c := c) fun b u v => by
    lift b to ℕ using u.le; exact (e _).trans_le (pos b (mem_Icc.2 (by simp at v; omega)))
  rw [Infinity.True.Inverse.Down.length_all, zero_add, Nat.cast_succ, e] at this
  grw [this, (total_ext u ..).2.1, (total_ext v ..).2.2, show total 𝐱 K (r + 1) = 0 by simp [Diagonal.PartialClassEmbedding.total, kl_saturated (plain r) s], total_neg q (by simpa) (zero_add _)]
  simp

end FormsAsCovers.Summit.Robustness.Ranks
