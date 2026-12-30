import Gln.Reciprocity.FontaineMazur.GrowingRank.Colength
import Gln.Reciprocity.FontaineMazur.Model.DiagonalMatrices

noncomputable section

open NumberField IsDedekindDomain MetricLattice Finset ValuedModule PlaceModule Matrix

namespace FontaineMazurTheory.Format

variable {F ι J : Type} [Field F] [NumberField F] [Fintype ι] [Fintype J] [Nonempty J]

theorem exists_projector (U : Submodule F (ι → F)) :
    ∃ π : Matrix ι ι (𝓞 F), (∀ x, π *ᵥ x ∈ points U) ∧ ∀ x ∈ U, π.mapAlgebraMap F *ᵥ x = x := by
  classical
  have : Module.IsTorsionFree (𝓞 F) ((ι → 𝓞 F) ⧸ points U) := .of_smul_eq_zero fun a =>
    (Submodule.mkQ_surjective _).forall.2 fun x h => or_iff_not_imp_left.2 fun ne => by
      rw [← _root_.map_smul] at h
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_points] at h ⊢
      exact (U.smul_mem_iff (RingOfIntegers.coe_ne_zero_iff.2 ne)).1 h
  have := Module.finitePresentation_of_finite (𝓞 F) ((ι → 𝓞 F) ⧸ points U)
  have : Module.Projective (𝓞 F) ((ι → 𝓞 F) ⧸ points U) := Module.Flat.projective_of_finitePresentation
  obtain ⟨s, hs⟩ := (points U).mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
  refine ⟨(.id - s ∘ₗ (points U).mkQ).toMatrix', fun x => ?_, fun x hx => ?_⟩
  · rw [LinearMap.toMatrix'_mulVec]
    exact (Submodule.Quotient.eq _).1 congr($hs ((points U).mkQ x)).symm
  obtain ⟨a, ha⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors (𝓞 F)) x
  choose y hy using ha
  replace hy : algebraMap (𝓞 F) F ∘ y = (a.1 : F) • x := funext hy
  refine smul_right_injective _ (RingOfIntegers.coe_ne_zero_iff.2 (nonZeroDivisors.coe_ne_zero a)) ?_
  have zero := (Submodule.Quotient.mk_eq_zero _).2 (mem_points.2 (hy ▸ U.smul_mem _ hx))
  simp only [← mulVec_smul]
  rw [← hy]
  exact funext fun i => (RingHom.map_mulVec ..).symm.trans (by rw [LinearMap.toMatrix'_mulVec]; simp [zero])

variable (X : AdelicModel F) (𝔭 : HeightOneSpectrum (𝓞 F))

local notation "𝐏" => LocalLattices.place (AdelicModel.lattices X 𝔭)
local notation "Ō" => 𝓞 (AlgebraicClosure F)

theorem exists_uniformiser (n : ℕ) :
    ∃ a ∈ 𝔭.asIdeal, -1 ≤ val (((𝐏).ball 0 Unit).mapSup (algebraMap _ Ō a • 1) ((𝐏).ball (n + 1 : ℕ) Unit)) := by
  obtain ⟨a, mem, one⟩ : ∃ a ∈ 𝔭.asIdeal, 𝔭.ord (a : F) = 1 := by
    obtain ⟨a, h, h'⟩ := Ideal.exists_mem_pow_notMem_pow_succ 𝔭.asIdeal 𝔭.ne_bot 𝔭.isPrime.ne_top 1
    refine ⟨a, by simpa using h, ?_⟩
    have ne : a ≠ 0 := by rintro rfl; simp at h'
    rw [mem_pow_iff_le_ord ne] at h h'
    omega
  have a0 : a ≠ 0 := by rintro rfl; simp at one
  obtain ⟨m, m0, b, eq⟩ : ∃ m : ℕ, m ≠ 0 ∧ a ∣ m :=
    ⟨_, by simpa [Ideal.absNorm_eq_zero_iff, -Ideal.absNorm_span_singleton], Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _)⟩
  obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le (Int.cast_nonneg_iff.1 (IsValuedBy.nonneg 𝐏 b))
  have ord : 𝔭.ord (m : F) = (1 + e : ℕ) := by
    have eq : (m : F) = a * b := by simpa using congrArg (algebraMap _ F) eq
    have ne := mul_ne_zero_iff.1 (eq ▸ Nat.cast_ne_zero.2 m0)
    rw [eq, 𝔭.ord_mul ne.1 ne.2, one, he]; simp
  have ker : ((𝐏).ball 0 Unit).infComap (algebraMap _ Ō a • 1) ((𝐏).ball (n + 1 : ℕ) Unit) ≤ (𝐏).ball n Unit := by
    refine Sub.le_def.2 fun x hx => ?_
    obtain ⟨h0, h1⟩ := Sub.mem_infComap.1 hx
    have := Sub.mem_hom.1 (smul_mem_ball_hom (P := 𝐏) b (1 : Matrix Unit Unit Ō) _) _ h1
    rw [Sub.mem_iff_toSubmodule] at h0 this ⊢
    refine (Model.Volume.nsmul_mem_ball_iff X m0 ord n h0).1 ?_
    rw [← Nat.cast_smul_eq_nsmul Ō, ← map_natCast (algebraMap (𝓞 F) Ō), eq, mul_comm, _root_.map_mul, mul_smul]
    simpa [onTuples_apply, he, add_assoc, -Sub.mem_toSubmodule, -algebraMap_smul] using this
  have h1 := val_mapSup_add_val_infComap ((𝐏).ball 0 Unit) (algebraMap _ Ō a • 1) ((𝐏).ball (n + 1 : ℕ) Unit)
  have h2 := val_mono ker
  simp only [val_ball, Fintype.card_unit, Nat.cast_one] at h1 h2
  exact ⟨a, mem, by linarith [Nat.cast_succ (R := ℝ) n]⟩

def column : (ι → 𝓞 F) →ₗ[𝓞 F] Matrix ι Unit Ō where
  toFun v := .of fun i _ => algebraMap _ _ (v i)
  map_add' _ _ := by ext : 1; simp
  map_smul' _ _ := by ext : 1; simp [Algebra.smul_def]

variable {X 𝔭}

def vectors (A : (𝐏).Sub ι) : Submodule (𝓞 F) (ι → 𝓞 F) :=
  ((((𝐏).ball 0 Unit).hom A).restrictScalars (𝓞 F)).comap column

variable {A B : (X.lattices 𝔭).Sub ι} {n : ℕ} {L L' : Submodule (𝓞 F) (ι → 𝓞 F)}

theorem mem_vectors {v} : v ∈ vectors A ↔ column v ∈ ((𝐏).ball 0 Unit).hom A := .rfl

theorem above_vectors (le : (𝐏).ball n ι ≤ A) : Above 𝔭 n (vectors A) := Submodule.smul_le.2 fun a ha v _ => by
  obtain rfl | ne := eq_or_ne a 0
  · simp
  rw [mem_vectors, _root_.map_smul, ← algebraMap_smul Ō]
  refine Sub.hom_mono le_rfl ((ball_antitone ?_).trans le) (smul_mem_ball_hom a _ 0)
  rw [zero_add]
  exact_mod_cast (mem_pow_iff_le_ord ne).1 ha

theorem mem_hom_of_vectors {t : Matrix ι ι (𝓞 F)} (h : ∀ x, t *ᵥ x ∈ vectors A) : t.mapAlgebraMap Ō ∈ ((𝐏).ball 0 ι).hom A := by
  classical
  convert Submodule.sum_mem _ (t := univ) fun j _ =>
    Sub.mul_mem_hom (mem_vectors.1 (h (Pi.single j 1))) (mem_ball_hom_ball (.of fun _ i => if j = i then 1 else 0) 0)
  ext : 1
  simp [column, Matrix.sum_apply, mul_apply]

def Spans (n : ℕ) (L : Submodule (𝓞 F) (ι → 𝓞 F)) (A : (𝐏).Sub ι) : Prop :=
  ∀ B, A ≤ B ↔ (𝐏).ball n ι ≤ B ∧ L ≤ vectors B

theorem Spans.mono (h : Spans n L A) (h' : Spans n L' B) (le : L ≤ L') : A ≤ B :=
  (h B).2 (((h' B).1 le_rfl).imp_right le.trans)

theorem Spans.exists_of_le (h : Spans (n + 1) L A) (above : Above 𝔭 (n + 1) L) (le : L ≤ L') :
    ∃ B : (𝐏).Sub ι, Spans (n + 1) L' B ∧ val B + colength L' ≤ val A + colength L := by
  induction L using WellFoundedGT.induction generalizing A with | _ L ih => ?_
  by_cases ge : L' ≤ L
  · exact le.antisymm ge ▸ ⟨A, h, le_rfl⟩
  obtain ⟨a, mem, long⟩ := exists_uniformiser X 𝔭 n
  obtain ⟨v, hv, new, old⟩ : ∃ v ∈ L', v ∉ L ∧ a • v ∈ L := by
    obtain ⟨v, hv, new⟩ := SetLike.not_le_iff_exists.1 ge
    obtain ⟨k, h, h'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := (a ^ · • v ∈ L)) (by simpa)
      ⟨_, above (Submodule.smul_mem_smul (Ideal.pow_mem_pow mem _) trivial)⟩
    exact ⟨_, L'.smul_mem _ hv, h, by rwa [smul_smul, ← pow_succ']⟩
  have lt := Submodule.lt_sup_iff_notMem.2 new
  obtain ⟨B, hB, le⟩ := ih _ lt (A := ((𝐏).ball 0 Unit).mapSup (column v) A) (fun B => by
    rw [Sub.mapSup_le_iff, h B, sup_le_iff, Submodule.span_singleton_le_iff_mem, mem_vectors]; tauto)
    (above.trans lt.le) (sup_le le (by simpa))
  obtain ⟨h1, h2⟩ := (h A).1 le_rfl
  have ker := long.trans <| val_mono (show _ ≤ ((𝐏).ball 0 Unit).infComap (column v) A from Sub.le_infComap_iff.2
    ⟨Sub.mapSup_le_iff.2 ⟨mem_ball_hom_ball _ _, ball_antitone (by positivity)⟩,
      Sub.mem_mapSup_hom.2 ⟨by simpa [mem_vectors] using h2 old, Sub.hom_mono le_rfl h1 (mem_ball_hom_ball _ _)⟩⟩)
  have h3 := val_mapSup_add_val_infComap ((𝐏).ball 0 Unit) (column v) A
  have h4 := (Nat.cast_le (α := ℝ)).2 (above.colength_lt lt)
  rw [val_ball] at h3
  rw [Nat.cast_succ] at h4
  exact ⟨B, hB, by linarith⟩

variable (X) in
theorem exists_spans (above : Above 𝔭 (n + 1) L) : ∃ A : (𝐏).Sub ι, Spans (n + 1) L A ∧ val A = -colength L := by
  classical
  obtain ⟨A, hA, le⟩ := Spans.exists_of_le (A := (𝐏).ball (n + 1 : ℕ) ι)
    (fun B => (and_iff_left_of_imp above_vectors).symm) le_rfl above
  obtain ⟨B, hB, ge⟩ := hA.exists_of_le above le_top
  have top := val_mono <| Sub.one_mem_hom_iff_le.1 <| show 1 ∈ ((𝐏).ball 0 ι).hom B by
    simpa using mem_hom_of_vectors (t := 1) fun _ => ((hB B).1 le_rfl).2 trivial
  simp only [val_ball, colength_pow, colength_top, Nat.cast_mul, Nat.cast_zero] at le ge top
  exact ⟨A, hA, by linarith⟩

theorem Spans.val_eq (h : Spans (n + 1) L A) (above : Above 𝔭 (n + 1) L) : val A = -colength L :=
  let ⟨_, hB, eq⟩ := exists_spans X above
  (h.mono hB le_rfl).antisymm (hB.mono h le_rfl) ▸ eq

theorem Spans.inf (h : Spans (n + 1) L A) (h' : Spans (n + 1) L' B) (above : Above 𝔭 (n + 1) L) (above' : Above 𝔭 (n + 1) L') :
    Spans (n + 1) (L ⊓ L') (A ⊓ B) := by
  obtain ⟨C, hC, eq⟩ := exists_spans X (le_inf above above')
  have sup := Spans.val_eq (A := A ⊔ B) (L := L ⊔ L') (fun C => by rw [sup_le_iff, sup_le_iff, h C, h' C]; tauto)
    (above.trans le_sup_left)
  have := congrArg (Nat.cast (R := ℝ)) (above.colength_sup_add_inf above')
  push_cast at this
  rwa [← eq_of_le_of_val_le (le_inf (hC.mono h inf_le_left) (hC.mono h' inf_le_right))
    (by linarith [ValuedLattice.val_sup_add_val_inf A B, h.val_eq above, h'.val_eq above'])]

theorem spans_lattice (U : Submodule F (ι → F)) {m : ℕ} (le : m ≤ n + 1) :
    Spans (n + 1) (reduce 𝔭 m U) ((X.lattices 𝔭).lattice (ordinary X.M U) m) := fun B => by
  classical
  have low : (𝐏).ball m ι ≤ (X.lattices 𝔭).lattice (ordinary X.M U) m := sup_eq_left.1 (IntegralStructure.lattice_sup_ball _ _ le_rfl)
  have top {ι} [Fintype ι] : (X.lattices 𝔭).lattice (⊤ : X.M.Sub ι) m = (𝐏).ball 0 ι :=
    eq_of_le_of_val_le ((IntegralStructure.isRay _ _).mem_Icc m).2 (by simp [IntegralStructure.val_lattice, val_ball, RankModule.dim_top])
  have deeper : (𝐏).ball (n + 1 : ℕ) ι ≤ (𝐏).ball m ι := ball_antitone (Nat.cast_le.2 le)
  refine ⟨fun h => ⟨deeper.trans (low.trans h), sup_le (fun v hv => Sub.hom_mono top.ge h ?_) (above_vectors (low.trans h))⟩,
    fun ⟨h1, h2⟩ => ?_⟩
  · refine IntegralStructure.mem_hom_lattice _ (t := .of fun i _ => v i) ((ordinary_range _).ge.trans (ordinary_mono ?_)) m
    rintro _ ⟨x, rfl⟩
    convert U.smul_mem (x ()) (mem_points.1 hv)
    ext; simp [mulVec, dotProduct, mul_comm]
  obtain ⟨C, hC, eq⟩ := exists_spans X (ι := ι) (Above.mono (𝔭 := 𝔭) le_rfl le)
  obtain rfl : C = (𝐏).ball m ι := eq_of_le_of_val_le ((hC _).2 ⟨deeper, above_vectors le_rfl⟩)
    (by rw [eq, val_ball, colength_pow, Nat.cast_mul])
  obtain ⟨π, into, fixes⟩ := exists_projector U
  have first := Sub.hom_mono ((((X.lattices 𝔭).isLax_lattice m).monotone (le_top (a := ordinary X.M U))).trans top.le) le_rfl
    (mem_hom_of_vectors fun x => h2 (Submodule.mem_sup_left (into x)))
  have second := (X.lattices 𝔭).mem_hom_lattice (t := 1 - π) (S := ordinary X.M U) (T := ordinary X.M ⊥) (by
    rw [Sub.map_le_iff_le_comap, ← ordinary_comap]
    exact ordinary_mono fun x hx => by simp [Matrix.map_sub, sub_mulVec, fixes x hx]) m
  rw [ordinary_bot, IntegralStructure.lattice_bot] at second
  exact Sub.one_mem_hom_iff_le.1 (by
    simpa [Matrix.map_sub] using add_mem first (Sub.hom_mono le_rfl ((hC B).2 ⟨h1, above_reduce.trans h2⟩) second))

theorem val_inf_lattice_ordinary (X : AdelicModel F) (𝔭) (U : J → Submodule F (ι → F)) (n : J → ℕ) :
    val (univ.inf' univ_nonempty fun j => (X.lattices 𝔭).lattice (ordinary X.M (U j)) (n j)) =
      -colength (⨅ j, reduce 𝔭 (n j) (U j)) := by
  have le (j) : n j ≤ univ.sup n + 1 := (le_sup (mem_univ j)).trans (Nat.le_succ _)
  have above (s : Finset J) : Above 𝔭 (univ.sup n + 1) (s.inf fun j => reduce 𝔭 (n j) (U j)) :=
    Finset.le_inf fun j _ => above_reduce.mono (le j)
  rw [← inf_univ_eq_iInf]
  refine Spans.val_eq ?_ (above _)
  suffices ∀ (s : Finset J) (h : s.Nonempty), Spans (univ.sup n + 1) (s.inf fun j => reduce 𝔭 (n j) (U j))
    (s.inf' h fun j => (X.lattices 𝔭).lattice (ordinary X.M (U j)) (n j)) from this _ _
  intro s h
  induction h using Nonempty.cons_induction with
  | singleton j => simpa using spans_lattice (U j) (le j)
  | cons j s _ h ih => rw [inf_cons, inf'_cons h]; exact (spans_lattice _ (le j)).inf ih (above_reduce.mono (le j)) (above s)

end FontaineMazurTheory.Format
