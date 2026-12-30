import Mathlib.LinearAlgebra.Determinant
import Gln.GaussianModel.Ramanujan.Automorphic.Lattice.Level

noncomputable section

namespace RamanujanBound.Lat

open IsLocalRing Module

variable (O : Type) {K κ : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K]
  [Field κ] [Algebra O κ] {n : ℕ}

instance : RingHomSurjective (algebraMap O (ResidueField O)) := ⟨residue_surjective⟩

def ofSub (g : GL (Fin n) K) (U : Submodule κ (Fin n → κ)) : Lat O K n := g • ({
  sub := ((std O K n).scale 1).sub ⊔
    ((U.restrictScalars O).comap ((Algebra.linearMap O κ).compLeft (Fin n))).map ((Algebra.linearMap O K).compLeft (Fin n))
  isLattice := .of_le_of_isLattice_of_fg K le_sup_left (Submodule.IsLattice.fg.sup ((IsNoetherian.noetherian _).map _)) } : Lat O K n)

variable {O} {g : GL (Fin n) K} {U V : Submodule κ (Fin n → κ)} {A : Lat O K n} {x : Fin n → K}

theorem smul_ofSub (h : GL (Fin n) K) : h • ofSub O g U = ofSub O (h * g) U := (mul_smul ..).symm

theorem ofSub_eq_smul : ofSub O g U = g • ofSub O 1 U := by rw [smul_ofSub, mul_one]

theorem mem_std' : x ∈ (std O K n).sub ↔ ∃ y : Fin n → O, algebraMap O K ∘ y = x := by
  simp only [mem_std, RingHom.mem_range, Classical.skolem, funext_iff, Function.comp_apply]

variable [RingHomSurjective (algebraMap O κ)]

theorem residue_eq_zero {a : O} : algebraMap O κ a = 0 ↔ unif O ∣ a := by
  rw [← RingHom.mem_ker, eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective _ (algebraMap O κ).surjective),
    (irreducible_unif O).maximalIdeal_eq, Ideal.mem_span_singleton]

variable (κ) in
theorem mem_scale_std : x ∈ ((std O K n).scale 1).sub ↔ ∃ y : Fin n → O, algebraMap O κ ∘ y = 0 ∧ algebraMap O K ∘ y = x := by
  have ne : algebraMap O K (unif O) ≠ 0 := (unifUnit O K).ne_zero
  have e : (unifUnit O K ^ (-1 : ℤ)).1 = (algebraMap O K (unif O))⁻¹ := by simp [unifUnit]
  simp only [mem_scale, mem_std', e, eq_inv_smul_iff₀ ne]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨unif O • y, funext fun i => residue_eq_zero.2 (dvd_mul_right ..), funext fun i => map_mul ..⟩
  · rintro ⟨y, h, rfl⟩
    choose z hz using fun i => residue_eq_zero.1 (congrFun h i)
    exact ⟨z, funext fun i => (map_mul ..).symm.trans (congrArg _ (hz i).symm)⟩

theorem mem_ofSub_one : x ∈ (ofSub O 1 U).sub ↔ ∃ y : Fin n → O, algebraMap O κ ∘ y ∈ U ∧ algebraMap O K ∘ y = x := by
  rw [ofSub, one_smul]
  dsimp only
  rw [sup_eq_right.2]
  · rfl
  · intro x m
    obtain ⟨y, h, e⟩ := (mem_scale_std κ).1 m
    exact ⟨y, (h ▸ U.zero_mem : algebraMap O κ ∘ y ∈ U), e⟩

theorem mem_ofSub : x ∈ (ofSub O g U).sub ↔ ∃ y : Fin n → O, algebraMap O κ ∘ y ∈ U ∧ g • (algebraMap O K ∘ y) = x := by
  rw [ofSub_eq_smul, mem_smul, mem_ofSub_one]; simp only [eq_inv_smul_iff]

theorem smul_mem_ofSub (y : Fin n → O) : g • (algebraMap O K ∘ y) ∈ (ofSub O g U).sub ↔ algebraMap O κ ∘ y ∈ U := by
  simp [mem_ofSub, (IsFractionRing.injective O K).comp_left.eq_iff]

@[simp] theorem ofSub_le_ofSub : ofSub O g U ≤ ofSub O g V ↔ U ≤ V := by
  refine ⟨fun l u m => ?_, fun l x m => ?_⟩
  · obtain ⟨y, rfl⟩ := (algebraMap O κ).surjective.comp_left u
    exact (smul_mem_ofSub y).1 (l ((smul_mem_ofSub y).2 m))
  · obtain ⟨y, h, rfl⟩ := mem_ofSub.1 m
    exact (smul_mem_ofSub y).2 (l h)

@[simp] theorem ofSub_inj : ofSub O g U = ofSub O g V ↔ U = V := by simp only [le_antisymm_iff, ofSub_le_ofSub]

@[simp] theorem ofSub_lt_ofSub : ofSub O g U < ofSub O g V ↔ U < V := by simp only [lt_iff_le_not_ge, ofSub_le_ofSub]

@[simp] theorem ofSub_top : ofSub O g (⊤ : Submodule κ (Fin n → κ)) = g • std O K n := by
  rw [ofSub_eq_smul]; congr 1; ext; simp [mem_ofSub_one, mem_std']

@[simp] theorem ofSub_bot : ofSub O g (⊥ : Submodule κ (Fin n → κ)) = (g • std O K n).scale 1 := by
  rw [ofSub_eq_smul, ← smul_scale]; congr 1; ext; simp [mem_ofSub_one, mem_scale_std κ]

theorem ofSub_le : ofSub O g U ≤ g • std O K n := ofSub_top (O := O) (κ := κ) (g := g) ▸ ofSub_le_ofSub.2 le_top

theorem le_ofSub : (g • std O K n).scale 1 ≤ ofSub O g U := ofSub_bot (O := O) (κ := κ) (g := g) ▸ ofSub_le_ofSub.2 bot_le

variable (κ) in
theorem exists_ofSub (l : (g • std O K n).scale 1 ≤ A) (l' : A ≤ g • std O K n) : ∃ U : Submodule κ (Fin n → κ), ofSub O g U = A := by
  obtain ⟨A, rfl⟩ := MulAction.surjective g A
  rw [← smul_scale, smul_le_smul] at l
  rw [smul_le_smul] at l'
  let r : (Fin n → O) →ₛₗ[algebraMap O κ] Fin n → κ := ⟨⟨(algebraMap O κ ∘ ·), by intros; ext; simp⟩, by intros; ext; simp [Algebra.smul_def]⟩
  let B := A.sub.comap ((Algebra.linearMap O K).compLeft (Fin n))
  have e : (B.map r).comap r = B := Submodule.comap_map_eq_self fun y m => l ((mem_scale_std κ).2 ⟨y, m, rfl⟩)
  refine ⟨B.map r, ofSub_eq_smul.trans (congrArg _ (le_antisymm (fun x m => ?_) fun x m => ?_))⟩
  · obtain ⟨y, h, rfl⟩ := mem_ofSub_one.1 m
    exact e.le h
  · obtain ⟨y, rfl⟩ := mem_std'.1 (l' m)
    exact mem_ofSub_one.2 ⟨y, ⟨y, m, rfl⟩, rfl⟩

theorem ofSub_inf : ofSub O g (U ⊓ V) = ofSub O g U ⊓ ofSub O g V := by
  obtain ⟨W, e⟩ := exists_ofSub κ (A := ofSub O g U ⊓ ofSub O g V) (le_inf le_ofSub le_ofSub) (inf_le_left.trans ofSub_le)
  rw [← e, ofSub_inj]
  exact eq_of_forall_le_iff fun X => by rw [← ofSub_le_ofSub (O := O) (g := g) (V := W), e]; simp

theorem ofSub_sup : ofSub O g (U ⊔ V) = ofSub O g U ⊔ ofSub O g V := by
  obtain ⟨W, e⟩ := exists_ofSub κ (A := ofSub O g U ⊔ ofSub O g V) (le_ofSub.trans le_sup_left) (sup_le ofSub_le ofSub_le)
  rw [← e, ofSub_inj]
  exact eq_of_forall_ge_iff fun X => by rw [← ofSub_le_ofSub (O := O) (g := g) (U := W), e]; simp

@[simp] theorem level_ofSub : (ofSub O g U).level = (g • std O K n).level - n + finrank κ U := by
  have key (V U : Submodule κ (Fin n → κ)) : U ≤ V → (ofSub O g U).level - finrank κ U ≤ (ofSub O g V).level - finrank κ V := by
    induction U using WellFoundedGT.induction with | _ U ih =>
    intro l
    obtain rfl | lt := l.eq_or_lt
    · rfl
    obtain ⟨x, m, m'⟩ := SetLike.exists_of_lt lt
    have s : U < U ⊔ κ ∙ x := left_lt_sup.2 (by simpa)
    have := ih _ s (sup_le l (by simpa))
    have := level_strictMono (ofSub_lt_ofSub (O := O) (g := g) |>.2 s)
    have := Submodule.finrank_add_le_finrank_add_finrank U (κ ∙ x)
    have := finrank_span_singleton (K := κ) (v := x) (by rintro rfl; simp at m')
    omega
  have a := key U ⊥ bot_le
  have b := key ⊤ U le_top
  simp only [ofSub_bot, ofSub_top, level_scale, finrank_bot, finrank_top, finrank_fin_fun] at a b
  omega

theorem ofSub_mul (k : GL (Fin n) O) :
    ofSub O (g * k.map (algebraMap O K)) U = ofSub O g (U.map (k.1.map (algebraMap O κ)).mulVecLin) := by
  have e {R : Type} [CommRing R] (f : O →+* R) (y) : (k.1.map f).mulVec (f ∘ y) = f ∘ k.1.mulVec y := funext fun _ => (f.map_mulVec ..).symm
  refine eq_of_level_le (fun x m => ?_) ?_
  · obtain ⟨y, h, rfl⟩ := mem_ofSub.1 m
    exact mem_ofSub.2 ⟨k.1.mulVec y, ⟨_, h, e ..⟩, by rw [mul_smul, ← e]; rfl⟩
  · rw [level_ofSub, level_ofSub, mul_smul, smul_std_eq.2 ⟨k, rfl⟩]
    simpa using Submodule.finrank_map_le ..

variable (O K) in
theorem exists_ofSub_mul (e : (Fin n → κ) ≃ₗ[κ] Fin n → κ) :
    ∃ k : GL (Fin n) K, k • std O K n = std O K n ∧ ∀ g U, ofSub O (g * k) U = ofSub O g (U.map e.toLinearMap) := by
  choose k h using fun i j => (algebraMap O κ).surjective (LinearMap.toMatrix' e.toLinearMap i j)
  have h : (Matrix.of k).map (algebraMap O κ) = LinearMap.toMatrix' e.toLinearMap := Matrix.ext h
  have := IsLocalHom.of_surjective _ (algebraMap O κ).surjective
  obtain ⟨u, hu⟩ : IsUnit (Matrix.of k) := (Matrix.isUnit_iff_isUnit_det _).2 <| .of_map (algebraMap O κ) _ <| by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, h, LinearMap.det_toMatrix']; exact e.isUnit_det'
  exact ⟨_, smul_std_eq.2 ⟨u, rfl⟩, fun g U => by rw [ofSub_mul, hu, h, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix']⟩

end RamanujanBound.Lat
