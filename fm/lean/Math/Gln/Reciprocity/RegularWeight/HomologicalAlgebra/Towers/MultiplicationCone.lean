import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Functoriality
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.TorsionAndRegularity
section

open ChangeOfWeight ChangeOfWeight.CochainCone

noncomputable section
namespace Classicality
namespace MultiplicationConeFiniteness
variable {S : Type} [CommRing S]

theorem finExt {M N P : Type} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N] [AddCommGroup P]
    [Module S P] (g : M →ₗ[S] N) (h : P →ₗ[S] M) (e : LinearMap.range h = LinearMap.ker g) [Finite N] [Finite P] :
    Finite M ∧ Nat.card M ≤ Nat.card P * Nat.card N := by
  classical
  let s : N → M := fun y => if hy : ∃ m, g m = y then hy.choose else 0
  have hs : ∀ m, g (s (g m)) = g m := fun m => by
    have hy : ∃ m', g m' = g m := ⟨m, rfl⟩
    simp only [s, dif_pos hy]
    exact hy.choose_spec
  have hk : ∀ m, m - s (g m) ∈ LinearMap.range h := fun m => by
    rw [e, LinearMap.mem_ker, map_sub, hs, sub_self]
  let p : M → P := fun m => (LinearMap.mem_range.mp (hk m)).choose
  have hp : ∀ m, h (p m) = m - s (g m) := fun m => (LinearMap.mem_range.mp (hk m)).choose_spec
  let Φ : M → P × N := fun m => (p m, g m)
  have hΦ : Function.Injective Φ := by
    intro m m' hmm
    have h1 : p m = p m' := congrArg Prod.fst hmm
    have h2 : g m = g m' := congrArg Prod.snd hmm
    have := hp m
    rw [h1, hp m', h2] at this
    exact (sub_left_inj.mp this).symm
  have : Finite M := Finite.of_injective Φ hΦ
  refine ⟨this, ?_⟩
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective Φ hΦ

variable (C : NonnegCochainComplex S) (θ : S)

theorem fin0 (h : Finite (C.H 0)) : Finite ((C.cone (mulC C θ)).H 0) ∧
    Nat.card ((C.cone (mulC C θ)).H 0) ≤ Nat.card (C.H 0) := by
  have hi := inj0 C (mulC C θ)
  exact ⟨Finite.of_injective _ hi, Nat.card_le_card_of_injective _ hi⟩

theorem finite_and_card_le_cohomology_mulCone_succ (k : ℕ) (h0 : Finite (C.H k)) (h1 : Finite (C.H (k + 1))) : Finite ((C.cone (mulC C θ)).H (k + 1)) ∧
    Nat.card ((C.cone (mulC C θ)).H (k + 1)) ≤ Nat.card (C.H k) * Nat.card (C.H (k + 1)) :=
  @finExt S _ _ (C.H (k + 1)) (C.H k) _ _ _ _ _ _ ((proj C (mulC C θ)).hmap (k + 1)) (gam C (mulC C θ) k)
    (ex3 C (mulC C θ) k) h1 h0

theorem subS (k : ℕ) [h0 : Subsingleton (C.H k)] [h1 : Subsingleton (C.H (k + 1))] :
    Subsingleton ((C.cone (mulC C θ)).H (k + 1)) := by
  refine ⟨fun x y => ?_⟩
  have key : ∀ z : (C.cone (mulC C θ)).H (k + 1), z = 0 := fun z => by
    have hz : z ∈ LinearMap.ker ((proj C (mulC C θ)).hmap (k + 1)) :=
      LinearMap.mem_ker.mpr (Subsingleton.elim _ _)
    rw [← ex3 C (mulC C θ) k] at hz
    obtain ⟨w, rfl⟩ := hz
    rw [Subsingleton.elim w 0, map_zero]
  rw [key x, key y]

theorem smul_cone_cohomology_zero_eq_zero (b : S) (hb : ∀ x : C.H 0, b • x = 0) (x : (C.cone (mulC C θ)).H 0) : b • x = 0 :=
  inj0 C (mulC C θ) (by rw [map_smul, hb, map_zero])

theorem mul_smul_cone_cohomology_succ_eq_zero (j : ℕ) (b b' : S) (hb : ∀ x : C.H j, b • x = 0) (hb' : ∀ x : C.H (j + 1), b' • x = 0)
    (x : (C.cone (mulC C θ)).H (j + 1)) : (b * b') • x = 0 := by
  have h1 : b' • x ∈ LinearMap.ker ((proj C (mulC C θ)).hmap (j + 1)) := by
    rw [LinearMap.mem_ker, map_smul, hb']
  rw [← ex3 C (mulC C θ) j] at h1
  obtain ⟨y, hy⟩ := h1
  rw [mul_smul, ← hy, ← map_smul, hb, map_zero]

theorem smul_cone_cohomology_eq_zero : ∀ j (x : (C.cone (mulC C θ)).H j), θ • x = 0
  | 0, x => by
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      obtain ⟨⟨a, b⟩, hv⟩ := v
      have h : ((C.cone (mulC C θ)).d 0 (a, b)).2 = 0 := congrArg Prod.snd (show (C.cone (mulC C θ)).d 0 (a, b) = 0 from hv)
      have h2 : θ • a = 0 := by
        have h3 : θ • a + (0 : C.X 0) = 0 := h
        rwa [add_zero] at h3
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      show θ • ((a, b) : (C.cone (mulC C θ)).X 0) ∈ (C.cone (mulC C θ)).B 0
      show θ • ((a, b) : (C.cone (mulC C θ)).X 0) = 0
      exact Prod.ext h2 rfl
  | k + 1, x => by
    induction x using Submodule.Quotient.induction_on with
    | H v =>
      obtain ⟨⟨a, b⟩, hv⟩ := v
      have h : ((C.cone (mulC C θ)).d (k + 1) (a, b)).2 = 0 := congrArg Prod.snd (show (C.cone (mulC C θ)).d (k + 1) (a, b) = 0 from hv)
      have h2 : θ • a = C.d k b := by
        have h3 : θ • a + -(C.d k b) = 0 := h
        rwa [← sub_eq_add_neg, sub_eq_zero] at h3
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      show θ • ((a, b) : (C.cone (mulC C θ)).X (k + 1)) ∈ (C.cone (mulC C θ)).B (k + 1)
      refine ⟨((b : C.X k), (0 : C.shX k)), Prod.ext h2.symm ?_⟩
      show θ • b + C.shD k 0 = θ • b
      rw [map_zero, add_zero]

end MultiplicationConeFiniteness
end Classicality

end
end
section

open ChangeOfWeight ChangeOfWeight.CochainCone

noncomputable section
namespace Classicality
namespace MultiplicationConeQuasiIso
variable {S : Type} [CommRing S] {C C' : NonnegCochainComplex S} (f : NonnegCochainMap C C') (θ : S)

theorem mulC_comm : ∀ j v, f.f j ((mulC C θ).f j v) = (mulC C' θ).f j (f.f j v) := fun j v =>
  (f.f j).map_smul θ v

def cm : NonnegCochainMap (C.cone (mulC C θ)) (C'.cone (mulC C' θ)) := NonnegCochainMap.coneMap f (mulC_comm f θ)

theorem mulCone_proj_cohomology_naturality (j : ℕ) : ((proj C' (mulC C' θ)).hmap j).comp ((cm f θ).hmap j) =
    (f.hmap j).comp ((proj C (mulC C θ)).hmap j) := by
  ext x
  rfl

theorem mul_cohomology_naturality (j : ℕ) : ((mulC C' θ).hmap j).comp (f.hmap j) = (f.hmap j).comp ((mulC C θ).hmap j) := by
  ext a
  exact congrArg Submodule.Quotient.mk (Subtype.ext ((mulC_comm f θ j a.1).symm))

theorem mulCone_connecting_naturality (j : ℕ) : (gam C' (mulC C' θ) j).comp (f.hmap j) = ((cm f θ).hmap (j + 1)).comp (gam C (mulC C θ) j) := by
  ext a
  exact congrArg Submodule.Quotient.mk (Subtype.ext (Prod.ext (map_zero (f.f (j + 1))).symm rfl))

theorem exa {M N P : Type} [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N] [AddCommGroup P] [Module S P]
    (g : M →ₗ[S] N) (h : N →ₗ[S] P) (e : LinearMap.range g = LinearMap.ker h) : Function.Exact g h :=
  LinearMap.exact_iff.mpr e.symm

theorem coneBij (hf : ∀ j, Function.Bijective (f.hmap j)) : ∀ j, Function.Bijective ((cm f θ).hmap j)
  | 0 => by
    refine ⟨fun x y hxy => inj0 C (mulC C θ) ((hf 0).1 ?_), ?_⟩
    · have h1 := LinearMap.congr_fun (mulCone_proj_cohomology_naturality f θ 0) x
      have h2 := LinearMap.congr_fun (mulCone_proj_cohomology_naturality f θ 0) y
      simp only [LinearMap.comp_apply] at h1 h2
      rw [← h1, ← h2, hxy]
    · exact LinearMap.surjective_of_surjective_of_injective_of_left_exact
        ((proj C (mulC C θ)).hmap 0) ((mulC C θ).hmap 0) ((proj C' (mulC C' θ)).hmap 0) ((mulC C' θ).hmap 0)
        ((cm f θ).hmap 0) (f.hmap 0) (f.hmap 0) (mulCone_proj_cohomology_naturality f θ 0) (mul_cohomology_naturality f θ 0)
        (exa _ _ (ex1 C (mulC C θ) 0)) (exa _ _ (ex1 C' (mulC C' θ) 0)) (hf 0).2 (hf 0).1 (inj0 C' (mulC C' θ))
  | j + 1 => LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
      ((mulC C θ).hmap j) (gam C (mulC C θ) j) ((proj C (mulC C θ)).hmap (j + 1)) ((mulC C θ).hmap (j + 1))
      ((mulC C' θ).hmap j) (gam C' (mulC C' θ) j) ((proj C' (mulC C' θ)).hmap (j + 1)) ((mulC C' θ).hmap (j + 1))
      (f.hmap j) (f.hmap j) ((cm f θ).hmap (j + 1)) (f.hmap (j + 1)) (f.hmap (j + 1))
      (mul_cohomology_naturality f θ j) (mulCone_connecting_naturality f θ j) (mulCone_proj_cohomology_naturality f θ (j + 1)) (mul_cohomology_naturality f θ (j + 1))
      (exa _ _ (ex2 C (mulC C θ) j)) (exa _ _ (ex3 C (mulC C θ) j)) (exa _ _ (ex1 C (mulC C θ) (j + 1)))
      (exa _ _ (ex2 C' (mulC C' θ) j)) (exa _ _ (ex3 C' (mulC C' θ) j)) (exa _ _ (ex1 C' (mulC C' θ) (j + 1)))
      (hf j).2 (hf j) (hf (j + 1)) (hf (j + 1)).1

end MultiplicationConeQuasiIso
end Classicality

end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace UltraproductQuasiIso

theorem upBij {U : Ultrafilter ℕ} {H : ℕ → Type} [∀ n, CommRing (H n)] {X Y : ℕ → Type} [∀ n, AddCommGroup (X n)]
    [∀ n, Module (H n) (X n)] [∀ n, AddCommGroup (Y n)] [∀ n, Module (H n) (Y n)] (g : ∀ n, X n →ₗ[H n] Y n)
    (h : ∀ᶠ n in (U : Filter ℕ), Function.Bijective (g n)) : Function.Bijective (ChangeOfWeight.Pk.upMap U g) := by
  refine ⟨ChangeOfWeight.Pk.up_inj g (h.mono fun n hn => hn.1), fun y => ?_⟩
  classical
  induction y using Submodule.Quotient.induction_on with
  | H w =>
    refine ⟨Submodule.Quotient.mk (fun n => if hn : Function.Surjective (g n) then (hn (w n)).choose else 0), ?_⟩
    rw [ChangeOfWeight.Pk.upMap_mk, ChangeOfWeight.Pk.up_mk_eq]
    filter_upwards [h] with n hn
    simp only [dif_pos hn.2]
    exact (hn.2 (w n)).choose_spec

theorem bijEquiv {S M N : Type} [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup N] [Module S N]
    (g : M →ₗ[S] N) (hg : Function.Bijective g) (b : S) : (∀ x : M, b • x = 0) ↔ ∀ y : N, b • y = 0 := by
  constructor
  · intro h y
    obtain ⟨x, rfl⟩ := hg.2 y
    rw [← map_smul, h, map_zero]
  · intro h x
    apply hg.1
    rw [map_smul, h, map_zero]

theorem towerQuasiIsoInvariance_holds : TowerLawClauses.TowerQuasiIsoInvariance := by
  intro R _ U T T' f hq
  obtain ⟨hσ, hb⟩ := hq
  obtain ⟨σ, mono, ff, comm⟩ := f
  simp only at hσ hb
  subst hσ
  refine ⟨?_, ?_, ?_, ?_, fun θ => ⟨rfl, fun i => ?_⟩⟩
  rotate_left 4
  · filter_upwards [hb i] with n hn
    exact MultiplicationConeQuasiIso.coneBij (ff n i) (θ n) hn
  · intro j
    have bi : ∀ i, Function.Bijective (upH U (fun n => ff n i) j) := fun i =>
      upBij _ ((hb i).mono fun n hn => hn j)
    have nat : ∀ {i i' : ℕ} (h : i ≤ i') (z : T.UltraproductCohomology₂ U j i'),
        upH U (fun n => ff n i) j (upH U (fun n => T.tr n h) j z) = upH U (fun n => T'.tr n h) j (upH U (fun n => ff n i') j z) := by
      intro i i' h z
      induction z using Submodule.Quotient.induction_on with
      | H v =>
        refine (ChangeOfWeight.Pk.up_mk_eq _ _).2 (Filter.Eventually.of_forall fun n => ?_)
        show hm (ff n i) j (hm (T.tr n h) j (v n)) = hm (T'.tr n h) j (hm (ff n i') j (v n))
        rw [cohomologyMap_comp₅, cohomologyMap_comp₅]
        exact cohomologyMap_congr₃ _ _ j (fun w => comm n h j w) _
    refine ⟨fun x y hxy => Subtype.ext (funext fun i => (bi i).1 (congrArg (fun z => z.1 i) hxy)), fun y => ?_⟩
    refine ⟨⟨fun i => Function.surjInv (bi i).2 (y.1 i), fun i i' h => (bi i).1 ?_⟩,
      Subtype.ext (funext fun i => Function.surjInv_eq (bi i).2 (y.1 i))⟩
    rw [nat, Function.surjInv_eq (bi i').2, Function.surjInv_eq (bi i).2]
    exact y.2 i i' h
  · constructor
    · intro h i j
      obtain ⟨c, hc⟩ := h i j
      refine ⟨c, ?_⟩
      filter_upwards [hc, hb i] with n hn hbn
      have := hn.1
      exact ⟨Finite.of_equiv (ComplexCohomology (T.X n i) j) (Equiv.ofBijective _ (hbn j)),
        (Nat.card_congr (Equiv.ofBijective _ (hbn j))).symm.trans_le hn.2⟩
    · intro h i j
      obtain ⟨c, hc⟩ := h i j
      refine ⟨c, ?_⟩
      filter_upwards [hc, hb i] with n hn hbn
      have := hn.1
      exact ⟨Finite.of_equiv (ComplexCohomology (T'.X n i) j) (Equiv.ofBijective _ (hbn j)).symm,
        (Nat.card_congr (Equiv.ofBijective _ (hbn j))).trans_le hn.2⟩
  · intro D
    constructor
    · intro h i j hj
      filter_upwards [h i j hj, hb i] with n hn hbn
      exact (Equiv.ofBijective _ (hbn j)).subsingleton_congr.mp hn
    · intro h i j hj
      filter_upwards [h i j hj, hb i] with n hn hbn
      exact (Equiv.ofBijective _ (hbn j)).subsingleton_congr.mpr hn
  · intro j b
    constructor
    · intro h i
      filter_upwards [h i, hb i] with n hn hbn
      exact (bijEquiv _ (hbn j) (b n)).mp hn
    · intro h i
      filter_upwards [h i, hb i] with n hn hbn
      exact (bijEquiv _ (hbn j) (b n)).mpr hn

end UltraproductQuasiIso
end Classicality

end
end
section

open ChangeOfWeight ChangeOfWeight.CochainCone Filter

noncomputable section
namespace Classicality
namespace MulConeExactSequences
variable {R : ℕ → Type} [∀ n, CommRing (R n)] (U : Ultrafilter ℕ) (T : ComplexTower₂ R) (θ : ∀ n, R n)

theorem cohomologyMap_transition_refl₂ (n i j : ℕ) (x : ComplexCohomology (T.X n i) j) : hm (T.tr n (le_refl i)) j x = x := by
  induction x using Submodule.Quotient.induction_on with
  | H a => exact congrArg Submodule.Quotient.mk (Subtype.ext (T.tr_id n i j a.1))

def tU (j : ℕ) {i i' : ℕ} (h : i ≤ i') : T.UltraproductCohomology₂ U j i' →ₗ[∀ n, R n] T.UltraproductCohomology₂ U j i := upH U (fun n => T.tr n h) j

theorem tU_refl (j i : ℕ) (z : T.UltraproductCohomology₂ U j i) : tU U T j (le_refl i) z = z := by
  induction z using Submodule.Quotient.induction_on with
  | H v => exact (ChangeOfWeight.Pk.up_mk_eq _ _).2 (Eventually.of_forall fun n => cohomologyMap_transition_refl₂ T n i j (v n))

theorem tU_trans (j : ℕ) {i i' i'' : ℕ} (h : i ≤ i') (h' : i' ≤ i'') (z : T.UltraproductCohomology₂ U j i'') :
    tU U T j h (tU U T j h' z) = tU U T j (h.trans h') z := by
  induction z using Submodule.Quotient.induction_on with
  | H v =>
    refine (ChangeOfWeight.Pk.up_mk_eq _ _).2 (Eventually.of_forall fun n => ?_)
    show hm (T.tr n h) j (hm (T.tr n h') j (v n)) = hm (T.tr n (h.trans h')) j (v n)
    rw [cohomologyMap_comp₅]
    exact cohomologyMap_congr₃ _ _ j (fun w => T.tr_tr n h h' j w) _

theorem mulC_hmap_eq_smul {S : Type} [CommRing S] (C : NonnegCochainComplex S) (b : S) (j : ℕ) (x : C.H j) : (mulC C b).hmap j x = b • x := by
  induction x using Submodule.Quotient.induction_on with
  | H a => rfl

def projHom : (T.cone θ).Hom T where
  σ := id
  mono := monotone_id
  f n i := proj (T.X n i) (mulC _ (θ n))
  comm _ _ _ _ _ _ := rfl

def mU (i q : ℕ) : T.UltraproductCohomology₂ U q i →ₗ[∀ n, R n] T.UltraproductCohomology₂ U q i := ChangeOfWeight.Pk.upMap U fun n => (mulC (T.X n i) (θ n)).hmap q

theorem mU_eq (i q : ℕ) (z : T.UltraproductCohomology₂ U q i) : mU U T θ i q z = θ • z := by
  induction z using Submodule.Quotient.induction_on with
  | H v => exact (ChangeOfWeight.Pk.up_mk_eq _ _).2 (Eventually.of_forall fun n => mulC_hmap_eq_smul (T.X n i) (θ n) q (v n))

def ultraproductProjection (i q : ℕ) : (T.cone θ).UltraproductCohomology₂ U q i →ₗ[∀ n, R n] T.UltraproductCohomology₂ U q i := upH U (fun n => proj (T.X n i) (mulC _ (θ n))) q

def gU (i q : ℕ) : T.UltraproductCohomology₂ U q i →ₗ[∀ n, R n] (T.cone θ).UltraproductCohomology₂ U (q + 1) i :=
  ChangeOfWeight.Pk.upMap U fun n => gam (T.X n i) (mulC _ (θ n)) q

theorem pU_tU_naturality (q : ℕ) {i i' : ℕ} (h : i ≤ i') (z : (T.cone θ).UltraproductCohomology₂ U q i') :
    ultraproductProjection U T θ i q (tU U (T.cone θ) q h z) = tU U T q h (ultraproductProjection U T θ i' q z) := by
  induction z using Submodule.Quotient.induction_on with
  | H v =>
    refine (ChangeOfWeight.Pk.up_mk_eq _ _).2 (Eventually.of_forall fun n => ?_)
    show hm (proj (T.X n i) (mulC _ (θ n))) q (hm ((T.cone θ).tr n h) q (v n)) =
      hm (T.tr n h) q (hm (proj (T.X n i') (mulC _ (θ n))) q (v n))
    generalize v n = w
    induction w using Submodule.Quotient.induction_on with
    | H a => rfl

theorem mU_nat (q : ℕ) {i i' : ℕ} (h : i ≤ i') (z : T.UltraproductCohomology₂ U q i') :
    mU U T θ i q (tU U T q h z) = tU U T q h (mU U T θ i' q z) := by
  rw [mU_eq, mU_eq, map_smul]

theorem gU_tU_naturality (q : ℕ) {i i' : ℕ} (h : i ≤ i') (z : T.UltraproductCohomology₂ U q i') :
    gU U T θ i q (tU U T q h z) = tU U (T.cone θ) (q + 1) h (gU U T θ i' q z) := by
  induction z using Submodule.Quotient.induction_on with
  | H v =>
    refine (ChangeOfWeight.Pk.up_mk_eq _ _).2 (Eventually.of_forall fun n => ?_)
    exact LinearMap.congr_fun (MultiplicationConeQuasiIso.mulCone_connecting_naturality (T.tr n h) (θ n) q) (v n)

theorem range_proj_eq_ker_mul_ultraproduct (i q : ℕ) : LinearMap.range (ultraproductProjection U T θ i q) = LinearMap.ker (mU U T θ i q) :=
  ChangeOfWeight.Pk.up_exact _ _ (Eventually.of_forall fun n => ex1 (T.X n i) (mulC _ (θ n)) q)

theorem range_mul_eq_ker_connecting_ultraproduct (i q : ℕ) : LinearMap.range (mU U T θ i q) = LinearMap.ker (gU U T θ i q) :=
  ChangeOfWeight.Pk.up_exact _ _ (Eventually.of_forall fun n => ex2 (T.X n i) (mulC _ (θ n)) q)

theorem range_connecting_eq_ker_proj_ultraproduct (i q : ℕ) : LinearMap.range (gU U T θ i q) = LinearMap.ker (ultraproductProjection U T θ i (q + 1)) :=
  ChangeOfWeight.Pk.up_exact _ _ (Eventually.of_forall fun n => ex3 (T.X n i) (mulC _ (θ n)) q)

end MulConeExactSequences
end Classicality

end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace MulConeCohomologyBounds
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ} (T : ComplexTower₂ R) (θ : ∀ n, R n)

theorem bdd (h : T.Bdd U) : (T.cone θ).Bdd U := by
  intro i j
  cases j with
  | zero =>
    obtain ⟨c, hc⟩ := h i 0
    refine ⟨c, ?_⟩
    filter_upwards [hc] with n hn
    obtain ⟨h1, h2⟩ := MultiplicationConeFiniteness.fin0 (T.X n i) (θ n) hn.1
    exact ⟨h1, h2.trans hn.2⟩
  | succ k =>
    obtain ⟨c0, hc0⟩ := h i k
    obtain ⟨c1, hc1⟩ := h i (k + 1)
    refine ⟨c0 * c1, ?_⟩
    filter_upwards [hc0, hc1] with n h0 h1
    obtain ⟨f1, f2⟩ := MultiplicationConeFiniteness.finite_and_card_le_cohomology_mulCone_succ (T.X n i) (θ n) k h0.1 h1.1
    exact ⟨f1, f2.trans (Nat.mul_le_mul h0.2 h1.2)⟩

theorem onto (h : T.Onto U) : (T.cone θ).Onto U := by
  intro i i' hii
  filter_upwards [h i i' hii] with n hn j y
  obtain ⟨a, b⟩ := y
  cases j with
  | zero =>
    obtain ⟨x, hx⟩ := hn 0 a
    exact ⟨(x, PUnit.unit), Prod.ext hx rfl⟩
  | succ k =>
    obtain ⟨x, hx⟩ := hn (k + 1) a
    obtain ⟨x', hx'⟩ := hn k b
    exact ⟨(x, x'), Prod.ext hx hx'⟩

theorem top (D : ℕ) (h : T.Top U D) : (T.cone θ).Top U (D + 1) := by
  intro i j hj
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  filter_upwards [h i k (by omega), h i (k + 1) (by omega)] with n h0 h1
  exact MultiplicationConeFiniteness.subS (T.X n i) (θ n) k (h0 := h0) (h1 := h1)

theorem nil (x : ∀ n, R n) (h : T.Nil U x) : (T.cone θ).Nil U x := by
  intro i
  obtain ⟨e, he⟩ := h i
  refine ⟨e, ?_⟩
  filter_upwards [he] with n hn j v
  obtain ⟨a, b⟩ := v
  cases j with
  | zero => exact Prod.ext (hn 0 a) rfl
  | succ k => exact Prod.ext (hn (k + 1) a) (hn k b)

theorem cone_annihilated_by_theta (j : ℕ) : (T.cone θ).KillsCohomology₂ U j θ := fun i =>
  Filter.Eventually.of_forall fun n x => MultiplicationConeFiniteness.smul_cone_cohomology_eq_zero (T.X n i) (θ n) j x

theorem cone_annihilated_zero (b : ∀ n, R n) (h : T.KillsCohomology₂ U 0 b) : (T.cone θ).KillsCohomology₂ U 0 b := by
  intro i
  filter_upwards [h i] with n hn x
  exact MultiplicationConeFiniteness.smul_cone_cohomology_zero_eq_zero (T.X n i) (θ n) (b n) hn x

theorem cone_annihilated_succ (j : ℕ) (b b' : ∀ n, R n) (h : T.KillsCohomology₂ U j b) (h' : T.KillsCohomology₂ U (j + 1) b') :
    (T.cone θ).KillsCohomology₂ U (j + 1) (b * b') := by
  intro i
  filter_upwards [h i, h' i] with n hn hn' x
  exact MultiplicationConeFiniteness.mul_smul_cone_cohomology_succ_eq_zero (T.X n i) (θ n) j (b n) (b' n) hn hn' x

end MulConeCohomologyBounds
end Classicality

end
end
section

open ChangeOfWeight Filter

noncomputable section
namespace Classicality
namespace ConeAnnihilationLemmas

theorem cone_kill {S : Type} [CommRing S] (C : NonnegCochainComplex S) (b : S) (j : ℕ) (x : (C.cone (mulC C b)).H j) : b • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    have hz : (C.cone (mulC C b)).d j z.1 = 0 := z.2
    show b • z.1 ∈ (C.cone (mulC C b)).B j
    cases j with
    | zero =>
      have h2 : b • z.1.1 = 0 := by
        have h := congrArg Prod.snd hz
        change b • z.1.1 + (0 : C.X 0) = 0 at h
        rwa [add_zero] at h
      show b • z.1 ∈ (⊥ : Submodule S ((C.cone (mulC C b)).X 0))
      rw [Submodule.mem_bot]
      exact Prod.ext h2 (Subsingleton.elim (α := PUnit) _ _)
    | succ k =>
      have h2 : b • z.1.1 + -(C.d k z.1.2) = 0 := by
        have h := congrArg Prod.snd hz
        exact h
      refine ⟨((z.1.2 : C.X k), (0 : C.shX k)), ?_⟩
      refine Prod.ext ?_ ?_
      · show C.d k z.1.2 = b • z.1.1
        rw [add_neg_eq_zero] at h2
        exact h2.symm
      · show b • z.1.2 + C.shD k 0 = b • z.1.2
        rw [map_zero, add_zero]

theorem hkill {S : Type} [CommRing S] (C : NonnegCochainComplex S) (s : S) (h : ∀ j (v : C.X j), s • v = 0) (j : ℕ) (x : C.H j) :
    s • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H z =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    have hz : s • z = 0 := Subtype.ext (h j z.1)
    rw [hz]
    exact zero_mem _

theorem cone_terms {S : Type} [CommRing S] (C : NonnegCochainComplex S) (φ : NonnegCochainMap C C) (s : S) (h : ∀ j (v : C.X j), s • v = 0)
    (j : ℕ) (v : (C.cone φ).X j) : s • v = 0 := by
  cases j with
  | zero => exact Prod.ext (h 0 v.1) (Subsingleton.elim (α := PUnit) _ _)
  | succ k => exact Prod.ext (h _ v.1) (h k v.2)

section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}

theorem limit_smul_eq_zero_of_eventually (T : ComplexTower₂ R) (j : ℕ) (b : ∀ n, R n) (h : ∀ i, ∀ᶠ n in (U : Filter ℕ), ∀ x : ComplexCohomology (T.X n i) j, b n • x = 0)
    (x : T.L U j) : b • x = 0 :=
  Subtype.ext (funext fun i => ChangeOfWeight.Pk.up_kill b (h i) (x.1 i))

theorem comp_kill (T : ComplexTower₂ R) (j i : ℕ) (b : ∀ n, R n) (h : ∀ᶠ n in (U : Filter ℕ), ∀ y : ComplexCohomology (T.X n i) j, b n • y = 0)
    (x : T.L U j) : (b • x).1 i = 0 :=
  ChangeOfWeight.Pk.up_kill b h (x.1 i)

theorem psi_rel (T : ComplexTower₂ R) (θ t c : ∀ n, R n) (ψ : T.Hom T)
    (hψ : ∀ i, ∃ hi : i ≤ ψ.σ i, ∀ᶠ n in (U : Filter ℕ), ∀ j x, t n • (T.tr n hi).f j x = c n • (ψ.f n i).f j x)
    (j : ℕ) (x : (T.cone θ).L U j) : t • x = c • (ψ.cone θ).lm U j x := by
  apply Subtype.ext
  funext i
  obtain ⟨hi, hev⟩ := hψ i
  show t • x.1 i = c • upH U (fun n => (ψ.cone θ).f n i) j (x.1 (ψ.σ i))
  rw [← x.2 i (ψ.σ i) hi]
  induction x.1 (ψ.σ i) using Submodule.Quotient.induction_on with
  | H v =>
    refine (ChangeOfWeight.Pk.up_mk_eq (U := U) (H := R) (fun n => t n • hm ((T.cone θ).tr n hi) j (v n))
      (fun n => c n • hm ((ψ.cone θ).f n i) j (v n))).2 ?_
    filter_upwards [hev] with n hn
    induction v n using Submodule.Quotient.induction_on with
    | H z =>
      refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
      refine Prod.ext (hn j z.1.1) ?_
      cases j with
      | zero => exact Subsingleton.elim (α := PUnit) _ _
      | succ k => exact hn k z.1.2
end

end ConeAnnihilationLemmas
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace TowerMultiplicationCone
section
variable {R : ℕ → Type} [∀ n, CommRing (R n)] {U : Ultrafilter ℕ}
theorem lm_rel {T₁ T : ComplexTower₂ R} (f ψ : T₁.Hom T) (t c : ∀ n, R n)
    (h : ∀ i, ∃ (i' : ℕ) (h₁ : f.σ i ≤ i') (h₂ : ψ.σ i ≤ i'), ∀ n j x,
      t n • (f.f n i).f j ((T₁.tr n h₁).f j x) = c n • (ψ.f n i).f j ((T₁.tr n h₂).f j x)) (j : ℕ) (x : T₁.L U j) :
    t • f.lm U j x = c • ψ.lm U j x := by
  refine Subtype.ext (funext fun i => ?_)
  obtain ⟨i', h₁, h₂, H⟩ := h i
  show t • upH U (fun n => f.f n i) j (x.1 (f.σ i)) = c • upH U (fun n => ψ.f n i) j (x.1 (ψ.σ i))
  rw [← x.2 _ _ h₁, ← x.2 _ _ h₂]
  induction x.1 i' using Submodule.Quotient.induction_on with
  | H v =>
    refine congrArg Submodule.Quotient.mk (funext fun n => ?_)
    show t n • hm (f.f n i) j (hm (T₁.tr n h₁) j (v n)) = c n • hm (ψ.f n i) j (hm (T₁.tr n h₂) j (v n))
    induction v n using Submodule.Quotient.induction_on with
    | H w => exact congrArg Submodule.Quotient.mk (Subtype.ext (H n j w.1))
def Cst (T : ComplexTower₂ R) : Prop := ∃ (i₀ : ℕ) (φ : T.Hom T), (∀ i, φ.σ i = i₀) ∧
  ∀ i, ∃ (i' : ℕ) (h₁ : φ.σ i ≤ i') (h₂ : i ≤ i'), ∀ n j x, (φ.f n i).f j ((T.tr n h₁).f j x) = (T.tr n h₂).f j x
theorem Cst.cone {T : ComplexTower₂ R} (h : Cst T) (θ : ∀ n, R n) : Cst (T.cone θ) := by
  obtain ⟨i₀, φ, h0, h⟩ := h
  refine ⟨i₀, φ.cone θ, h0, fun i => ?_⟩
  obtain ⟨i', h₁, h₂, H⟩ := h i
  refine ⟨i', h₁, h₂, fun n j x => ?_⟩
  obtain ⟨a, b⟩ := x
  refine Prod.ext (H n j a) ?_
  cases j with
  | zero => rfl
  | succ k => exact H n k b
theorem Cst.fin {T : ComplexTower₂ R} (h : Cst T) (hb : T.Bdd U) (j : ℕ) : Finite (T.L U j) := by
  obtain ⟨i₀, φ, h0, h⟩ := h
  obtain ⟨c, hc⟩ := hb i₀ j
  haveI : Finite (T.UltraproductCohomology₂ U j i₀) := ChangeOfWeight.Pk.up_fin (U := U) (H := R) (X := fun n => ComplexCohomology (T.X n i₀) j) c hc
  have key : ∀ (x : T.L U j) i, x.1 i = upH U (fun n => φ.f n i) j (x.1 (φ.σ i)) := fun x i => by
    obtain ⟨i', h₁, h₂, H⟩ := h i
    rw [← x.2 _ _ h₁, ← x.2 _ _ h₂]
    induction x.1 i' using Submodule.Quotient.induction_on with
    | H v =>
      refine congrArg Submodule.Quotient.mk (funext fun n => ?_)
      show hm (T.tr n h₂) j (v n) = hm (φ.f n i) j (hm (T.tr n h₁) j (v n))
      induction v n using Submodule.Quotient.induction_on with
      | H w => exact congrArg Submodule.Quotient.mk (Subtype.ext (H n j w.1).symm)
  refine Finite.of_injective (fun x : T.L U j => x.1 i₀) fun x y e => Subtype.ext (funext fun i => ?_)
  rw [key x i, key y i]
  congr 1
  have := h0 i
  subst this
  exact e
end
section
variable {A T : Type} [CommRing A] [CommRing T] (α : A →+* T)
theorem finiteUpTo_one_of_finite (L : Type) [AddCommGroup L] [Module T L] [Finite L] : IsFiniteUpToPower α 1 L := by
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin L
  refine ⟨0, r, e.symm, fun x => ⟨Pi.single (e x) 1, ?_⟩⟩
  rw [Finset.sum_eq_single (e x)]
  · simp
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · simp
theorem exists_generators_mod_ker_of_finiteUpTo_one [IsNoetherianRing A] {L L' : Type} [AddCommGroup L] [Module T L] [AddCommGroup L'] [Module T L']
    (q : L →ₗ[T] L') (h : IsFiniteUpToPower α 1 L') :
    ∃ (r : ℕ) (y : Fin r → L), ∀ z : L, ∃ a : Fin r → A, q (z - ∑ k, α (a k) • y k) = 0 := by
  letI : Module A L' := Module.compHom L' α
  obtain ⟨c, r, y, hy⟩ := h
  haveI : Module.Finite A L' := ⟨⟨Finset.univ.image y, by
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, ha⟩ := hy x
    rw [Nat.cast_one, one_pow, one_smul] at ha
    rw [ha]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ (a k) (Submodule.subset_span (by simp))⟩⟩
  let S : Submodule A L' :=
    { carrier := Set.range q
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a + b, map_add _ _ _⟩
      zero_mem' := ⟨0, map_zero _⟩
      smul_mem' := by rintro c _ ⟨a, rfl⟩; exact ⟨α c • a, map_smul _ _ _⟩ }
  obtain ⟨r', s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian S)
  have hm : ∀ k, ∃ w, q w = s k := fun k => by
    have : s k ∈ S := hs ▸ Submodule.subset_span ⟨k, rfl⟩
    exact this
  choose w hw using hm
  refine ⟨r', w, fun z => ?_⟩
  have : q z ∈ Submodule.span A (Set.range s) := by rw [hs]; exact ⟨z, rfl⟩
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun A).1 this
  refine ⟨a, ?_⟩
  rw [map_sub, map_sum, ← ha, sub_eq_zero]
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, hw]; rfl
theorem cpt {L₁ L L₀ : Type} [AddCommGroup L₁] [Module T L₁] [AddCommGroup L] [Module T L] [AddCommGroup L₀] [Module T L₀]
    [Finite L₀] (f ψ : L₁ →ₗ[T] L) (g : L →ₗ[T] L₀) (t c : T) (h : LinearMap.range f = LinearMap.ker g)
    (hψ : ∀ x, t • f x = c • ψ x) :
    ∃ (r : ℕ) (y : Fin r → L), ∀ x, ∃ (n : Fin r → ℕ) (x' : L), t • x = ∑ b, n b • y b + c • x' := by
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin (LinearMap.range g)
  choose w hw using fun b : Fin r => (e.symm b).2
  refine ⟨r, fun b => t • w b, fun x => ?_⟩
  have : x - w (e ⟨g x, x, rfl⟩) ∈ LinearMap.range f := by
    rw [h, LinearMap.mem_ker, map_sub, hw]; simp
  obtain ⟨s, hs⟩ := this
  refine ⟨Pi.single (e ⟨g x, x, rfl⟩) 1, ψ s, ?_⟩
  rw [Finset.sum_eq_single (e ⟨g x, x, rfl⟩), ← hψ, hs]
  · simp [smul_sub]
  · intro b _ hb; simp [Pi.single_eq_of_ne hb]
  · simp
end
end TowerMultiplicationCone
end Classicality
end
end
section

open ChangeOfWeight Filter CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
namespace MulConeFiniteness
section
variable {A Δ : Type} [CommRing A] [Monoid Δ]
theorem nil_mono {I J : Ideal A} (h : I ≤ J) {M : ProfiniteCoefficientModule A Δ} (hM : IsTopologicallyNilpotentOn J M) : IsTopologicallyNilpotentOn I M := fun i =>
  (hM i).imp fun k hk => (Submodule.smul_mono_left (Ideal.pow_right_mono h k)).trans hk
theorem nil_sub {I : Ideal A} {M : ProfiniteCoefficientModule A Δ} (hM : IsTopologicallyNilpotentOn I M) (S h) : IsTopologicallyNilpotentOn I (filteredSubmodule₂ M S h) := fun i =>
  (hM i).imp fun k hk => Submodule.smul_le.2 fun r hr v _ => hk (Submodule.smul_mem_smul (n := v.1) hr trivial)
theorem nil_quo {I : Ideal A} {M : ProfiniteCoefficientModule A Δ} (hM : IsTopologicallyNilpotentOn I M) (S h) : IsTopologicallyNilpotentOn I (filteredQuotient₂ M S h) := fun i =>
  (hM i).imp fun k hk => Submodule.smul_le.2 fun r hr v _ => by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact ⟨r • v, hk (Submodule.smul_mem_smul hr trivial), rfl⟩
end
section
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)]
  (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y)
theorem cst (M : ProfiniteCoefficientModule A P.Δ) (i₀ : ℕ) (h : M.F i₀ = ⊥) : TowerMultiplicationCone.Cst (𝒳.cy P 𝒜 ℬ M) := by
  refine ⟨i₀, 𝒳.hom P 𝒜 ℬ (M := M) (N := M) LinearMap.id (fun _ _ => rfl) (fun _ => i₀) monotone_const
    (fun i => by rw [h]; exact bot_le), fun _ => rfl, fun i => ⟨max i₀ i, le_max_left _ _, le_max_right _ _,
      fun n j x => Subtype.ext (funext fun y => ?_)⟩⟩
  by_cases hy : 𝒜.fr.mem (Set.range y)
  · refine (if_pos hy).trans (Eq.trans ?_ (if_pos hy).symm)
    refine (congrArg _ (if_pos hy)).trans ?_
    refine Subtype.ext (funext fun g => (functorMap_comp₂ _ _ _ _).trans ?_)
    show _ = fm (𝒳.F n) (quotientTransition M (le_max_right i₀ i)).1 _
    congr 2
    exact Submodule.linearMap_qext _ rfl
  · exact (if_neg hy).trans (if_neg hy).symm
theorem fin_one (hOf : T.TwOf) (hLaw : T.TwLaw) (hNak : T.TowerNakayama) (D : ℕ) (hB : 𝒳.HasBoundedCohomology P 𝒜 ℬ D)
    [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A] (hI : 𝒳.I ≤ IsLocalRing.maximalIdeal A)
    (θ) (l : List A) : ∀ (M : ProfiniteCoefficientModule A P.Δ), (∀ x ∈ l, x ∈ IsLocalRing.maximalIdeal A) → IsTopologicallyNilpotentOn (IsLocalRing.maximalIdeal A) M →
    IsRegularSeqFiniteQuotient l M → ∀ j, IsFiniteUpToPower (𝒳.al σ) 1 (((𝒳.cy P 𝒜 ℬ M).cone θ).L U j) := by
  obtain ⟨o1, -, o3⟩ := hOf A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ D hB
  obtain ⟨-, -, -, -, lc, -⟩ := hLaw (fun n => MvPolynomial σ (R n)) U
  induction l with
  | nil =>
    rintro M - hM ⟨i, hi⟩ j
    have := ((cst 𝒳 P 𝒜 ℬ M i hi).cone θ).fin ((lc _ θ).1 (o1 M (nil_mono hI hM)).1) j
    exact TowerMultiplicationCone.finiteUpTo_one_of_finite _ _
  | cons x l ih =>
    rintro M hl hM ⟨-, hx, hr⟩ j
    have h0 := ih (filteredQuotientSMul M x) (fun y hy => hl y (List.mem_cons_of_mem _ hy)) (nil_quo hM _ _) hr j
    obtain ⟨δ, hδ⟩ := o3 M x θ (nil_mono hI hM) hx fun i => Submodule.le_comap_map _ _
    obtain ⟨r, y, hy⟩ := TowerMultiplicationCone.exists_generators_mod_ker_of_finiteUpTo_one (𝒳.al σ) (((𝒳.hom P 𝒜 ℬ (M := M) (N := filteredQuotientSMul M x) (Submodule.mkQ _)
      (fun _ _ => rfl) id monotone_id fun i => Submodule.le_comap_map _ _).cone θ).lm U j) h0
    refine hNak _ U A (𝒳.al σ) _ x j (hl x List.mem_cons_self) ((lc _ θ).1 (o1 M (nil_mono hI hM)).1)
      (fun y hy => (lc _ θ).2.2.2.1 _ ((o1 M (nil_mono hI hM)).2.2.2.2.1 y
        (nil_mono ((Ideal.span_singleton_le_iff_mem _).2 hy) hM))) ⟨r, y, fun z => ?_⟩
    obtain ⟨c, hc⟩ := hy z
    obtain ⟨w, hw⟩ := ((hδ j).1 _).1 hc
    exact ⟨c, w, by rw [← hw]; abel⟩
end
end MulConeFiniteness

theorem finM_holds : T.FinitenessAndCompactness := by
  intro hOf hLes hLaw hFin hNak _ A Γ 𝒢 σ Y _ _ _ _ U R _ 𝒳 P 𝒜 ℬ D hB _ _ _ M a ϖ v w k h e p l hk hp he hϖ hl hI hM
    ⟨tf, hr, S, hS, ha, hL⟩
  obtain ⟨o1, o2, -⟩ := hOf A Γ 𝒢 σ Y U R 𝒳 P 𝒜 ℬ D hB
  have n1 := MulConeFiniteness.nil_mono hI hM
  have n0 := MulConeFiniteness.nil_sub n1 S hS
  have n2 := MulConeFiniteness.nil_quo n1 S hS
  have ses := o2 (filteredSubmodule₂ M S hS) M (filteredQuotient₂ M S hS) S.subtype (fun _ _ => rfl) id monotone_id (fun _ => le_rfl) S.mkQ (fun _ _ => rfl)
    id monotone_id (fun i => Submodule.le_comap_map _ _) n0 n1 tendsto_id tendsto_id (Submodule.mkQ_surjective S)
    (LinearMap.exact_subtype_mkQ S) (fun i => ⟨i, le_rfl⟩) (fun i => ⟨i, le_rfl⟩)
  obtain ⟨Ψ, hΨ⟩ := UniformiserDivisibility₂.exists_hom 𝒳 P 𝒜 ℬ M S hS ϖ k a tf hr ha fun _ => le_rfl
  refine ⟨hFin _ U A (𝒳.al σ) _ _ _ _ _ Ψ (fun _ => MvPolynomial.X a) ϖ v k h e p w hk hp he hϖ ses (o1 _ n0).1 (o1 _ n1).1
    (o1 _ n2).1 (o1 _ n0).2.2.1 (o1 _ n1).2.2.1 (o1 _ n2).2.2.1
    (fun y hy => (o1 M n1).2.2.2.2.1 y (MulConeFiniteness.nil_mono ((Ideal.span_singleton_le_iff_mem _).2 hy) hM))
    (fun i => ?_) (MulConeFiniteness.fin_one 𝒳 P 𝒜 ℬ hOf hLaw hNak D hB hI _ l _ hl (MulConeFiniteness.nil_quo hM S hS) hL), ?_⟩
  · obtain ⟨i', h₁, h₂, H⟩ := hΨ i
    exact ⟨i', h₁, h₂, Eventually.of_forall H⟩
  · rintro rfl j
    obtain ⟨i, hi⟩ := hL
    have := (MulConeFiniteness.cst 𝒳 P 𝒜 ℬ _ i hi).fin (o1 _ n2).1 j
    obtain ⟨δ, -, hδ⟩ := hLes _ U _ _ _ _ _ ses (o1 _ n0).1 (o1 _ n1).1
      (o1 _ n2).1 (o1 _ n0).2.2.1 (o1 _ n1).2.2.1 (o1 _ n2).2.2.1
    exact TowerMultiplicationCone.cpt _ (Ψ.lm U j) _ _ _ (hδ j).1 (TowerMultiplicationCone.lm_rel _ Ψ (fun _ => MvPolynomial.X a) (𝒳.al σ ϖ ^ k) hΨ j)
end Classicality
end

end
