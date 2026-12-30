import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.ComplexRows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.MatrixExtensionChain

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

section

open Polynomial Finset

variable {C V : Type} [CommRing C] [AddCommGroup V] [Module C V] {m n : ℕ} {p : C[X]} {v : Fin m → V}

def band (p : C[X]) (j i : ℕ) : C := if i ≤ j then p.coeff (j - i) else 0

theorem coeff_zero_pow_smul_eq_zero_of_band (h : ∀ j, ∑ i : Fin m, band p j i • v i = 0) : p.coeff 0 ^ m • v = 0 := by
  suffices ∀ k : ℕ, ∀ i : Fin m, i.1 < k → p.coeff 0 ^ k • v i = 0 from funext fun i => this m i i.2
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    intro i l
    rw [← smul_zero (A := V) (p.coeff 0 ^ k), ← h i, smul_sum, Fintype.sum_eq_single i fun j n => ?_]
    · simp [band, pow_succ, mul_smul]
    · unfold band; split; exacts [by rw [smul_comm, ih j (by omega), smul_zero], by simp]

theorem mccoy_coeff_pow_smul_eq_zero (t : ℕ) (h : ∀ j, ∑ i : Fin m, band p j i • v i = 0) : p.coeff t ^ m ^ (t + 1) • v = 0 := by
  induction t generalizing p v with
  | zero => simpa using coeff_zero_pow_smul_eq_zero_of_band h
  | succ t ih =>
    have more {v : Fin m → V} (h : ∀ j, ∑ i : Fin m, band p j i • v i = 0) (c : C) (j) : ∑ i : Fin m, band p j i • (c • v) i = 0 := by simp [smul_comm _ c, ← smul_sum, h]
    suffices ∀ s, p.coeff 0 ^ s • v = 0 → (p.coeff (t + 1) ^ m ^ (t + 1)) ^ s • v = 0 by rw [pow_succ m, pow_mul, this m (coeff_zero_pow_smul_eq_zero_of_band h)]
    intro s; induction s generalizing v with
    | zero => simp
    | succ s next =>
      intro z
      replace z := (smul_comm ..).trans (next (more h (p.coeff 0)) (by rwa [smul_smul, ← pow_succ]))
      rw [pow_succ', mul_smul]
      replace h := more h ((p.coeff (t + 1) ^ m ^ (t + 1)) ^ s)
      generalize (p.coeff (t + 1) ^ m ^ (t + 1)) ^ s • v = w at z h
      rw [← coeff_divX]
      refine ih fun j => (sum_congr rfl fun i _ => ?_).trans (h (j + 1))
      unfold band; split_ifs
      exacts [by rw [coeff_divX, Nat.sub_add_comm ‹_›], by omega, by rw [zero_smul, show j + 1 - i = 0 by omega]; exact congrFun z.symm i, rfl]

theorem coeff_pow_smul_eq_zero_of_band_sum_eq_zero {r t : ℕ} (d : p.natDegree ≤ r) (l : m + r ≤ n) (k : t ≤ r) (h : ∀ j : Fin n, ∑ i : Fin m, band p j i • v i = 0) (i) :
    p.coeff t ^ (m + 1) ^ (r + 1) • v i = 0 := by
  obtain ⟨c, e⟩ := pow_dvd_pow (p.coeff t) (show m ^ (t + 1) ≤ (m + 1) ^ (r + 1) by gcongr <;> omega)
  rw [e, mul_comm, mul_smul, ← Pi.smul_apply _ v, mccoy_coeff_pow_smul_eq_zero t fun j => if u : j < n then h ⟨j, u⟩ else
    sum_eq_zero fun i _ => by simp [band, coeff_eq_zero_of_natDegree_lt (show p.natDegree < j - i by omega)]]; simp

theorem exists_sum_band_smul_eq_coeff_pow_smul {r t : ℕ} (d : p.natDegree ≤ r) (l : m + r ≤ n) (k : t ≤ r) (w : Fin m → V) :
    ∃ u : Fin n → V, ∀ i : Fin m, ∑ j : Fin n, band p j i • u j = p.coeff t ^ (m + 1) ^ (r + 1) • w i := by
  let U := Submodule.span C (.range fun (j : Fin n) (i : Fin m) => band p j i)
  have h := coeff_pow_smul_eq_zero_of_band_sum_eq_zero (v := fun i => U.mkQ (Pi.single i 1)) d l k fun j => by
    simp only [← map_smul, ← map_sum]
    exact (Submodule.Quotient.mk_eq_zero U).2 (Submodule.subset_span ⟨j, pi_eq_sum_univ' _⟩)
  choose γ e using fun i => (Submodule.mem_span_range_iff_exists_fun C).1 ((Submodule.Quotient.mk_eq_zero U).1 ((map_smul U.mkQ ..).trans (h i)))
  refine ⟨fun j => ∑ i, γ i j • w i, fun i => ?_⟩
  replace e k := congrFun (e k) i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm (γ ..)] at e
  simp only [smul_sum, smul_smul]; rw [sum_comm]; simp [← sum_smul, e, Pi.single_apply]

end

open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Finset Transport GenericFibreTheory.Rational ZeroObject
open Transport.Frame (rowModuleFunctor rowsOf irreg)
open Robustness.Ranks (cohMap)
open Language.Thick (coh)
open FormsAsCovers.Shear (tw sec)
open Hall.Angles.Regular (pow powMap powAdd powMul)
open Hall.Angles.Ordinary (Datum centralSectionMatrices action)
open Summit.Model (block block_apply)
open FormsAsCovers.Hall.Angles.Ordinary (pow_mem_of_noZero)
open FormsAsCovers.Summit.Transport (hrank_add_hrank_le)

variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] {r m n : ℕ} {𝔸 𝔸' : Axes 𝒜 r}
  {c g : G} {δ : ℝ}

variable [Module ℝ G]

abbrev powers (𝔸' : Axes 𝒜 r) (n : ℕ) {A : Language.Rich 𝔸} (am : IsAmple A (n • 𝔸'.h)) : Axes 𝒜 r :=
  am.axesOf (𝔸'.x · ^ n) (fun i => SetLike.pow_mem_graded n (𝔸'.mem i)) fun i y => (𝔸'.central i y).pow_left n

theorem same_trans {𝔸'' : Axes 𝒜 r} (s : Same 𝔸 𝔸') (t : Same 𝔸' 𝔸'') : Same 𝔸 𝔸'' :=
  ⟨fun i => pow_mem_of_noZero (𝔸.central i) (s.1 i) t.1, fun i => pow_mem_of_noZero (𝔸''.central i) (t.2 i) s.2⟩

theorem same_powers [s : Same 𝔸 𝔸'] (p : 0 < n) {A : Language.Rich 𝔸} (am : IsAmple A (n • 𝔸'.h)) : Same 𝔸 (powers 𝔸' n am) :=
  same_trans s ⟨fun i => ⟨n, Ideal.subset_span ⟨i, rfl⟩⟩, fun i => ⟨1, by rw [pow_one]; exact Ideal.pow_mem_of_mem _ (Ideal.subset_span (Set.mem_range_self i)) n p⟩⟩

theorem exists_multiplicationMatrix_nearly_injective [Same 𝔸 𝔸'] {A : Language.Rich 𝔸} (am : IsAmple A 𝔸'.h) (l : m + r ≤ n) : ∃ y : Fin n → Fin m → Subring.center B, (∀ j i, (y j i).1 ∈ 𝒜 𝔸'.h) ∧ ∀ (X : 𝔸.Mod Kᵐᵒᵖ) c δ,
    (∀ j : ℤ, j.natAbs ≤ (r + 1) * (m + 1) ^ (r + 1) + 1 → irreg X (c + j • 𝔸'.h) ≤ δ) →
    m * len ((coh 0 X).obj c) ≤ dm (block (rowsOf X) (fun _ => c) (fun _ => c + 𝔸'.h) fun j i => y j i).range + m * (2 ^ (r + 1) * (r + 2) * δ) ∧
    m * len ((coh 0 X).obj (c + 𝔸'.h)) ≤ dm (block (rowsOf X) (fun _ => c) (fun _ => c + 𝔸'.h) fun i j => y j i).range + m * (2 ^ (r + 1) * (r + 2) * δ) := by
  obtain ⟨p, d, mem, e⟩ : ∃ p : Polynomial (Subring.center B), p.natDegree ≤ r ∧ (∀ k, (p.coeff k).1 ∈ 𝒜 𝔸'.h) ∧ ∀ k : Fin (r + 1), p.coeff k = 𝔸'.cen k := by
    refine ⟨∑ k, .monomial k.1 (𝔸'.cen k), Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => (Polynomial.natDegree_monomial_le _).trans k.is_le, fun k => ?_,
      by simp [Polynomial.coeff_monomial, Fin.val_inj]⟩
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, AddSubmonoidClass.coe_finsetSum]
    exact sum_mem fun i _ => by split; exacts [𝔸'.mem i, zero_mem _]
  have deg (j i) : (band p j i).1 ∈ 𝒜 𝔸'.h := by unfold band; split; exacts [mem _, zero_mem _]
  refine ⟨(band p · ·), fun _ _ => deg .., fun X c δ near => ?_⟩
  have inj (k : Fin (r + 1)) {v} := coeff_pow_smul_eq_zero_of_band_sum_eq_zero (V := Whole (rowsOf X)) (v := v) d l k.is_le
  have sur (k : Fin (r + 1)) := exists_sum_band_smul_eq_coeff_pow_smul (V := Whole (rowsOf X)) d l k.is_le
  have pos : 0 < (m + 1) ^ (r + 1) := by positivity
  generalize (m + 1) ^ (r + 1) = E at *
  replace am : IsAmple A (E • 𝔸'.h) := Nat.cast_smul_eq_nsmul ℝ E 𝔸'.h ▸ am.smul (Nat.cast_pos.2 pos)
  have _ := same_powers pos am
  have top (a) : dm (⊤ : Submodule Kᵐᵒᵖ (Fin m → (rowsOf X).obj a)) = m * len ((coh 0 X).obj a) := by
    rw [← length_top_rowModule, dm, ← Submodule.pi_top .univ, ← Submodule.pi_univ_bot, ex_pi]; simp
  constructor
  · have small := (socle_le (powers 𝔸' E am).mem (z := (powers 𝔸' E am).cen) (⊤ : GradedSubmodules (rowsOf X)) c).trans (submoduleKoszulLength_rowsOf_le (𝔸' := powers 𝔸' E am) (η := δ) fun k _ => by
      exact (congrArg _ (show c + k • E • 𝔸'.h = _ by module)).trans_le (near (k * E : ℕ) (Nat.le_succ_of_le (Nat.mul_le_mul_right _ (by omega)))))
    grw [dim_range_eq_sub_dim_ker, top, ← small, sub_add, le_sub_self_iff, sub_nonpos, ← nsmul_eq_mul, ← Fin.sum_const, ← ex_pi, Submodule.pi_univ_bot]
    refine dim_submodule_mono fun v z i _ => ⟨trivial, (Submodule.mem_iInf _).2 fun k => Whole.of_injective ?_⟩
    refine (Whole.smul_of ((powers 𝔸' E am).mem k) rfl _).symm.trans (.trans ?_ (map_zero _).symm)
    refine (e k ▸ inj k (v := fun i => Whole.of _ c (v i)) (fun j => ?_) i : 𝔸'.cen k ^ E • _ = _)
    simp only [Subring.smul_def, Whole.smul_of (deg ..) rfl, ← map_sum]
    exact (congrArg _ ((block_apply ..).symm.trans (congrFun z j))).trans (map_zero _)
  · let W := ⨆ k, ((rowsOf X).act (c + 𝔸'.h - E • 𝔸'.h) (c + 𝔸'.h) (𝔸'.x k ^ E)).hom.range
    have small : ex ⊤ W ≤ 2 ^ (r + 1) * (r + 2) * δ := by
      have := top_le (e := E • 𝔸'.h) (powers 𝔸' E am).mem (z := (powers 𝔸' E am).cen) (⊤ : GradedSubmodules (rowsOf X)) (c + 𝔸'.h - (r + 1) • E • 𝔸'.h)
      rw [show c + 𝔸'.h - (r + 1) • E • 𝔸'.h + (r + 1 - 1) • E • 𝔸'.h = c + 𝔸'.h - E • 𝔸'.h by rw [Nat.add_sub_cancel]; module, sub_add_cancel] at this
      replace this := this W
      have z (k) : ex ((⊤ : GradedSubmodules (rowsOf X)).1 (c + 𝔸'.h - E • 𝔸'.h)) (W.comap ((rowsOf X).act _ _ ((powers 𝔸' E am).cen k)).hom) = 0 := Rk.real_eq_zero (LinearMap.range_le_iff_comap.1
        (le_iSup (fun k => ((rowsOf X).act (c + 𝔸'.h - E • 𝔸'.h) (c + 𝔸'.h) (𝔸'.x k ^ E)).hom.range) k)).ge
      rw [Fintype.sum_eq_zero _ z, add_zero] at this
      refine this.trans (submoduleKoszulLength_rowsOf_le (𝔸' := powers 𝔸' E am) fun k _ => ?_)
      exact (congrArg _ (show c + 𝔸'.h - (r + 1) • E • 𝔸'.h + k • E • 𝔸'.h = _ by module)).trans_le
        (near (1 + (k * E : ℕ) - ((r + 1) * E : ℕ)) (by have := Nat.mul_le_mul_right E (show k ≤ r + 1 by omega); omega))
    grw [← top, ← small, ← sub_le_iff_le_add', ← ex_of_le le_top, ← nsmul_eq_mul, ← Fin.sum_const, ← ex_pi, Submodule.pi_top]
    refine ex_mono le_rfl (Submodule.iSup_map_single.ge.trans (iSup_le fun i => Submodule.map_le_iff_le_comap.2 (iSup_le fun k => ?_)))
    rintro _ ⟨w, rfl⟩
    obtain ⟨u, h⟩ := sur k (Pi.single i (Whole.of _ _ w))
    refine ⟨fun j => Whole.row _ c (u j), funext fun j => (block_apply ..).trans ?_⟩
    replace h := congrArg (Whole.row _ (c + 𝔸'.h)) (h j)
    simp only [map_sum, Subring.smul_def, Whole.row_smul (deg ..) rfl, e] at h
    refine h.trans ((Whole.row_smul (e := E • 𝔸'.h) ((powers 𝔸' E am).mem k) (sub_add_cancel ..) _).trans ?_)
    rcases eq_or_ne j i with rfl | n
    · rw [Pi.single_eq_same, Whole.row_of, LinearMap.single_apply, Pi.single_eq_same]; rfl
    · rw [Pi.single_eq_of_ne n, LinearMap.single_apply, Pi.single_eq_of_ne n, map_zero, map_zero]

theorem exists_matrix {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [HasZeroObject 𝒞] [HasBinaryBiproducts 𝒞] {O O' : 𝒞} (s : Fin n → Fin m → (O ⟶ O')) :
    ∃ x : pow O m ⟶ pow O' n, ∀ (Ψ : 𝒞 ⥤ ModuleCat.{0} Kᵐᵒᵖ) [Ψ.Additive] (N : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)) {a b} (u : N.obj a ≅ Ψ.obj O) (u' : Ψ.obj O' ≅ N.obj b) (y : _ → _ → B),
      (∀ j i, u.hom ≫ Ψ.map (s j i) ≫ u'.hom = N.act a b (y j i)) → dm (Ψ.map x).hom.range = dm (block N (fun _ => a) (fun _ => b) y).range := by
  obtain ⟨ι, π, e, sum⟩ := exists_summands O m
  obtain ⟨ι', π', e', sum'⟩ := exists_summands O' n
  obtain ⟨x, entry⟩ : ∃ x, ∀ j i, ι i ≫ x ≫ π' j = s j i :=
    ⟨∑ j, ∑ i, π i ≫ s j i ≫ ι' j, by simp [Preadditive.sum_comp, Preadditive.comp_sum, reassoc_of% e, e', ite_comp, comp_ite]⟩
  refine ⟨x, fun Ψ _ N a b u u' y h => ?_⟩
  have all {A k} {ι : Fin k → (A ⟶ pow A k)} {π : Fin k → _} (h : ∑ j, π j ≫ ι j = 𝟙 _) (v) : ∑ j, Ψ.map (ι j) (Ψ.map (π j) v) = v := by simpa using congr((Ψ.map $h).hom v)
  let f : (Fin m → N.obj a) →ₗ[Kᵐᵒᵖ] Ψ.obj (pow O m) := ∑ i, (u.hom ≫ Ψ.map (ι i)).hom ∘ₗ .proj (φ := fun _ => N.obj a) i
  rw [← length_map_of_injective (f := .pi fun j => (Ψ.map (π' j) ≫ u'.hom).hom) fun v w z => (all sum' v).symm.trans
      ((sum_congr rfl fun j _ => congrArg _ (u'.toLinearEquiv.injective (congrFun z j))).trans (all sum' w)), ← LinearMap.range_comp,
    ← LinearMap.range_comp_of_range_eq_top (f := f) _ (LinearMap.range_eq_top.2 fun v => ⟨fun i => u.inv (Ψ.map (π i) v), by simpa [f] using all sum v⟩)]
  congr 2; refine LinearMap.ext fun v => funext fun j => ?_
  simp [f, ← h, ← entry]

variable [Algebra ℚ Kᵐᵒᵖ] (A : Language.Rich 𝔸)

instance additive_on (X : 𝔸.Mod Kᵐᵒᵖ) : Functor.Additive (D := 𝔸.Mod Kᵐᵒᵖ) ((action A.divisible Kᵐᵒᵖ).on X) := ⟨NatTrans.congr_app (onMod 𝔸 Kᵐᵒᵖ).map_add X⟩

def seedReach (r : ℕ) (d : Datum) : ℕ := (r + 1) * ((r + 1) * min d.a d.b + 1) ^ (r + 1) + 1

variable (K) in
structure IsFull (d : Datum) (n : ℕ) {U V : (centralSectionMatrices A.divisible).𝒞} (x : U ⟶ V) : Prop where
  left : Nonempty (U ≅ pow ((centralSectionMatrices A.divisible).O 0) (n * d.a))
  right : Nonempty (V ≅ pow ((centralSectionMatrices A.divisible).O d.η) (n * d.b))
  rank {X : 𝔸.Mod Kᵐᵒᵖ} {c g δ} : A.divisible.deg (1 * d.η) = g → (∀ j : ℤ, j.natAbs ≤ seedReach r d → irreg X (c + j • g) ≤ δ) →
    (n * min d.a d.b : ℕ) * (len ((coh 0 X).obj (if d.a < d.b then c else c + g)) - 2 ^ (r + 1) * (r + 2) * δ) ≤ RamanujanBound.rank ((cohMap (((action A.divisible Kᵐᵒᵖ).on X).map x)).app c)

theorem rank_block {U V U' V' : 𝔸.Mod Kᵐᵒᵖ} (i : U' ⟶ U) (f : U ⟶ V) (p : V ⟶ V') (c) : RamanujanBound.rank ((cohMap (i ≫ f ≫ p)).app c) ≤ RamanujanBound.rank ((cohMap f).app c) := by
  simp only [Robustness.Ranks.cohMap_comp, GrMod.comp_app]; exact (rank_comp_le_right ..).trans (rank_comp_le_left ..)

theorem isClosed_full (d : Datum) : Spans.IsClosed fun n _ _ x => IsFull K A d n x := by
  refine ⟨⟨by rw [zero_mul]; exact ⟨.refl _⟩, by rw [zero_mul]; exact ⟨.refl _⟩, fun _ _ => by simp⟩, fun {U V U' V' x x' m n} y h k => ⟨?_, ?_, fun {X c g δ} e l => ?_⟩,
    fun {U V U' V' x n} i j h => ⟨⟨i.symm ≪≫ h.left.some⟩, ⟨j.symm ≪≫ h.right.some⟩, fun {X c g δ} e l => (h.rank e l).trans ?_⟩⟩
  · rw [add_mul]; exact ⟨biprod.mapIso h.left.some k.left.some ≪≫ powAdd ..⟩
  · rw [add_mul]; exact ⟨biprod.mapIso h.right.some k.right.some ≪≫ powAdd ..⟩
  all_goals let Φ := (action A.divisible Kᵐᵒᵖ).on X
  · let z := Hall.Angles.Regular.block x y x'
    have u := rank_block (𝟙 _) (Φ.map (biprod.inr ≫ z)) (Φ.map biprod.snd) c; have v := rank_block (Φ.map biprod.inl) (Φ.map (z ≫ biprod.fst)) (𝟙 _) c
    rw [Category.id_comp, ← Φ.map_comp, show (biprod.inr ≫ z) ≫ biprod.snd = x' by simp [z]] at u
    rw [Category.comp_id, ← Φ.map_comp, show biprod.inl ≫ z ≫ biprod.fst = x by simp [z]] at v
    have w := hrank_add_hrank_le (z := (Φ.map biprod.inr).hom) (f := (Φ.map z).hom) (p := (Φ.map biprod.fst).hom)
      (congrArg (·.hom) (show Φ.map biprod.inr ≫ Φ.map z ≫ Φ.map biprod.fst = 0 by rw [← Φ.map_comp, ← Φ.map_comp, show biprod.inr ≫ z ≫ biprod.fst = 0 by simp [z]]; exact map_zero (@Functor.mapAddHom _ _ _ _ _ _ Φ (additive_on A X) _ _))) c 0
    change Large.hrank (Φ.map _ ≫ Φ.map z).hom c 0 + Large.hrank (Φ.map z ≫ Φ.map _).hom c 0 ≤ _ at w
    rw [← Φ.map_comp, ← Φ.map_comp, Robustness.Ranks.hrank_eq, Robustness.Ranks.hrank_eq, Robustness.Ranks.hrank_eq, ← ENNReal.ofReal_add (by simp) (by simp), ENNReal.ofReal_le_ofReal_iff (by simp)] at w
    rw [add_mul, Nat.cast_add, add_mul, add_comm]
    exact (add_le_add ((k.rank e l).trans u) ((h.rank e l).trans v)).trans w
  · convert rank_block (Φ.map i.hom) (Φ.map (i.inv ≫ x ≫ j.hom)) (Φ.map j.inv) c using 4
    rw [← Φ.map_comp, ← Φ.map_comp]; exact Φ.congr_map (by simp)

theorem exists_scalars {a : ℚ} (y : Fin n → Fin m → Subring.center B) (deg : ∀ j i, (y j i).1 ∈ 𝒜 (A.divisible.deg (1 * a))) :
    ∃ x : pow ((centralSectionMatrices A.divisible).O 0) m ⟶ pow ((centralSectionMatrices A.divisible).O a) n, ∀ (X : 𝔸.Mod Kᵐᵒᵖ) c, RamanujanBound.rank ((cohMap (((action A.divisible Kᵐᵒᵖ).on X).map x)).app c) =
      dm (block (rowsOf X) (fun _ => c) (fun _ => c + A.divisible.deg (1 * a)) fun j i => y j i).range := by
  have z : A.divisible.deg (1 * 0) = 0 := by simp
  let s (j i) : (⟨A.divisible.deg (1 * 0)⟩ : GenericFibreTheory.Rational.Deg 𝒜) ⟶ ⟨A.divisible.deg (1 * a)⟩ := ⟨y j i, show _ ∈ 𝒜 (A.divisible.deg (1 * a) - A.divisible.deg (1 * 0)) by rw [z, sub_zero]; exact deg j i⟩
  obtain ⟨x, h⟩ := exists_matrix (𝒜 := 𝒜) (K := K) (O := (centralSectionMatrices A.divisible).O 0) (O' := (centralSectionMatrices A.divisible).O a) fun j i => (Mat_.embedding _).map (s j i)
  refine ⟨x, fun X c => (length_range_rowModule_map ..).symm.trans ?_⟩
  obtain ⟨u, hu⟩ := Robustness.Ranks.exists_twist X (add_eq_left.2 z : c + _ = c)
  obtain ⟨v, hv⟩ := Robustness.Ranks.exists_twist X (rfl : c + A.divisible.deg (1 * a) = _)
  let F := (isFinite Kᵐᵒᵖ).ι ⋙ Transport.Frame.points Kᵐᵒᵖ
  have _ : ((action A.divisible Kᵐᵒᵖ).on X ⋙ Robustness.Ranks.At 𝔸 _ c ⋙ F).Additive :=
    ⟨((Robustness.Ranks.At 𝔸 _ c ⋙ F).congr_map (additive_on A X).map_add).trans (Functor.map_add _)⟩
  refine h ((action A.divisible Kᵐᵒᵖ).on X ⋙ Robustness.Ranks.At 𝔸 _ c ⋙ F) (rowsOf X) (F.mapIso ((Robustness.Ranks.At 𝔸 _ c).mapIso ((onModIso 𝔸 _ ⟨_⟩).app X) ≪≫ u).symm)
    (F.mapIso ((Robustness.Ranks.At 𝔸 _ c).mapIso ((onModIso 𝔸 _ ⟨_⟩).app X) ≪≫ v)) _ fun j i => ((_ ≫= (F.map_comp ..).symm).trans (F.map_comp ..).symm).trans (F.congr_map ?_)
  have k : sec 1 _ X ≫ (onModIso 𝔸 _ _).inv.app X ≫ ((onMod 𝔸 _).map ((Mat_.embedding _).map (s j i))).app X ≫ (onModIso 𝔸 _ _).hom.app X = sec (y j i) _ X :=
    ObjectProperty.hom_ext _ ((_ ≫= (((isFin _).ι.mapIso ((onModIso 𝔸 _ _).app X)).inv_comp_eq.2 (onModIso_comm (s j i) X))).trans
      ((𝔸.toTwist_comp (R := Kᵐᵒᵖ) (E := X.obj) (x := 1) (y := y j i) (a := A.divisible.deg (1 * 0)) (by rw [z]; exact SetLike.one_mem_graded 𝒜)).trans (by rw [one_mul (y j i)]; rfl)))
  have one : u.inv = (cohMap (sec 1 _ X)).app c := (u.comp_hom_eq_id.1 ((hu 1).trans (GrMod.act_one ..))).symm
  rw [← hv, ← k]; simp only [Robustness.Ranks.cohMap_comp, GrMod.comp_app, Iso.symm_hom, Iso.trans_inv, Iso.trans_hom, Category.assoc, one]; rfl

variable (K) in
def seeds (steps : List Datum) : Spans.Seeds (centralSectionMatrices A.divisible) where
  Fits d := d ∈ steps ∧ d.a ≠ d.b
  P d n _ _ x := IsFull K A d n x
  closed := isClosed_full A
  seed d ne := by
    suffices ∃ x : pow ((centralSectionMatrices A.divisible).O 0) ((r + 1) * d.a) ⟶ pow ((centralSectionMatrices A.divisible).O d.η) ((r + 1) * d.b), IsFull K A d (r + 1) x from
      this.elim fun _ h => ⟨r + 1, r.succ_pos, _, (isClosed_full A d).iso (powMul (.refl _) _).symm (powMul (.refl _) _).symm h⟩
    have am : IsAmple A (A.divisible.deg (1 * d.η)) := IsAmple.polar.smul (Rat.cast_pos.2 (mul_pos one_pos d.pos.1))
    obtain l | l := ne.2.lt_or_gt
    all_goals obtain ⟨y, deg, h⟩ := exists_multiplicationMatrix_nearly_injective (K := K) (𝔸 := 𝔸) (𝔸' := am.axes) am ((Nat.le_succ _).trans (Nat.mul_le_mul_left (r + 1) l))
    · obtain ⟨x, e⟩ := exists_scalars (K := K) A y deg
      refine ⟨x, ⟨.refl _⟩, ⟨.refl _⟩, fun {X c g δ} k n => ?_⟩
      subst k; rw [seedReach, min_eq_left l.le] at n
      rw [e, min_eq_left l.le, ite_eq_left l, mul_sub, sub_le_iff_le_add]; exact (h X c δ n).1
    · obtain ⟨x, e⟩ := exists_scalars (K := K) A (fun i j => y j i) fun i j => deg j i
      refine ⟨x, ⟨.refl _⟩, ⟨.refl _⟩, fun {X c g δ} k n => ?_⟩
      subst k; rw [seedReach, min_eq_right l.le] at n
      rw [e, min_eq_right l.le, ite_eq_right l.not_gt, mul_sub, sub_le_iff_le_add]; exact (h X c δ n).2

end FormsAsCovers.Summit.Products.Rough
