import Gln.GaussianModel.Varieties.Transfer.PascalLines
import Gln.GaussianModel.Varieties.Transfer.SolutionsAsKernel
import Gln.GaussianModel.Varieties.Fibre.ReductionModPrime
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Transfer
open MvPolynomial Filter Contract RamanujanBound MulOpposite Local.Value
open Jets (rlen)
open Fintype (card linearCombination linearCombination_apply)
open scoped Kronecker Matrix
variable {A Λ J α β β' : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Rational A] [Ring Λ] [Fintype J] [Fintype α] [Fintype β] [Fintype β']
  {S T : Blocks} {G : Local A}

theorem Presents.exists_cuts {B σ Ω Ω' : Type} [CommRing B] [Fintype Ω] [Fintype Ω'] {e : B →+* Qbar} (inj : Function.Injective e) {M : Set (σ →₀ ℕ)} {N} {q' : J → Matrix Ω' Ω' B}
    (h : Presents e M N q') (s : Ω → MvPolynomial σ B) (m : ∀ ω, s ω ∈ restrictSupport B M) (sp : ∀ m ∈ M, ∃ c, ∀ j, .map e (monomial m 1 - linearCombination B s c) ∈ N j) (j) :
    ∃ q : Matrix Ω Ω B, q * q = q ∧ Cuts (fun ω => .map e (s ω)) (N j) (q.map e) := by
  obtain ⟨s', m', sp', h⟩ := h
  obtain ⟨⟨y, hy⟩, h⟩ := h j
  obtain ⟨G, hG⟩ : ∃ G : Matrix Ω Ω' B, _ := Classical.skolem.1 fun ω => exists_coords sp' (m ω)
  obtain ⟨G', hG'⟩ : ∃ G : Matrix Ω' Ω B, _ := Classical.skolem.1 fun ω => exists_coords sp (m' ω)
  have near (x) : linearCombination Qbar (fun ω => (s ω).map e) (x - x ᵥ* (G * q' j * y * G').map e) ∈ N j := by
    have a := (h (x ᵥ* G.map e - x ᵥ* (G * q' j * y).map e)).1 (by simp only [Matrix.sub_vecMul, Matrix.vecMul_vecMul, ← Matrix.map_mul, Matrix.mul_assoc G, hy, sub_self])
    simpa using add_mem (add_mem (combination_sub (G := G) (hG · j) x) a) (combination_sub (G := G') (hG' · j) (x ᵥ* (G * q' j * y).map e))
  have cut : Cuts (fun ω => (s ω).map e) (N j) ((G * q' j * y * G').map e) := fun x => ⟨fun z => by simpa only [z, sub_zero] using near x, fun m => by
    simp [← Matrix.vecMul_vecMul, (h _).2 ((Submodule.sub_mem_iff_right _ m).1 (combination_sub (G := G) (hG · j) x))]⟩
  exact ⟨_, eq_of_vecMul inj fun x => by rw [Matrix.map_mul, ← Matrix.vecMul_vecMul, eq_comm, ← sub_eq_zero, ← Matrix.sub_vecMul]; exact (cut _).2 (near x), cut⟩

attribute [local instance] MvPolynomial.gradedAlgebra weightedGradedAlgebra in
theorem component_mark {m : S.Mark} {u F} (h : F ∈ m.ideal u) (g : S.ι → ℤ) : weightedHomogeneousComponent (fun s : S.Var => Pi.single s.1 1) g F ∈ m.ideal u := by
  rw [← weightedDecomposition.decompose'_apply]
  refine Ideal.IsHomogeneous.iSup (𝒜 := weightedHomogeneousSubmodule Qbar _) (fun k => ?_) g h
  have hom {f} (h : f ∈ (m k).ideal (u k)) (n) : homogeneousComponent n f ∈ (m k).ideal (u k) := Factor.Mark.mem_ideal.2 fun j => (Factor.Mark.mem_ideal.1 h j).imp fun r h => by
    let H : Submonoid (Ideal _) := ⟨⟨{I | I.IsHomogeneous (homogeneousSubmodule (S.factor k).Var Qbar)}, .mul⟩, by simp [Ideal.IsHomogeneous.top]⟩
    rw [← component_mul (isHomogeneous_X_pow j r), ← decomposition.decompose'_apply]
    exact Ideal.IsHomogeneous.sup (H.list_prod_mem (List.forall_mem_map.2 fun _ _ => H.pow_mem (Ideal.homogeneous_span _ _ fun _ h => h.2) _))
      (Ideal.homogeneous_span _ _ (Set.forall_mem_image.2 fun f h => (Factor.homogeneous _ h).imp fun _ h => h.map _)) _ h
  refine (Ideal.IsHomogeneous.iff_eq _ _).2 ((Ideal.toIdeal_homogeneousCore_le ..).antisymm (Ideal.map_le_iff_le_comap.2 fun f h => ?_))
  rw [← sum_homogeneousComponent f]
  exact sum_mem fun n _ => Ideal.mem_homogeneousCore_of_homogeneous_of_mem
    ⟨_, by rw [rename_eq_aeval]; exact Blocks.aeval_mem_forms (homogeneousComponent_isHomogeneous n f)⟩ (Ideal.mem_map_of_mem _ (hom h n))

variable (B : Subalgebra A Qbar) [Module.Finite A B]

def parts {B : Subalgebra A Qbar} [Module.Finite A B] (𝔣 : G.Frame) [G.Has 𝔣] (q : ∀ i, Matrix (β × 𝔣.w i) (β × 𝔣.w i) B) : Matrix β β G.Oᵐᵒᵖ :=
  .of fun b c => wideHom 𝔣 B fun i => (q i).submatrix (b, ·) (c, ·)

variable (β) in
def Covers (𝔣 : G.Frame) [G.Has 𝔣] (g : G.I → S.ι → ℤ) (I : G.I → ∀ k, J → Ideal (MvPolynomial (S.factor k).Var Qbar)) (Q M : G.Value Λ) (N : Submodule Λ Q)
    (N₀ : J → Submodule Λ Q) (top : Submodule Λ M) (mark : J → Submodule Λ M) : Prop := ∃ (q : ∀ i, J → Matrix (β × 𝔣.w i) (β × 𝔣.w i) B) (P : (β → Q) →ₗ[Λ] M),
  (∀ i, Like B.val.toRingHom (g i) (I i) (q i)) ∧ (Submodule.pi .univ fun _ => N).map P = top ∧ (∀ z x, M.op z (P x) = P fun b => Q.op (𝔣.shift z) (x b)) ∧
    ∀ j x, P x ∈ mark j ↔ ∀ b, rows Q (parts 𝔣 (q · j)) x b ∈ N₀ j

section
variable (X : Variety A) [e : Embedded X S]

def topAt (L : Layout S G) (Q : G.Value Λ) (N : Submodule Λ Q) (d : S.ι → ℕ) : Submodule Λ (L.sec X Q) :=
  Q.sub _ _ _ N ⊓ Q.part _ _ fun i => X.deg (e.degree fun k => d k * L.u i k)

theorem bar_map (f : S.Poly A) : e.bar (f.map (algebraMap A Qbar)) = 1 ⊗ₜ e.reduce f :=
  congr($(algHom_ext (f := (e.bar.restrictScalars A).comp (mapAlgHom (Algebra.ofId A Qbar))) (g := Algebra.TensorProduct.includeRight.comp e.reduce) (by simp [Embedded.bar])) f)

theorem bar_surjective : Function.Surjective e.bar := fun x => x.inductionOn (motive := fun x => ∃ f, e.bar f = x)
  (fun c => e.surjective.forall.2 fun f => ⟨c • f.map (algebraMap A Qbar), by simp [bar_map, TensorProduct.smul_tmul']⟩) fun _ _ ⟨a, x⟩ ⟨b, y⟩ => ⟨a + b, by simp [x, y]⟩

variable [Jets.Base X]

theorem exists_vectors (d : S.ι → ℕ) : ∃ n : ℕ, ∀ {G : Local A} (L : Layout S G),
    ∃ (v : Fin (n + 1) → Vec (fun _ => X.A) L.frame (e.bounds L.u)) (l : ∀ i, Fin (n + 1) × L.frame.w i → Module.Dual A X.A), ∀ i,
      (∀ b u, (v b).1 i u ∈ X.deg (e.degree fun k => d k * L.u i k)) ∧
        ∀ g, ∀ p ∈ X.deg (e.degree g), ∑ ω, l i ω p • (v ω.1).1 i ω.2 = if (fun k => d k * L.u i k : S.ι → ℤ) = g then p else 0 := by
  classical
  obtain ⟨C, h⟩ := Jets.exists_basis X (Finset.univ.sup d)
  refine ⟨⌊C⌋₊, fun {G} L => ?_⟩
  have le (i k) : (d k * L.u i k : ℤ) ≤ (Finset.univ.sup d : ℕ) * L.u i k := by gcongr; exact Finset.le_sup (Finset.mem_univ k)
  choose β b small using fun i => h _ (L.pos i) _ (le i)
  have ι (i) : β i ↪ Fin (⌊C⌋₊ + 1) × L.frame.w i := (Function.Embedding.nonempty_of_card_le (by
    rify; grw [small, ← L.card, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, ← Nat.lt_succ_floor])).some
  have mem (i ω) : (ι i).1.extend (fun k => (b i k).1) 0 ω ∈ X.deg (e.degree fun k => d k * L.u i k) := by unfold Function.extend; split_ifs <;> simp
  refine ⟨fun c => ⟨fun i u => (ι i).1.extend (fun k => (b i k).1) 0 (c, u), fun K ⟨g, D, l, k⟩ => ?_⟩,
    fun i => (ι i).1.extend (fun k => (b i).coord k ∘ₗ (X.O.proj _).codRestrict _ (X.O.proj_mem _)) 0, fun i => ⟨fun _ _ => mem .., fun g p m => ?_⟩⟩
  · obtain ⟨C, h⟩ := Jets.exists_basis X (D + Finset.univ.sup d)
    choose β' b' l using fun i => h _ (L.pos i) (g i + fun k => (d k * L.u i k : ℤ)) fun k => by simpa [add_mul] using add_le_add (l i k) (le i k)
    refine small_of_card (fun i k => (b' i k).1) (C := C) (by simpa [L.card]) ?_
    rintro i _ ⟨t, m, j, rfl⟩
    exact (Submodule.mem_span_range_iff_exists_fun A).2 (((b' i).mem_submodule_iff'.1 (X.mul_mem (k i m) (mem ..) (by simp))).imp fun _ => .symm)
  refine ((Fintype.sum_of_injective _ (ι i).2 _ _ (fun ω h => by simp [Function.extend_apply' _ _ _ h, -Function.Embedding.toFun_eq_coe]) fun k => ?_).symm.trans
    ((Submodule.coe_sum ..).symm.trans (congrArg Subtype.val ((b i).sum_repr ⟨_, X.O.proj_mem _ p⟩)))).trans ?_
  · simp only [(ι i).2.extend_apply]; rfl
  split_ifs with h
  exacts [X.O.proj_of_mem (h ▸ m), X.O.proj_of_ne m (e.degree.injective.ne (Ne.symm h))]

omit [Jets.Base X] in
theorem coords_bar {Ω : Type} [Fintype Ω] {g} {s : Ω → S.Poly A} {l : Ω → Module.Dual A X.A}
    (sum : ∀ g', ∀ p ∈ X.deg (e.degree g'), ∑ ω, l ω p • e.reduce (s ω) = if g = g' then p else 0) (F : S.Poly Qbar) :
    linearCombination Qbar (fun ω => (s ω).map (algebraMap A Qbar)) (fun ω => (l ω).baseChange Qbar (e.bar F)) -
      weightedHomogeneousComponent (fun s : S.Var => Pi.single s.1 1) g F ∈ S.ideal Qbar := by
  suffices ⊤ ≤ ((S.ideal Qbar).restrictScalars Qbar).comap (linearCombination Qbar (fun ω => (s ω).map (algebraMap A Qbar)) ∘ₗ (.pi fun ω => (l ω).baseChange Qbar) ∘ₗ
    e.bar.toLinearMap - weightedHomogeneousComponent (fun s : S.Var => Pi.single s.1 1) g) from this trivial
  rw [← (basisMonomials S.Var Qbar).span_eq, Submodule.span_le]
  rintro _ ⟨μ, rfl⟩
  have hom (R : Type) [CommRing R] := isWeightedHomogeneous_monomial (R := R) (fun s : S.Var => (Pi.single s.1 1 : S.ι → ℤ)) μ 1 rfl
  have := Blocks.map_ideal.le (Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap A Qbar)) (e.reduce_eq_zero (f := ∑ ω, l ω (e.reduce (monomial μ 1)) • s ω -
    if g = _ then monomial μ 1 else 0).1 (by simpa [sub_eq_zero, apply_ite e.reduce] using sum _ _ (e.reduce_mem (hom A)))))
  simpa [linearCombination_apply, show e.bar (monomial μ 1) = _ by simpa using bar_map X (monomial μ 1), weightedHomogeneousComponent_of_mem (hom Qbar),
    apply_ite (MvPolynomial.map _), Algebra.smul_def] using this

omit e [Jets.Base X] in
theorem exists_like {B Ω : Type} [CommRing B] [Algebra A B] (ι : B →ₐ[A] Qbar) (inj : Function.Injective ι.toRingHom) [Fintype Ω]
    {g : S.ι → ℤ} {s : Ω → S.Poly A} {m : J → S.Mark} {u : S.ι → ℕ} (ms : ∀ ω, s ω ∈ S.forms A g) (sp : ∀ f ∈ S.forms A g, ∃ c : Ω → A,
      linearCombination Qbar (fun ω => (s ω).map (algebraMap A Qbar)) (algebraMap A Qbar <| c ·) - f.map (algebraMap A Qbar) ∈ S.ideal Qbar)
    (pres : ∀ k, ∃ (c : ℕ) (q : J → Matrix (Fin c) _ B), Presents ι.toRingHom (degrees _ (g k)) (fun j => (m j k).ideal (u k)) q) :
    ∃ q : J → Matrix Ω Ω B, Like ι.toRingHom g (fun k j => (m j k).ideal (u k)) q ∧ ∀ j, q j * q j = q j ∧
      ∀ x, x ᵥ* (q j).map ι = 0 ↔ linearCombination Qbar (fun ω => (s ω).map (algebraMap A Qbar)) x ∈ (m j).ideal u := by
  choose _ q₀ pres using pres
  obtain ⟨s', ms', up⟩ : ∃ s' : Ω → S.Poly B, (∀ ω, s' ω ∈ restrictSupport B (monomials S g)) ∧ ∀ ω, (s' ω).map ι.toRingHom = (s ω).map (algebraMap A Qbar) :=
    ⟨_, fun ω => map_mem_support (algebraMap A B) (forms_eq.le (ms ω)), fun _ => by rw [MvPolynomial.map_map, ← ι.comp_algebraMap]; rfl⟩
  have sp' (μ) (h : μ ∈ monomials S g) : ∃ c, ∀ j, MvPolynomial.map ι.toRingHom (monomial μ 1 - linearCombination B s' c) ∈ (m j).ideal u := by
    obtain ⟨c, h⟩ := sp (monomial μ 1) (by rw [forms_eq]; simpa)
    refine ⟨(algebraMap A B <| c ·), fun j => Blocks.Mark.le_ideal ?_⟩
    simp only [map_sub, map_combination, up]; simpa using neg_mem h
  choose q idem cut using (show Presents _ (monomials S g) (fun j => (m j).ideal u) _ from Presents.kron pres).exists_cuts inj _ ms' sp'
  exact ⟨q, Presents.like inj ⟨_, ms', sp', fun j => ⟨⟨q j, by simp [idem]⟩, cut j⟩⟩, fun j => ⟨idem j, by simpa only [up] using! cut j⟩⟩

omit [Jets.Base X] in
theorem sum_mem_mark (L : Layout S G) {Q : G.Value Λ} {N} (whole : Q.Whole N) {m : S.Mark} {g : G.I → S.ι → ℤ} {v : β → Vec (fun _ => X.A) L.frame (e.bounds L.u)}
    {l : ∀ i, β × L.frame.w i → Module.Dual A X.A} {s : ∀ i, β × L.frame.w i → S.Poly A} {q : ∀ i, Matrix (β × L.frame.w i) _ B} (hs : ∀ i ω, e.reduce (s i ω) = (v ω.1).1 i ω.2)
    (ms : ∀ i ω, s i ω ∈ S.forms A (g i)) (sum : ∀ i g', ∀ p ∈ X.deg (e.degree g'), ∑ ω, l i ω p • e.reduce (s i ω) = if g i = g' then p else 0) (idem : ∀ i, q i * q i = q i)
    (cut : ∀ i x, x ᵥ* (q i).map B.val = 0 ↔ linearCombination Qbar (fun ω => (s i ω).map (algebraMap A Qbar)) x ∈ (m.turn L.conj).ideal (L.u i)) (x : β → Q) :
    ∑ b, Q.pure (v b) (x b) ∈ L.mark X Q N m ↔ ∀ b, rows Q (parts L.frame q) x b ∈ N := by
  classical
  have key (i) := coords_bar X (sum i)
  have val {r} (ω : Fin r → Qbar) (c : Fin r → _) : ∑ k, Q.scalar (ω k) (Q.eval (c k) (∑ b, Q.pure (v b) (x b))) =
      ∑ b, Q.op (∑ k, ω k • G.mat L.frame (pair (c k) (v b).1)) (x b) := by
    simp [scalar, Algebra.smul_def]; exact Finset.sum_comm
  refine mem_mark.trans ?_
  simp only [val, SetLike.mem_coe, Ideal.mem_map_iff_of_surjective _ (bar_surjective X), forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  clear val
  refine ⟨fun h b => ?_, fun h r ω c z => ?_⟩
  · obtain ⟨r, ω, c, hc⟩ := exists_parts B
    have comb (i u) (y : _ → Qbar) : ∑ k, ω k * ∑ o, algebraMap A Qbar (c (q i o (b, u)) k) * y o = (y ᵥ* (q i).map B.val) (b, u) := by
      simp only [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]; simp only [← Finset.sum_mul, hc]; exact dotProduct_comm ..
    convert h r ω (fun k i u => ∑ o, c (q i o (b, u)) k • l i o) fun i u F h => Eq.trans ?_ ((comb i u _).trans
      congr($((cut i _).2 ((Submodule.sub_mem_iff_left _ (component_mark h _)).1 (Blocks.Mark.le_ideal (key i F)))) (b, u))) using 1
    · rw [rows_apply]
      refine Finset.sum_congr rfl fun a _ => congrArg (Q.op ·.unop (x a)) (eq_of_pairs (wide_mem L.frame fun i => (q i).submatrix (a, ·) (b, ·))
        (sum_mem_pairs L.frame ω fun k => pair (fun i u => ∑ o, c (q i o (b, u)) k • l i o) (v a).1) (.of_forall fun i => Matrix.ext fun p u => ?_))
      have := (cut i ((fun o => algebraMap A Qbar (l i o (e.reduce (s i (a, p))))) - Pi.single (a, p) 1)).2 (Blocks.Mark.le_ideal (by
        simpa [bar_map, Algebra.smul_def, weightedHomogeneousComponent_of_mem (forms_eq.ge (map_mem_support (algebraMap A Qbar) (forms_eq.le (ms i (a, p)))))] using
          key i ((s i (a, p)).map (algebraMap A Qbar))))
      rw [Matrix.sub_vecMul, sub_eq_zero] at this
      simpa [pair, hs] using ((comb i u _).trans congr($this (b, u))).symm
    · simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Algebra.smul_def]
  convert sum_mem (t := .univ) fun b _ => whole (∑ k, ω k • G.mat L.frame (pair (c k) (v b).1)) _ (h b) using 1
  simp only [rows_apply, map_sum (Q.op _), ← Module.End.mul_apply, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := eq_of_pairs (sum_mem_pairs L.frame ω fun k => pair (c k) (v a).1) (sum_mem (t := .univ) fun b _ =>
    mul_mem (wide_mem _ fun i => (q i).submatrix (a, ·) (b, ·)) (sum_mem_pairs L.frame ω fun k => pair (c k) (v b).1)) (.of_forall fun i => Matrix.ext fun p u => by
      have := z i u _ ((cut i (Pi.single (a, p) 1 - Pi.single (a, p) 1 ᵥ* (q i).map B.val.toRingHom)).1 (by
        rw [Matrix.sub_vecMul, Matrix.vecMul_vecMul, sub_eq_zero]; exact congrArg _ (congr(($(idem i)).map B.val.toRingHom).symm.trans Matrix.map_mul)))
      obtain ⟨φ, hφ⟩ : ∃ φ : S.Poly Qbar →ₗ[Qbar] Qbar, ∀ F, ∑ k, ω k * (c k i u).baseChange Qbar (e.bar F) = φ F :=
        ⟨∑ k, ω k • (c k i u).baseChange Qbar ∘ₗ e.bar.toLinearMap, by simp⟩
      rw [hφ, map_sub, map_sub, sub_eq_zero, Fintype.linearCombination_apply_single, Matrix.single_one_vecMul, linearCombination_apply, map_sum] at this
      simp only [map_smul] at this
      simpa [← hφ, bar_map, hs, Prod.fst_sum, Matrix.sum_apply, Matrix.mul_apply, pair, Fintype.sum_prod_type, Algebra.smul_def] using this)
  rw [← LinearMap.sum_apply, ← map_sum]
  exact congrArg (Q.op · (x a)) (congr(($this).unop).trans (by rw [Prod.snd_sum, Finset.unop_sum]; rfl))

theorem exists_covers (d : S.ι → ℕ) : ∃ n : ℕ, ∀ {G : Local A} (L : Layout S G) {Λ : Type} [Ring Λ] {Q : G.Value Λ} {N} {N₀ : J → _} (m : J → S.Mark), Q.Whole N → (∀ j, Q.Whole (N₀ j)) →
    (∀ i k, ∃ (c : ℕ) (q : J → Matrix (Fin c) _ B), Presents B.val.toRingHom (degrees _ (d k * L.u i k)) (fun j => ((m j).turn L.conj k).ideal (L.u i k)) q) →
      Covers (Fin (n + 1)) B L.frame (fun i k => d k * L.u i k) (fun i k j => ((m j).turn L.conj k).ideal (L.u i k)) Q (L.sec X Q).toValue N N₀ (topAt X L Q N d)
        fun j => L.mark X Q (N₀ j) (m j) := by
  refine (exists_vectors X d).imp fun n h {G} L Λ _ Q N N₀ m whole whole₀ pres => ?_
  obtain ⟨v, l, h⟩ := h L
  choose mem sum using h
  choose s ms hs using fun i (ω : _ × _) => (e.deg_eq _).le (mem i ω.1 ω.2)
  replace hs (i ω) : e.reduce (s i ω) = _ := hs i ω
  have sum' := sum
  simp only [← hs] at sum'
  choose q like idem cut using fun i => exists_like B.val Subtype.val_injective (ms i) (fun f h => ⟨(l i · (e.reduce f)), by
    simpa [bar_map, Algebra.smul_def, weightedHomogeneousComponent_of_mem (forms_eq.ge (map_mem_support (algebraMap A Qbar) (forms_eq.le h)))] using
      coords_bar X (sum' i) (f.map (algebraMap A Qbar))⟩) (pres i)
  obtain ⟨P, hP⟩ : ∃ P : (Fin (n + 1) → Q) →ₗ[Λ] L.sec X Q, ∀ x, P x = ∑ b, Q.pure (v b) (x b) := ⟨∑ b, Q.pure (v b) ∘ₗ .proj b, by simp⟩
  refine ⟨q, P, like, ?_, fun z x => by simp [hP, op_pure], fun j x => hP x ▸ sum_mem_mark B X L (whole₀ j) hs ms sum' (idem · j) (cut · j) x⟩
  refine le_antisymm (fun _ ⟨x, h, e⟩ => e ▸ hP x ▸ sum_mem fun b _ => pure_mem whole.stable (h b trivial) fun i u => Submodule.subset_span (mem i b u))
    fun t h => ⟨fun b => Q.eval (fun i u => l i (b, u)) t, fun b _ => mem_sub.1 h.1 _, Tens.ext fun c => ?_⟩
  simpa [hP] using eval_rel h.2 (fun b => pair c (v b).1) (fun b i u => l i (b, u)) c (.of_forall fun i u p h => by
    simpa [pair, Fintype.sum_prod_type, mul_comm] using congrArg (c i u) (sum i _ p h))

end

variable {B} {𝔣 𝔤 : G.Frame} [G.Has 𝔣] [G.Has 𝔤] {Q M M' : G.Value Λ} {N : Submodule Λ Q} {top : Submodule Λ M} {mark : J → Submodule Λ M}

theorem Below.prod {R ι κ ι' κ' : Type} [CommRing R] [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] {p : J → Matrix ι ι R} {q : J → Matrix κ κ R} {p' : J → Matrix ι' ι' R}
    {q' : J → Matrix κ' κ' R} : Below 0 p p' → Below 0 q q' → Below 0 (fun j => p j ⊗ₖ q j) fun j => p' j ⊗ₖ q' j := fun ⟨G, h⟩ ⟨G', h'⟩ => ⟨G ⊗ₖ G', fun j => by
  obtain ⟨H, a⟩ := h j; obtain ⟨H', b⟩ := h' j
  use H ⊗ₖ H'
  convert (a.kronecker (Small.card (A := q j))).add ((Small.card (A := G * p' j * H)).kronecker b) using 1
  · simp
  · simp only [← Matrix.mul_kronecker_mul]; ext; simp; ring⟩

theorem Covers.prod {g : G.I → (S.prod T).ι → ℤ} {I : G.I → ∀ k, J → Ideal (MvPolynomial ((S.prod T).factor k).Var Qbar)} {top' mark'} :
    Covers (S := S) β B 𝔣 (g · <| .inl ·) (I · <| .inl ·) Q M N ⊥ top mark → Covers (S := T) β' B 𝔤 (g · <| .inr ·) (I · <| .inr ·) M M' top mark top' mark' →
      Covers (β × β') B (𝔣.mul 𝔤) g I Q M' N ⊥ top' mark' := by
  rintro ⟨q, P, like, onto, op, cut⟩ ⟨q', P', like', onto', op', cut'⟩
  let e (i) := Equiv.prodProdProdComm β β' (𝔣.w i) (𝔤.w i)
  let R : (β × β' → Q) →ₗ[Λ] β' → M := .pi fun c => P ∘ₗ .funLeft Λ Q (·, c)
  have hR (x) : R x = fun c => P (x ⟨·, c⟩) := rfl
  refine ⟨fun i j => (q i j ⊗ₖ q' i j).submatrix (e i) (e i), P' ∘ₗ R, fun i d h => ?_, ?_, fun z x => by simp [hR, op, op'], fun j x => (cut' j _).trans ?_⟩
  · have a := like i (d <| .inl ·) (h <| .inl ·)
    have b := like' i (d <| .inr ·) (h <| .inr ·)
    let s := Equiv.sumPiEquivProdPi fun k : S.ι ⊕ T.ι => Fin (d k).1
    exact ⟨((a.1.prod b.1).left (.of_eq (e i) (e i) fun _ _ _ => rfl)).right (.of_eq s.symm s.symm fun _ _ _ => Eq.symm (Fintype.prod_sum_type _)),
      ((a.2.prod b.2).left (.of_eq s s fun _ _ _ => Fintype.prod_sum_type _)).right (.of_eq (e i).symm (e i).symm fun _ _ _ => rfl)⟩
  · rw [Submodule.map_comp, ← onto', ← onto]
    refine congrArg _ (le_antisymm (fun _ ⟨x, h, e⟩ c _ => e ▸ ⟨_, fun b _ => h (b, c) trivial, rfl⟩) fun y h => ?_)
    choose x m e using fun c => h c trivial
    exact ⟨fun p => x p.2 p.1, fun p => m p.2 p.1, _root_.funext e⟩
  rw [Prod.forall, forall_comm]
  refine forall_congr' fun c => ?_
  simp only [rows_apply M, hR, op, ← map_sum, cut]
  refine forall_congr' fun b => iff_of_eq (congrArg (· ∈ _) ?_)
  simp only [rows_apply, Fintype.sum_prod_type, Finset.sum_apply, map_sum, ← Module.End.mul_apply, ← map_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => congrArg (Q.op ·.unop _)
    ((wideHom_kronecker (fun i => (q i j).submatrix (a, ·) (b, ·)) fun i => (q' i j).submatrix (a', ·) (c, ·)).trans (wideHom_shift ..)).symm

theorem commute_coef (m) (c : G.Coef) : Commute (wideHom 𝔣 B m) (coef c) := by have := wideHom_shift m c.unop.1; rwa [Local.coefs.shift] at this

theorem Covers.finLen [BigLength Λ] [FinLen Λ N] {g : G.I → S.ι → ℤ} {I N₀} : Covers β B 𝔣 g I Q M N N₀ top mark → FinLen Λ top ∧ rlen Λ top ≤ card β * rlen Λ N := by
  rintro ⟨_, P, -, rfl, -⟩
  exact ⟨inferInstance, (ENNReal.toReal_mono (GaussianVarieties.Fibre.FinLen.out (Λ := Λ)) (moduleLength_map_le ..)).trans ((realLength_pi _).le.trans (by simp))⟩

theorem Covers.rank [BigLength Λ] [FinLen Λ N] {g : G.I → S.ι → ℤ} {I} (h : Covers β B 𝔣 g I Q M N ⊥ top mark) (f : J → α → G.Coef) :
    ∃ q : ∀ i, J → Matrix (β × 𝔣.w i) (β × 𝔣.w i) B, (∀ i, Like B.val.toRingHom (g i) (I i) (q i)) ∧
      card α * rlen Λ top - rlen Λ (M.sol mark (.range fun j => (j, f j)) top) =
        rankOn Q N (.of fun (p : α × β) (c : J × β) => parts 𝔣 (q · c.1) p.2 c.2 * coef (f c.1 p.1)) := by
  have := h.finLen.1
  obtain ⟨q, P, like, onto, op, cut⟩ := h
  refine ⟨q, like, ?_⟩
  have a : (Submodule.pi .univ fun _ : α × β => N).map (.pi fun a => P ∘ₗ .funLeft Λ Q (a, ·)) = .pi .univ fun _ => top := by
    refine onto ▸ le_antisymm (fun _ ⟨x, h, e⟩ c _ => e ▸ ⟨_, fun b _ => h (c, b) trivial, rfl⟩) fun y h => ?_
    choose x m e using fun c => h c trivial
    exact ⟨x.uncurry, fun p => m p.1 p.2, _root_.funext e⟩
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const, ← realLength_pi fun _ => top, Local.Value.sol, ← exc_eq_rlen_sub_rlen_inf, ← a, ← lengthExcess_comap, exc_eq_rlen_sub_rlen_inf, rankOn, sub_eq_iff_eq_add]
  refine ((rlen_eq_rlen_inf_ker_add_rlen_map _ _).trans (add_comm ..)).trans (congrArg (fun V : Submodule Λ (α × β → Q) => _ + rlen Λ ↥(Submodule.pi .univ (fun _ => N) ⊓ V))
    (Submodule.ext fun x => ?_))
  simp only [iInf_range, Submodule.mem_comap, Submodule.mem_iInf, form_apply, LinearMap.pi_apply, LinearMap.comp_apply, op, ← map_sum, cut]
  simp [funext_iff, rows_apply, Fintype.sum_prod_type_right, parts, (commute_coef ..).eq, Local.coefs.shift]; rfl

end GaussianVarieties.Transfer
