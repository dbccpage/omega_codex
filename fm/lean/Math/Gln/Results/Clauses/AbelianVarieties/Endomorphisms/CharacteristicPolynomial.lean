import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonObj Matrix Polynomial

namespace EndomorphismCharpoly

theorem norm_card (ℓ : ℕ) [Fact ℓ.Prime] {M : Type} [Group M] (hc : ∀ a b : M, a * b = b * a) (K : Subgroup M) [Finite K] :
    ‖(Nat.card K : ℚ_[ℓ])‖ = ‖(Nat.card {y : M // y ∈ K ∧ ∃ m : ℕ, y ^ ℓ ^ m = 1} : ℚ_[ℓ])‖ := by
  let Q : Subgroup K :=
    { carrier := {y | ∃ m : ℕ, y ^ ℓ ^ m = 1}
      one_mem' := ⟨0, one_pow _⟩
      mul_mem' := by
        rintro a b ⟨m, hm⟩ ⟨n, hn⟩
        refine ⟨m + n, ?_⟩
        have hab : Commute a b := Subtype.ext (hc _ _)
        rw [hab.mul_pow, pow_add, pow_mul, hm, one_pow, mul_comm (ℓ ^ m), pow_mul, hn, one_pow, _root_.one_mul]
      inv_mem' := by
        rintro a ⟨m, hm⟩
        exact ⟨m, by rw [inv_pow, hm, inv_one]⟩ }
  let P : Sylow ℓ K :=
    { toSubgroup := Q
      isPGroup' := fun y => by
        obtain ⟨m, hm⟩ := y.2
        exact ⟨m, Subtype.ext hm⟩
      is_maximal' := fun {R} hR hle => le_antisymm (fun y hy => by
        obtain ⟨m, hm⟩ := hR ⟨y, hy⟩
        exact ⟨m, congrArg Subtype.val hm⟩) hle }
  have hi : ¬ ℓ ∣ Q.index := P.not_dvd_index
  have e : Q ≃ {y : M // y ∈ K ∧ ∃ m : ℕ, y ^ ℓ ^ m = 1} :=
    { toFun := fun y => ⟨y.1.1, y.1.2, y.2.imp fun _ hm => congrArg Subtype.val hm⟩
      invFun := fun y => ⟨⟨y.1, y.2.1⟩, y.2.2.imp fun _ hm => Subtype.ext hm⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr e, ← Q.card_mul_index, Nat.cast_mul, norm_mul,
    Padic.norm_natCast_eq_one_iff.2 (((Fact.out : ℓ.Prime).coprime_iff_not_dvd).2 hi), _root_.mul_one]

variable {k : Type} [Field k] (A : AbelianVariety k)

theorem comm (T : Over (Spec (.of k))) (x y : T ⟶ A.X) : x * y = y * x := by
  have := isCommMonObj_of_isProper_of_geometricallyIntegral A.X
  exact mul_comm x y

def onPoints (α : A.X ⟶ A.X) [IsMonHom α] (T : Over (Spec (.of k))) : (T ⟶ A.X) →* (T ⟶ A.X) :=
  MonoidHom.mk' (· ≫ α) fun a b => MonObj.mul_comp a b α

abbrev kerι (α : A.X ⟶ A.X) := pullback.fst α.left (1 : Over.mk (𝟙 (Spec (.of k))) ⟶ A.X).left

theorem one_left (T : Over (Spec (.of k))) : (1 : T ⟶ A.X).left = T.hom ≫ (1 : Over.mk (𝟙 (Spec (.of k))) ⟶ A.X).left := by
  let w : T ⟶ Over.mk (𝟙 (Spec (.of k))) := Over.homMk T.hom (Category.comp_id _)
  exact congrArg (·.left) (MonObj.comp_one (M := A.X) w).symm

theorem origin_hom : (1 : Over.mk (𝟙 (Spec (.of k))) ⟶ A.X).left ≫ A.X.hom = 𝟙 _ := Over.w _

theorem kerι_hom (α : A.X ⟶ A.X) : kerι A α ≫ A.X.hom = AbelianVariety.kerStr α := by
  rw [← Over.w α, ← Category.assoc, pullback.condition, Category.assoc, origin_hom]
  exact Category.comp_id _

theorem mem_ker (α : A.X ⟶ A.X) (T : Over (Spec (.of k))) (x : T ⟶ A.X) : (∃ t, t ≫ kerι A α = x.left) ↔ x ≫ α = 1 := by
  constructor
  · rintro ⟨t, ht⟩
    apply Over.OverMorphism.ext
    have h : t ≫ AbelianVariety.kerStr α = T.hom := by rw [← kerι_hom, ← Category.assoc, ht, Over.w]
    rw [one_left, ← h, Over.comp_left, ← ht, Category.assoc, Category.assoc, pullback.condition]
  · intro h
    exact ⟨pullback.lift x.left T.hom ((congrArg (·.left) h).trans (one_left A T)), pullback.lift_fst _ _ _⟩

theorem isSubgroupScheme (α : A.X ⟶ A.X) [IsMonHom α] : IsSubgroupScheme A (kerι A α) := by
  refine ⟨?_, fun T => ⟨(mem_ker A α T 1).2 (onPoints A α T).map_one, fun x y hx hy => (mem_ker A α T _).2 ?_⟩⟩
  · have : IsClosedImmersion ((1 : Over.mk (𝟙 (Spec (.of k))) ⟶ A.X).left ≫ A.X.hom) := by
      rw [origin_hom]
      infer_instance
    have : IsClosedImmersion (1 : Over.mk (𝟙 (Spec (.of k))) ⟶ A.X).left := .of_comp _ A.X.hom
    exact inferInstanceAs (IsClosedImmersion (pullback.fst _ _))
  · exact (onPoints A α T).ker.mul_mem ((mem_ker A α T x).1 hx) ((onPoints A α T).ker.inv_mem ((mem_ker A α T y).1 hy))

theorem induces_aeval {ℓ n : ℕ} [Fact ℓ.Prime] (S : Coord ℓ n A.Pt) (α : A.X ⟶ A.X) (F : Matrix (Fin n) (Fin n) ℚ_[ℓ]) (hF : S.Induces S (· ≫ α) F)
    (ev : ℤ[X] → (A.X ⟶ A.X)) (h1 : ev 1 = 𝟙 A.X) (hX : ev X = α) (hadd : ∀ G H, ev (G + H) = ev G * ev H) (hmul : ∀ G H, ev (G * H) = ev G ≫ ev H) (G : ℤ[X]) :
    S.Induces S (· ≫ ev G) (aeval F G) := by
  have h0 : ev 0 = 1 := by
    have := hadd 0 0
    rw [add_zero] at this
    exact mul_eq_left.1 this.symm
  let R : Subring ℤ[X] :=
    { carrier := {G | S.Induces S (· ≫ ev G) (aeval F G)}
      one_mem' := fun x => by
        change _ = _ ≫ ev 1
        rw [map_one, one_mulVec, h1, Category.comp_id]
      zero_mem' := fun x => by
        change _ = _ ≫ ev 0
        rw [map_zero, zero_mulVec, h0, MonObj.comp_one, ofAdd_zero, map_one]
      mul_mem' := fun {G H} hG hH x => by
        change _ = _ ≫ ev (G * H)
        rw [hmul, mul_comm G H, map_mul, ← mulVec_mulVec, hH, hG]
        exact Category.assoc _ _ _
      add_mem' := fun {G H} hG hH x => by
        change _ = _ ≫ ev (G + H)
        rw [hadd, map_add, add_mulVec, ofAdd_add, map_mul, hG, hH, MonObj.comp_mul]
      neg_mem' := fun {G} hG x => by
        change _ = _ ≫ ev (-G)
        rw [map_neg, neg_mulVec, ofAdd_neg, map_inv, hG, inv_eq_iff_mul_eq_one, ← MonObj.comp_mul, ← hadd, add_neg_cancel, h0, MonObj.comp_one] }
  have hXR : X ∈ R := by
    change S.Induces S (· ≫ ev X) (aeval F (X : ℤ[X]))
    rw [aeval_X, hX]
    exact hF
  have hC : ∀ a : ℤ, C a ∈ R := fun a => by
    rw [eq_intCast]
    exact intCast_mem R a
  change G ∈ R
  exact G.induction_on hC (fun _ _ => R.add_mem) fun m a _ => R.mul_mem (hC a) (R.pow_mem hXR _)

theorem ev_sum {M : Type} [Group M] (ev : ℤ[X] → M) (hadd : ∀ G H, ev (G + H) = ev G * ev H) (d : ℕ) (c : Fin d → ℤ) :
    ev (∑ i, C (c i) * X ^ (i : ℕ)) = (List.ofFn fun i : Fin d => ev (X ^ (i : ℕ)) ^ c i).prod := by
  let e : Multiplicative ℤ[X] →* M := MonoidHom.mk' (fun G => ev G.toAdd) fun a b => hadd _ _
  have h : Multiplicative.ofAdd (∑ i, C (c i) * X ^ (i : ℕ) : ℤ[X]) = (List.ofFn fun i : Fin d => Multiplicative.ofAdd (X ^ (i : ℕ) : ℤ[X]) ^ c i).prod := by
    rw [List.prod_ofFn, ofAdd_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← ofAdd_zsmul, ← smul_eq_C_mul]
  refine (congrArg e h).trans ?_
  rw [map_list_prod, List.map_ofFn]
  congr 2
  funext i
  exact map_zpow e _ _

end EndomorphismCharpoly
open EndomorphismCharpoly

theorem degree_size (h₁ : St_rank_points) (h₂ : St_finite_subgroup) (h₃ : St_kernel_size) (h₄ : St_lift) : St_degree_size := by
  intro k _ _ p _ _ A ℓ n _ S α F hne hα hF
  have hℓ : (ℓ : k) ≠ 0 := fun h => hne ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).1 ((CharP.cast_eq_zero_iff k p ℓ).1 h)).symm
  let u : A.Pt →* A.Pt := onPoints A α _
  obtain ⟨hfin, hsize⟩ := h₃ ℓ n A.Pt S F ((h₄ ℓ n n A.Pt A.Pt S S u).2.1 F hF)
  have hZ : ∀ y : A.Pt, (∃ x, S.p (.ofAdd x) = y ∧ ∀ i, ‖(F *ᵥ x) i‖ ≤ 1) ↔ y ∈ u.ker ∧ ∃ m : ℕ, y ^ ℓ ^ m = 1 := fun y => by
    constructor
    · rintro ⟨x, rfl, hx⟩
      exact ⟨(hF x).symm.trans ((S.ker _).2 hx), (S.range _).1 ⟨_, rfl⟩⟩
    · rintro ⟨hy, hm⟩
      obtain ⟨x, rfl⟩ := (S.range y).2 hm
      exact ⟨x.toAdd, rfl, (S.ker _).1 ((hF x.toAdd).trans hy)⟩
  have eZ := Equiv.subtypeEquivRight hZ
  have eK : {x : A.Pt // ∃ t, t ≫ kerι A α = x.left} ≃ u.ker := Equiv.subtypeEquivRight fun x => mem_ker A α _ x
  have hsub := isSubgroupScheme A α
  by_cases hd : F.det = 0
  · have hn : ¬ IsFinite (AbelianVariety.kerStr α) := fun hf => by
      have := (h₁ k p A _ _ hsub (by rwa [kerι_hom])).1
      have : Finite u.ker := .of_equiv _ eK
      have : Finite {y : A.Pt // y ∈ u.ker ∧ ∃ m : ℕ, y ^ ℓ ^ m = 1} :=
        .of_injective (fun y => (⟨y.1, y.2.1⟩ : u.ker)) fun a b h => Subtype.ext (congrArg (fun z : u.ker => z.1) h)
      exact hfin.1 (.of_equiv _ eZ.symm) hd
    rw [AbelianVariety.deg, ite_eq_right hn, hd, Nat.cast_zero]
  · have hf : IsFinite (kerι A α ≫ A.X.hom) := by
      refine h₂ k A ℓ _ _ Fact.out hℓ hsub ?_
      have := hfin.2 hd
      exact .of_equiv _ (eZ.trans (Equiv.subtypeEquivRight fun x => and_congr_left' (mem_ker A α _ x).symm))
    obtain ⟨hK, e, he⟩ := h₁ k p A _ _ hsub hf
    have : Finite u.ker := .of_equiv _ eK
    have hp : ‖(p : ℚ_[ℓ])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out Fact.out).2 hne)
    rw [schemeRank, kerι_hom] at he
    rw [kerι_hom] at hf
    rw [AbelianVariety.deg, ite_eq_left hf, he, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, hp, one_pow, _root_.mul_one, Nat.card_congr eK,
      norm_card ℓ (comm A _) u.ker, ← Nat.card_congr eZ, hsize hd]

theorem charpoly (h₁ : St_degree_form) (h₂ : St_resultant) (h₃ : St_integral) (h₄ : St_sizes) (h₅ : St_det_aeval) (h₆ : St_degree_size) (h₇ : St_lift) (h₈ : St_count)
    (h₉ : St_end_ring) : St_charpoly := by
  intro k _ _ p _ _ A g α hg hα
  obtain ⟨ev, h1, hX, hev⟩ := (h₉ k A.X A.X (isCommMonObj_of_isProper_of_geometricallyIntegral A.X)).2.2 α hα
  have hhom : ∀ G, IsMonHom (ev G) := fun G => (hev G 0).1
  have hadd : ∀ G H, ev (G + H) = ev G * ev H := fun G H => (hev G H).2.1
  have hmul : ∀ G H, ev (G * H) = ev G ≫ ev H := fun G H => (hev G H).2.2
  obtain ⟨d1, dmul, dform⟩ := h₁ k A g hg
  obtain ⟨P, hPm, hPd, hP⟩ := h₂ (2 * g) (fun G => (A.deg (ev G) : ℚ))
    (fun d => by
      obtain ⟨Φ, hΦ, hc⟩ := dform d (fun i => ev (X ^ (i : ℕ))) fun i => hhom _
      exact ⟨Φ, hΦ, fun c => by rw [ev_sum ev hadd]; exact hc c⟩)
    (fun G H hG hH => by
      rw [hmul, dmul _ _ (hhom G) (hhom H) (Nat.cast_ne_zero.1 hG) (Nat.cast_ne_zero.1 hH), Nat.cast_mul])
    (by rw [h1, d1, Nat.cast_one])
  have hP' : ∀ (q : ℕ) [Fact q.Prime] (G : ℤ[X]), (A.deg (ev G) : PadicAlgCl q) = ((P.aroots (PadicAlgCl q)).map fun z => aeval z G).prod := fun q _ G => by
    have := hP (PadicAlgCl q) G
    rw [Rat.cast_natCast] at this
    convert this using 4
    congr 2
  obtain ⟨P₀, rfl⟩ := h₃ P (fun G => (A.deg (ev G) : ℤ)) hPm fun q _ G => by rw [Int.cast_natCast]; exact hP' q G
  have hm : P₀.Monic := monic_of_injective (Int.castRingHom ℚ).injective_int hPm
  rw [hm.natDegree_map] at hPd
  refine ⟨P₀, hm, hPd, fun ℓ n _ S F hℓ hF => ?_⟩
  have hne : ℓ ≠ p := fun h => hℓ (by rw [h]; exact CharP.cast_eq_zero k p)
  have hn : n = 2 * g := Nat.pow_right_injective (Fact.out : ℓ.Prime).two_le
    ((h₇ ℓ n n A.Pt A.Pt S S (MonoidHom.id _)).2.2.symm.trans (h₈ k k (algebraMap k k) A g ℓ hg hℓ))
  have hroots : (P₀.map (Int.castRingHom ℚ_[ℓ])).aroots (PadicAlgCl ℓ) = (P₀.map (Int.castRingHom ℚ)).aroots (PadicAlgCl ℓ) := by
    rw [aroots_def, aroots_def, Polynomial.map_map, Polynomial.map_map]
    congr 2
  have hdet : ∀ G : ℤ[X], algebraMap ℚ_[ℓ] (PadicAlgCl ℓ) (aeval F G).det = ((F.charpoly.aroots (PadicAlgCl ℓ)).map fun z => aeval z G).prod := fun G => by
    convert h₅ ℚ_[ℓ] (PadicAlgCl ℓ) n F G using 4
    congr 2
  have hchar : F.charpoly = P₀.map (Int.castRingHom ℚ_[ℓ]) := by
    refine h₄ ℓ _ _ F.charpoly_monic (hm.map _) (by rw [charpoly_natDegree_eq_dim, Fintype.card_fin, hm.natDegree_map, hPd, hn]) fun G => ?_
    rw [hroots, ← hP', ← hdet, ← map_natCast (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)), norm_algebraMap', norm_algebraMap']
    exact (h₆ k p A ℓ n S (ev G) _ hne (hhom G) (induces_aeval A S α F hF ev h1 hX hadd hmul G)).symm
  refine ⟨hchar, (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective ?_⟩
  have := hdet X
  rw [aeval_X, hchar, hroots, ← hP', hX] at this
  rw [this, map_natCast]

end MainClauses.AbelianCuspForms
