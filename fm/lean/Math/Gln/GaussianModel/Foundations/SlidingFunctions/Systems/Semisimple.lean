import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.CharacterOperations
import Gln.GaussianModel.Foundations.SlidingFunctions.Systems.Spans

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Systems
open Set Matrix Module MonoidAlgebra
variable {G K n m : Type} [Group G] [Field K] [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] {H : Subgroup G} {f x : G → K} {r : ℕ}

def shift : K[H] →ₐ[K] End K (G → K) := lift K _ H ⟨⟨fun g => .funLeft K K (· * g.1), by ext; simp⟩, fun _ _ => by ext; simp [mul_assoc]⟩

@[simp] theorem shift_single (g : H) (c : K) (σ) : shift (.single g c) f σ = c * f (σ * g) := by simp [shift]

theorem shift_apply (a : K[H]) (σ) : shift a f σ = a.coeff.sum fun g c => c * f (σ * g) := by simp [shift, lift_apply, Finsupp.sum]

theorem mem_translates : x ∈ translates H f ↔ ∃ a : K[H], shift a f = x := by
  refine ⟨fun h => (translates_le (V := (shift.toLinearMap.flip f).range)).2 (fun g m => ⟨.single ⟨g, m⟩ 1, by ext; simp⟩) h, ?_⟩
  rintro ⟨a, rfl⟩
  induction a using induction_linear with
  | zero => simp
  | add a b h k => simpa using add_mem h k
  | single g c => convert Submodule.smul_mem _ c (translate_mem f g.2); ext; simp

section
variable (ρ : H →* Matrix n n K)

def alg : K[H] →ₐ[K] Matrix n n K := lift K _ H ρ

@[simp] theorem alg_single (g : H) (c : K) : alg ρ (.single g c) = c • ρ g := lift_single ..

def entry : Matrix n n K →ₗ[K] G → K where
  toFun A := char fun σ => ρ σ * A
  map_add' A B := char_eq (by simp +contextual [char]) (by simp [mul_add])
  map_smul' c A := char_eq (by simp +contextual [char]) (by simp)

@[simp] theorem entry_coe (A) (g : H) : entry ρ A g = (ρ g * A).trace := char_coe (ρ · * A) g
theorem entry_of_notMem (A) {σ} (h : σ ∉ H) : entry ρ A σ = 0 := char_of_notMem (ρ · * A) h
theorem entry_eq {A} (o : ∀ σ ∉ H, f σ = 0) (i : ∀ g : H, (ρ g * A).trace = f g) : entry ρ A = f := char_eq (ρ := (ρ · * A)) o i
@[simp] theorem entry_one : entry ρ 1 = char ρ := by simp [entry]

theorem shift_entry (a : K[H]) (A) : shift a (entry ρ A) = entry ρ (alg ρ a * A) := by
  induction a using induction_linear with
  | zero => simp
  | add a b h k => simp [add_mul, h, k]
  | single g c =>
    refine (entry_eq _ (fun σ h => by simp [entry_of_notMem _ _ (mt (H.mul_mem_cancel_right g.2).1 h)]) fun σ => ?_).symm
    rw [shift_single, ← H.coe_mul, entry_coe]; simp [mul_assoc]

theorem shift_char (a : K[H]) : shift a (char ρ) = entry ρ (alg ρ a) := by simpa using shift_entry ρ a 1

variable {ρ} in
theorem entry_eq_zero {A} : entry ρ A = 0 ↔ ∀ a, (alg ρ a * A).trace = 0 := by
  refine ⟨fun h a => ?_, fun h => entry_eq _ (by simp) fun g => by simpa using h (.single g 1)⟩
  simpa [← shift_entry, h] using (entry_coe ρ (alg ρ a * A) 1).symm

def Tight : Prop := ∀ a, entry ρ (alg ρ a) = 0 → alg ρ a = 0

variable {ρ} in
theorem tight_iff : Tight ρ ↔ ∀ A, entry ρ A ∈ translates H (char ρ) := by
  simp only [mem_translates, shift_char, ← sub_eq_zero (a := entry ρ _) (b := entry ρ _), ← map_sub, Tight, entry_eq_zero]
  simp only [mul_sub, trace_sub, sub_eq_zero]
  refine ⟨fun h A => ?_, fun h a k => ext_iff_trace_mul_right.2 fun A => ?_⟩
  · let V := (alg ρ).toLinearMap.range
    let B := ((LinearMap.mul K (Matrix n n K)).compr₂ (traceLinearMap n K K) ∘ₗ V.subtype).flip
    obtain ⟨⟨_, a, rfl⟩, e⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := B ∘ₗ V.subtype) (by simp)).1
      ((injective_iff_map_eq_zero _).2 fun ⟨_, a, e⟩ k => by subst e; exact Subtype.ext (h a fun b => LinearMap.congr_fun k ⟨_, b, rfl⟩)) (B A)
    exact ⟨a, fun b => LinearMap.congr_fun e ⟨_, b, rfl⟩⟩
  · obtain ⟨b, e⟩ := h A
    rw [← e, trace_mul_comm, k]; simp

def resize (e : n ≃ m) : H →* Matrix m m K := (reindexAlgEquiv K K e).toRingEquiv.toMonoidHom.comp ρ

@[simp] theorem char_resize (e : n ≃ m) : char (resize ρ e) = char ρ := char_eq (fun _ => char_of_notMem _) (by simp [resize, trace_reindex])

theorem tight_resize (e : n ≃ m) : Tight (resize ρ e) ↔ Tight ρ := by
  have : alg (resize ρ e) = (reindexAlgEquiv K K e).toAlgHom.comp (alg ρ) := (lift K _ H).symm.injective (by ext; simp [resize])
  simp only [Tight, ← shift_char, char_resize]
  simp only [this, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, EmbeddingLike.map_eq_zero_iff]

theorem tight_iff_single : Tight ρ ↔ ∀ i j, entry ρ (.single i j 1) ∈ translates H (char ρ) := by
  refine tight_iff.trans ⟨fun h _ _ => h _, fun h A => ?_⟩
  induction A using Matrix.induction_on' with
  | h_zero => simp
  | h_add A B a b => simpa using add_mem a b
  | h_std_basis i j c => simpa [← map_smul] using Submodule.smul_mem _ c (h i j)

theorem tight_map {K' : Type} [Field K'] (ι : K →+* K') : Tight (ι.mapMatrix.toMonoidHom.comp ρ) ↔ Tight ρ := by
  have e (A : Matrix n n K) : entry (ι.mapMatrix.toMonoidHom.comp ρ) (A.map ι) = along ι (entry ρ A) :=
    entry_eq _ (by simp +contextual [entry_of_notMem]) (by simp [trace, Matrix.mul_apply])
  simp only [tight_iff_single, translates, ← along_mem_span ι (x := entry ρ _), image_image, ← e, Matrix.map_single, map_one]
  rw [show char (ι.mapMatrix.toMonoidHom.comp ρ) = along ι (char ρ) by simpa using e 1]; rfl

end

theorem nilpotent_of_trace [CharZero K] {A : Matrix n n K} (h : ∀ j, (A ^ (j + 1)).trace = 0) : IsNilpotent A := by
  have c := IsAlgClosed.card_aroots_eq_natDegree (B := AlgebraicClosure K) (p := A.charpoly)
  have : A.charpoly.aroots (AlgebraicClosure K) = .replicate (Fintype.card n) 0 := Motives.Arithmetic.eq_of_power_sums fun j => by
    rw [← Motives.Arithmetic.trace_pow]; cases j <;> simp [h]
  have e : A.charpoly = .X ^ Fintype.card n := Polynomial.map_injective _ (algebraMap K (AlgebraicClosure K)).injective (by
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (A.charpoly_monic.map _), ← Polynomial.aroots, this]; simp)
  exact ⟨Fintype.card n, by simpa [e] using A.aeval_self_charpoly⟩

theorem entry_alg_eq_zero [CharZero K] {ρ : H →* Matrix n n K} {a} : entry ρ (alg ρ a) = 0 ↔ ∀ b, ∃ j : ℕ, alg ρ ((b * a) ^ j) = 0 := by
  simp only [entry_eq_zero, map_pow, map_mul]
  exact ⟨fun h b => nilpotent_of_trace fun j => by simpa [pow_succ, mul_assoc] using h ((b * a) ^ j * b),
    fun h b => (isNilpotent_trace_of_isNilpotent (h b)).eq_zero⟩

section
variable (ρ : H →* Matrix (Fin r) (Fin r) K)

theorem isStable_iff {V} : IsStable ρ V ↔ ∃ W : Submodule (alg ρ).range (Fin r → K), W.restrictScalars K = V := by
  refine ⟨fun h => ⟨⟨V.toAddSubmonoid, ?_⟩, rfl⟩, ?_⟩
  · rintro ⟨_, a, rfl⟩ x (m : x ∈ V)
    change alg ρ a *ᵥ x ∈ V
    induction a using induction_linear with
    | zero => simp
    | add a b h k => simpa [add_mulVec] using add_mem h k
    | single g c => simpa [smul_mulVec] using V.smul_mem c (h g x m)
  · rintro ⟨W, rfl⟩ g x m
    exact W.smul_mem ⟨ρ g, .single g 1, by simp⟩ m

theorem isSemisimple_iff_module : IsSemisimple ρ ↔ IsSemisimpleModule (alg ρ).range (Fin r → K) := by
  simp [IsSemisimple, isStable_iff, isSemisimpleModule_iff, complementedLattice_iff]

variable {ρ}

theorem _root_.GaussianFoundations.SlidingFunctions.IsIrreducible.semisimple (h : IsIrreducible ρ) : IsSemisimple ρ := fun V s =>
  (h.2 V s).elim (fun e => ⟨⊤, fun _ _ _ => trivial, e ▸ isCompl_bot_top⟩) fun e => ⟨⊥, by simp [IsStable], e ▸ isCompl_top_bot⟩

theorem isSemisimple_iff [CharZero K] : IsSemisimple ρ ↔ Tight ρ := by
  let π := (alg ρ).rangeRestrict
  simp only [isSemisimple_iff_module, Tight, entry_alg_eq_zero]
  refine ⟨fun h a k => ?_, fun h => ?_⟩
  · have : π a ∈ Ring.jacobson _ := by
      rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_iff, (alg ρ).rangeRestrict_surjective.forall]
      intro b
      have : IsNilpotent (π b * π a) := (k b).imp fun j e => Subtype.ext (by simpa using! e)
      exact this.isUnit_add_one.exists_left_inv.imp fun z e => by simpa [mul_add, mul_assoc, sub_eq_zero] using e
    exact ext_iff_mulVec.2 fun x => by simpa using! Module.mem_annihilator.1 (IsSemisimpleModule.jacobson_le_annihilator _ (Fin r → K) this) x
  · have : IsArtinianRing (alg ρ).range := .of_finite K _
    have : IsSemisimpleRing (alg ρ).range := IsArtinianRing.isSemisimpleRing_iff_jacobson.2 <| eq_bot_iff.2 <|
      (alg ρ).rangeRestrict_surjective.forall.2 fun a m => Subtype.ext <| h a fun b =>
        (IsSemiprimaryRing.isNilpotent (R := (alg ρ).range)).imp fun j e => by
          simpa using! congrArg Subtype.val (Ideal.mem_bot.1 (e.le (Ideal.pow_mem_pow (Ideal.mul_mem_left _ (π b) m) j)))
    infer_instance

theorem alg_surjective [IsAlgClosed K] (h : IsIrreducible ρ) : Function.Surjective (alg ρ) := fun A => by
  classical
  have : Nonempty (Fin r) := ⟨0, h.1⟩
  have : IsSimpleModule (alg ρ).range (Fin r → K) := (isSimpleModule_iff ..).2 ⟨fun W => by simpa using h.2 _ ((isStable_iff ρ).2 ⟨W, rfl⟩)⟩
  obtain ⟨⟨_, a, rfl⟩, e⟩ := jacobson_density (R := (alg ρ).range) (M := Fin r → K) ⟨A.mulVecLin.toAddHom,
    (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed K).2.forall.2 fun c x => A.mulVec_smul c x⟩ (Finset.univ.image (Pi.single · 1))
  exact ⟨a, ext_of_mulVec_single fun i => (e _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))).symm⟩

end

theorem exists_corner (ρ : H →* Matrix n n K) {P : Matrix n n K} (i : P * P = P) (h : ∀ g g', P * ρ g * P * ρ g' * P = P * ρ g * ρ g' * P) :
    ∃ (d : ℕ) (π : H →* Matrix (Fin d) (Fin d) K), char π = entry ρ P ∧ (d = 0 → P = 0) := by
  obtain ⟨d, A, B, rfl, e⟩ : ∃ (d : ℕ) (A : Matrix n (Fin d) K) (B : Matrix (Fin d) n K), A * B = P ∧ B * A = 1 := by
    let V := P.toLin'.range; let e := (finBasis K V).equivFun
    refine ⟨_, (V.subtype ∘ₗ e.symm.toLinearMap).toMatrix', (e.toLinearMap ∘ₗ P.toLin'.rangeRestrict).toMatrix', ?_, ?_⟩ <;>
      refine toLin'.injective (LinearMap.ext fun x => ?_)
    · simp only [toLin'_mul, toLin'_toMatrix']; exact congrArg Subtype.val (e.symm_apply_apply _)
    · obtain ⟨⟨_, x, rfl⟩, rfl⟩ := e.surjective x
      simp only [toLin'_mul, toLin'_toMatrix', toLin'_one]
      exact congrArg e (Subtype.ext (by simpa using congrArg (· *ᵥ x) i))
  have c {m : Type} (X : Matrix (Fin d) m K) : B * (A * X) = X := by rw [← Matrix.mul_assoc, e, Matrix.one_mul]
  refine ⟨d, ⟨⟨fun g => B * ρ g * A, by simpa⟩, fun g g' => ?_⟩, char_eq (fun _ => entry_of_notMem _ _) fun g => ?_, ?_⟩
  · simpa [Matrix.mul_assoc, c, e] using congrArg (B * · * A) (h g g').symm
  · simp [Matrix.mul_assoc, trace_mul_comm B]
  · rintro rfl; ext; simp

theorem exists_projection {V W : Submodule K (n → K)} (c : IsCompl V W) :
    ∃ P : Matrix n n K, (∀ x, P *ᵥ x ∈ V) ∧ (∀ x ∈ V, P *ᵥ x = x) ∧ ∀ x ∈ W, P *ᵥ x = 0 := ⟨(V.projection W c).toMatrix', by simp⟩

variable [CharZero K]

theorem IsChar.induction {Q : (G → K) → Prop} (h : IsChar H f) (zero : Q 0) (add : ∀ x y, Q x → Q y → Q (x + y))
    (irr : ∀ d (ρ : H →* Matrix (Fin d) (Fin d) K), IsIrreducible ρ → Q (char ρ)) : Q f := by
  obtain ⟨d, ρ, rfl⟩ := h
  induction d using Nat.strong_induction_on with | _ d ih
  obtain rfl | pos := d.eq_zero_or_pos
  · rwa [char_eq (f := 0) (by simp) (by simp)]
  by_contra no
  refine no (irr d ρ ⟨pos, fun V s => by_contra fun ne => no ?_⟩)
  obtain ⟨P, a, b, -⟩ := exists_projection V.exists_isCompl.choose_spec
  have k g : P * (ρ g * P) = ρ g * P := ext_iff_mulVec.2 fun x => by simpa using b _ (s g _ (a x))
  have i : P * P = P := by simpa using k 1
  have k' g : (1 - P) * ρ g * (1 - P) = (1 - P) * ρ g := by simp [mul_sub, sub_mul, mul_assoc, k]
  obtain ⟨d₁, π₁, e₁, z₁⟩ := exists_corner ρ i fun g g' => by simp only [mul_assoc]; rw [k g']
  obtain ⟨d₂, π₂, e₂, z₂⟩ := exists_corner ρ (P := 1 - P) (by simpa using k' 1) (by simp [k'])
  have e : char ρ = char π₁ + char π₂ := by simp [e₁, e₂]
  have : (d : K) = d₁ + d₂ := by simpa [char_one] using congrFun e 1
  norm_cast at this
  have : d₁ ≠ 0 := fun z => ne (.inl (eq_bot_iff.2 fun x m => by simpa [z₁ z] using (b x m).symm))
  have : d₂ ≠ 0 := fun z => ne (.inr (eq_top_iff.2 fun x _ => by simpa [← sub_eq_zero.1 (z₂ z)] using a x))
  exact e ▸ add _ _ (ih _ (by omega) _) (ih _ (by omega) _)

theorem IsChar.exists_tight (h : IsChar H f) : ∃ (d : ℕ) (ρ : H →* Matrix (Fin d) (Fin d) K), Tight ρ ∧ char ρ = f := by
  refine h.induction (Q := fun f => ∃ (d : ℕ) (ρ : H →* Matrix (Fin d) (Fin d) K), Tight ρ ∧ char ρ = f)
    ⟨0, 1, fun _ _ => Subsingleton.elim .., char_eq (by simp) (by simp)⟩ ?_ fun d ρ i => ⟨d, ρ, isSemisimple_iff.1 i.semisimple, rfl⟩
  rintro _ _ ⟨d, ρ, t, rfl⟩ ⟨d', ρ', t', rfl⟩
  let π : H →* Matrix (Fin d ⊕ Fin d') (Fin d ⊕ Fin d') K := ⟨⟨fun g => fromBlocks (ρ g) 0 0 (ρ' g), by simp⟩, by simp [fromBlocks_multiply]⟩
  have e a : alg π a = fromBlocks (alg ρ a) 0 0 (alg ρ' a) := by
    induction a using induction_linear <;> simp [fromBlocks_add, fromBlocks_smul, *]; simp [π, fromBlocks_smul]
  have z a : alg π a = 0 ↔ alg ρ a = 0 ∧ alg ρ' a = 0 := by rw [e, ← fromBlocks_zero, fromBlocks_inj]; simp
  refine ⟨_, resize π finSumFinEquiv, (tight_resize ..).2 ?_, (char_resize ..).trans (char_eq (by simp +contextual [char]) (by simp [π, trace]))⟩
  simp only [Tight, entry_alg_eq_zero, z] at t t' ⊢
  exact fun a k => ⟨t a fun b => (k b).imp fun _ => And.left, t' a fun b => (k b).imp fun _ => And.right⟩

end GaussianFoundations.SlidingFunctions.Systems
