import Gln.Results.Clauses.AbelianVarieties.Statements.AlgebraicSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms.WeilPairingPoints
open CategoryTheory AlgebraicGeometry Matrix

theorem commutator_conj {C : Type*} [Category C] {N X T T' : C ⥤ C} (τ : N ⋙ T ≅ N) (τ' : N ⋙ T' ≅ N) (σ : N ⋙ X ≅ X ⋙ N) (t : T' ⋙ X ≅ X ⋙ T)
    (key : ∀ M, t.hom.app (N.obj M) ≫ T.map (σ.hom.app M) ≫ τ.hom.app (X.obj M) = X.map (τ'.hom.app M) ≫ σ.hom.app M)
    {L M₁ M₂ : C} (u : M₂ ≅ X.obj M₁) (β' : N.obj M₁ ≅ N.obj L) :
    ∃ (β : N.obj M₂ ≅ N.obj (X.obj L)) (e : X.obj (N.obj L) ≅ N.obj (X.obj L)), β.inv ≫ τ.inv.app M₂ ≫ T.map β.hom ≫ τ.hom.app (X.obj L) =
      e.inv ≫ X.map (β'.inv ≫ τ'.inv.app M₁ ≫ T'.map β'.hom ≫ τ'.hom.app L) ≫ e.hom := by
  refine ⟨N.mapIso u ≪≫ (σ.app M₁).symm ≪≫ X.mapIso β' ≪≫ σ.app L, σ.app L, ?_⟩
  have h1 : τ.inv.app M₂ ≫ T.map (N.map u.hom) = N.map u.hom ≫ τ.inv.app (X.obj M₁) := (τ.inv.naturality u.hom).symm
  have h2 : T.map (σ.hom.app L) ≫ τ.hom.app (X.obj L) = t.inv.app (N.obj L) ≫ X.map (τ'.hom.app L) ≫ σ.hom.app L := by
    rw [← key L, Iso.inv_hom_id_app_assoc]
  have h3 : T.map (X.map β'.hom) ≫ t.inv.app (N.obj L) = t.inv.app (N.obj M₁) ≫ X.map (T'.map β'.hom) := t.inv.naturality β'.hom
  have h4 : σ.hom.app M₁ ≫ τ.inv.app (X.obj M₁) ≫ T.map (σ.inv.app M₁) ≫ t.inv.app (N.obj M₁) = X.map (τ'.inv.app M₁) := by
    have a : IsIso (X.map (τ'.hom.app M₁)) := inferInstance
    rw [← cancel_epi (X.map (τ'.hom.app M₁)), ← reassoc_of% key M₁, ← X.map_comp, Iso.hom_inv_id_app, X.map_id, Iso.hom_inv_id_app_assoc, ← T.map_comp_assoc,
      Iso.hom_inv_id_app]
    erw [T.map_id, Category.id_comp, Iso.hom_inv_id_app]
    rfl
  simp only [Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv, Functor.map_comp, Category.assoc]
  erw [h2, reassoc_of% h1, reassoc_of% h3, ← N.map_comp_assoc, u.inv_hom_id, N.map_id, Category.id_comp, reassoc_of% h4]

open Scheme.Modules in
theorem commutator_pullback {A : Scheme.{0}} {T T' N x U U' : A ⟶ A} (hT : T ≫ N = N) (hT' : T' ≫ N = N) (E : x ≫ T' = T ≫ x) (F : x ≫ N = N ≫ x) (G : x ≫ U' = U ≫ x)
    (key : ∀ M : A.Modules, (pullbackComp x T' ≪≫ pullbackCongr E ≪≫ (pullbackComp T x).symm).hom.app ((pullback N).obj M) ≫
      (pullback T).map ((pullbackComp x N ≪≫ pullbackCongr F ≪≫ (pullbackComp N x).symm).hom.app M) ≫ (pullbackComp T N ≪≫ pullbackCongr hT).hom.app ((pullback x).obj M) =
      (pullback x).map ((pullbackComp T' N ≪≫ pullbackCongr hT').hom.app M) ≫ (pullbackComp x N ≪≫ pullbackCongr F ≪≫ (pullbackComp N x).symm).hom.app M)
    (L : A.Modules) (β' : (pullback N).obj ((pullback U').obj L) ≅ (pullback N).obj L) :
    ∃ (β : (pullback N).obj ((pullback U).obj ((pullback x).obj L)) ≅ (pullback N).obj ((pullback x).obj L))
      (e : (pullback x).obj ((pullback N).obj L) ≅ (pullback N).obj ((pullback x).obj L)),
      (β.symm ≪≫ ((pullbackComp T N).app ((pullback U).obj ((pullback x).obj L)) ≪≫ (pullbackCongr hT).app ((pullback U).obj ((pullback x).obj L))).symm ≪≫
        (pullback T).mapIso β ≪≫ ((pullbackComp T N).app ((pullback x).obj L) ≪≫ (pullbackCongr hT).app ((pullback x).obj L))).hom =
      e.inv ≫ (pullback x).map (β'.symm ≪≫ ((pullbackComp T' N).app ((pullback U').obj L) ≪≫ (pullbackCongr hT').app ((pullback U').obj L)).symm ≪≫
        (pullback T').mapIso β' ≪≫ ((pullbackComp T' N).app L ≪≫ (pullbackCongr hT').app L)).hom ≫ e.hom := by
  obtain ⟨β, e, he⟩ := commutator_conj (N := pullback N) (X := pullback x) (T := pullback T) (T' := pullback T') _ _ _ _ key
    (M₂ := (pullback U).obj ((pullback x).obj L)) ((pullbackComp x U' ≪≫ pullbackCongr G ≪≫ (pullbackComp U x).symm).app L).symm β'
  refine ⟨β, e, ?_⟩
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.app_hom, Iso.app_inv, Functor.mapIso_hom, NatTrans.comp_app] at he ⊢
  exact he

theorem scalar_conj {A : Scheme.{0}} {M M' : A.Modules} (e : M ≅ M') (σ : M ⟶ M) (a : Γ(A, ⊤))
    (h : ∀ (U : A.Opens) (s : Γ(M, U)), σ.app U s = (A.presheaf.map (homOfLE (le_top (a := U))).op a) • s) (U : A.Opens) (s : Γ(M', U)) :
    (e.inv ≫ σ ≫ e.hom).app U s = (A.presheaf.map (homOfLE (le_top (a := U))).op a) • s := by
  have h1 : e.hom.app U (e.inv.app U s) = s := by
    change (e.inv ≫ e.hom).app U s = s
    rw [e.inv_hom_id]; rfl
  change e.hom.app U (σ.app U (e.inv.app U s)) = _
  rw [h, Scheme.Modules.Hom.app_smul, h1]

section padic
variable {ℓ : ℕ} [Fact ℓ.Prime]

theorem ell_pow_ne (m : ℕ) : (ℓ : ℚ_[ℓ]) ^ m ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero)

theorem norm_ell_pow (m : ℕ) : ‖(ℓ : ℚ_[ℓ]) ^ m‖ = (ℓ : ℝ) ^ (-(m : ℤ)) := by
  have : ‖((ℓ : ℤ_[ℓ]) ^ m)‖ = (ℓ : ℝ) ^ (-(m : ℤ)) := PadicInt.norm_p_pow m
  rw [← this, PadicInt.norm_def]; push_cast; rfl

theorem exists_nat (t : ℚ_[ℓ]) (ht : ‖t‖ ≤ 1) (m : ℕ) : ∃ c : ℕ, ‖t - c‖ ≤ ‖(ℓ : ℚ_[ℓ]) ^ m‖ := by
  let z : ℤ_[ℓ] := ⟨t, ht⟩
  refine ⟨z.appr m, ?_⟩
  have h := (PadicInt.norm_le_pow_iff_mem_span_pow _ m).2 (PadicInt.appr_spec m z)
  rw [norm_ell_pow]
  rw [PadicInt.norm_def] at h
  push_cast at h
  exact h

theorem pow_eq_iff {k : Type} [Field k] {ζ : k} {m : ℕ} (h : IsPrimitiveRoot ζ (ℓ ^ m)) (c d : ℕ) : ζ ^ c = ζ ^ d ↔ ‖(c : ℚ_[ℓ]) - d‖ ≤ ‖(ℓ : ℚ_[ℓ]) ^ m‖ := by
  have h0 : ℓ ^ m ≠ 0 := pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero
  rw [(h.isOfFinOrder h0).pow_eq_pow_iff_modEq, ← h.eq_orderOf, norm_ell_pow, ← norm_neg, neg_sub, Nat.modEq_iff_dvd]
  have := Padic.norm_int_le_pow_iff_dvd (p := ℓ) ((d : ℤ) - c) m
  push_cast at this ⊢
  exact this.symm

theorem norm_add_le {a b : ℚ_[ℓ]} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a + b‖ ≤ r := (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

variable {n : ℕ}
theorem norm_dot {a b : Fin n → ℚ_[ℓ]} (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) : ‖a ⬝ᵥ b‖ ≤ 1 :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (ha i)).trans (hb i)

theorem norm_mulVec {F : Matrix (Fin n) (Fin n) ℚ_[ℓ]} {b : Fin n → ℚ_[ℓ]} (hF : ∀ i j, ‖F i j‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) (i : Fin n) : ‖(F *ᵥ b) i‖ ≤ 1 := norm_dot (hF i) hb

theorem norm_mul_entry {F G : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (hF : ∀ i j, ‖F i j‖ ≤ 1) (hG : ∀ i j, ‖G i j‖ ≤ 1) (i j : Fin n) : ‖(F * G) i j‖ ≤ 1 :=
  norm_dot (a := F i) (b := fun l => G l j) (hF i) fun l => hG l j

theorem norm_single (i j : Fin n) : ‖(Pi.single i 1 : Fin n → ℚ_[ℓ]) j‖ ≤ 1 := by
  by_cases h : j = i
  · subst h; simp
  · simp [h]

variable {M : Type} [Group M] (S : Coord ℓ n M)
theorem p_pow (x : Fin n → ℚ_[ℓ]) (m : ℕ) : S.p (.ofAdd x) ^ ℓ ^ m = S.p (.ofAdd ((ℓ : ℚ_[ℓ]) ^ m • x)) := by
  rw [← map_pow, ← ofAdd_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], Nat.cast_pow]

theorem p_torsion {a : Fin n → ℚ_[ℓ]} (ha : ∀ i, ‖a i‖ ≤ 1) (m : ℕ) : S.p (.ofAdd (((ℓ : ℚ_[ℓ]) ^ m)⁻¹ • a)) ^ ℓ ^ m = 1 := by
  rw [p_pow, smul_inv_smul₀ (ell_pow_ne m)]; exact (S.ker a).2 ha

theorem exists_of_torsion {y : M} {m : ℕ} (h : y ^ ℓ ^ m = 1) : ∃ a : Fin n → ℚ_[ℓ], (∀ i, ‖a i‖ ≤ 1) ∧ S.p (.ofAdd (((ℓ : ℚ_[ℓ]) ^ m)⁻¹ • a)) = y := by
  obtain ⟨x, rfl⟩ := (S.range y).2 ⟨m, h⟩
  refine ⟨(ℓ : ℚ_[ℓ]) ^ m • x.toAdd, (S.ker _).1 ?_, by rw [inv_smul_smul₀ (ell_pow_ne m)]; rfl⟩
  rw [← p_pow]; exact h

theorem induces_integral {u : M → M} (hu : u 1 = 1) {F : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (h : S.Induces S u F) (i j : Fin n) : ‖F i j‖ ≤ 1 := by
  have := (S.ker _).1 ((h (Pi.single j 1)).trans (by rw [(S.ker _).2 (norm_single j), hu])) i
  simpa using this

theorem card_primary (hc : ∀ a b : M, a * b = b * a) (K : M → Prop) (h1 : K 1) (hd : ∀ x y, K x → K y → K (x * y⁻¹)) [Finite {x // K x}] :
    ‖(Nat.card {x // K x} : ℚ_[ℓ])‖ = ‖(Nat.card {x // K x ∧ ∃ m : ℕ, x ^ ℓ ^ m = 1} : ℚ_[ℓ])‖ := by
  let H : Subgroup M := Subgroup.ofDiv {x | K x} ⟨1, h1⟩ fun x hx y hy => hd x y hx hy
  have : Finite H := inferInstanceAs (Finite {x // K x})
  let Q : Subgroup H :=
    { carrier := {x | ∃ m : ℕ, x ^ ℓ ^ m = 1}
      one_mem' := ⟨0, one_pow _⟩
      mul_mem' := fun {a b} ⟨i, hi⟩ ⟨j, hj⟩ => ⟨i + j, by
        have hab : Commute a b := Subtype.ext (hc _ _)
        rw [hab.mul_pow, pow_add, pow_mul, hi, one_pow, mul_comm, pow_mul, hj, one_pow, one_mul]⟩
      inv_mem' := fun {a} ⟨i, hi⟩ => ⟨i, by rw [inv_pow, hi, inv_one]⟩ }
  have hQ : IsPGroup ℓ Q := fun ⟨g, i, hi⟩ => ⟨i, Subtype.ext hi⟩
  obtain ⟨P⟩ : Nonempty (Sylow ℓ H) := inferInstance
  have hP : Q = P := P.is_maximal' hQ fun g hg => (P.isPGroup' ⟨g, hg⟩).imp fun i hi => congrArg Subtype.val hi
  have e : Nat.card {x // K x ∧ ∃ m : ℕ, x ^ ℓ ^ m = 1} = Nat.card Q :=
    Nat.card_congr ⟨fun x => ⟨⟨x.1, x.2.1⟩, x.2.2.imp fun _ h => Subtype.ext h⟩, fun x => ⟨x.1.1, x.1.2, x.2.imp fun _ h => congrArg Subtype.val h⟩, fun _ => rfl, fun _ => rfl⟩
  have e' : Nat.card {x // K x} = Nat.card Q * Q.index := (Q.card_mul_index).symm
  have hi : ¬ ℓ ∣ Q.index := by rw [hP]; exact P.not_dvd_index
  have hn : ‖(Q.index : ℚ_[ℓ])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hi)
  rw [e, e', Nat.cast_mul, norm_mul, hn, mul_one]

theorem norm_prime {p : ℕ} (hp : p.Prime) (h : ℓ ≠ p) : ‖(p : ℚ_[ℓ])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hp).2 h)
end padic

end MainClauses.AbelianCuspForms.WeilPairingPoints
