import Gln.Motives.AbelianVarieties.Shtukas.Gluing.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Gluing.Orbit
import Gln.Motives.AbelianVarieties.Shtukas.Gluing.IndependentElements
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Adic

set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Gluing
open Filter TensorProduct Theta

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι ι' κ κ' μ μ' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {M : Type} [AddCommGroup M] [Module ℤ_[ℓ] M] {n : ℕ}

section
variable [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] [Fintype μ] [DecidableEq μ]

theorem onTate_onTate (g : Matrix μ' ι' ℤ_[ℓ]) (f : Matrix ι' ι ℤ_[ℓ]) (z) : onTate M g (onTate M f z) = onTate M (g * f) z := by
  simp [onTate, LinearMap.rTensor_comp]

theorem onTate_one (z) : onTate M (1 : Matrix ι ι ℤ_[ℓ]) z = z := by simp [onTate]

theorem onTate_sum {α : Type} (s : Finset α) (f : α → Matrix ι' ι ℤ_[ℓ]) (z) :
    onTate M (∑ k ∈ s, f k) z = ∑ k ∈ s, onTate M (f k) z := by
  induction s using Finset.cons_induction <;> simp_all [onTate]

theorem sandwich_sandwich (g' : Matrix μ' κ' ℤ_[ℓ]) (g : Matrix κ' ι' ℤ_[ℓ]) (c : TensorLinearMaps ℓ ι ι' M) (f : Matrix ι κ ℤ_[ℓ])
    (f' : Matrix κ μ ℤ_[ℓ]) : sandwich g' (sandwich g c f) f' = sandwich (g' * g) c (f * f') :=
  LinearMap.ext fun z => by simp only [sandwich, LinearMap.comp_apply, onTate_onTate]

@[simp] theorem sandwich_one (c : TensorLinearMaps ℓ ι ι' M) : sandwich 1 c 1 = c :=
  LinearMap.ext fun z => by simp only [sandwich, LinearMap.comp_apply, onTate_one]

theorem sandwich_sum {α β : Type} (s : Finset α) (t : Finset β) (g : α → Matrix κ' ι' ℤ_[ℓ]) (c : TensorLinearMaps ℓ ι ι' M)
    (f : β → Matrix ι κ ℤ_[ℓ]) : sandwich (∑ j ∈ s, g j) c (∑ k ∈ t, f k) = ∑ j ∈ s, ∑ k ∈ t, sandwich (g j) c (f k) :=
  LinearMap.ext fun z => by
    simp only [sandwich, LinearMap.comp_apply, LinearMap.sum_apply]
    rw [onTate_sum, onTate_sum]
    simp only [map_sum]

@[simps] def sandwichL (g : Matrix κ' ι' ℤ_[ℓ]) (f : Matrix ι κ ℤ_[ℓ]) : TensorLinearMaps ℓ ι ι' M →ₗ[ℤ_[ℓ]] TensorLinearMaps ℓ κ κ' M where
  toFun c := sandwich g c f
  map_add' _ _ := LinearMap.ext fun _ => map_add (onTate M g) _ _
  map_smul' _ _ := LinearMap.ext fun _ => map_smul (onTate M g) _ _

theorem sandwich_lTensor (g : Matrix κ' ι' ℤ_[ℓ]) (r : Module.End ℤ_[ℓ] M) (c : TensorLinearMaps ℓ ι ι' M) (f : Matrix ι κ ℤ_[ℓ]) :
    sandwich g (r.lTensor _ ∘ₗ c) f = r.lTensor _ ∘ₗ sandwich g c f := by
  simp only [sandwich, ← LinearMap.comp_assoc, onTate, LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]

theorem entry_lTensor (r : Module.End ℤ_[ℓ] M) (c : TensorLinearMaps ℓ ι ι' M) (l) : entry (r.lTensor _ ∘ₗ c) l = entry c (l ∘ₗ r) := by
  ext j k
  simp only [entry, Matrix.of_apply, LinearMap.comp_apply]
  induction c _ <;> simp_all

theorem entry_sandwich (g : Matrix κ' ι' ℤ_[ℓ]) (c : TensorLinearMaps ℓ ι ι' M) (f : Matrix ι κ ℤ_[ℓ]) (l) :
    entry (sandwich g c f) l = g * entry c l * f := by
  have h1 (j z) : contract M (Pi.single j 1) (onTate M g z) = ∑ a, g j a • contract M (Pi.single a (1 : ℤ_[ℓ])) z := by
    induction z with
    | add a b ha hb => simp only [map_add, ha, hb, smul_add, Finset.sum_add_distrib]
    | tmul t y => simp [smul_smul, ← Finset.sum_smul, Matrix.mulVec, dotProduct, Pi.single_apply]
  have h2 (k) : onTate ℤ_[ℓ] f (Pi.single k 1 ⊗ₜ 1) = ∑ a, f a k • (Pi.single a 1 : ι → ℤ_[ℓ]) ⊗ₜ[ℤ_[ℓ]] (1 : ℤ_[ℓ]) := by
    simp only [LinearMap.rTensor_tmul, smul_tmul', ← sum_tmul]
    congr 1; ext; simp [Pi.single_apply]
  ext j k
  simp only [entry, sandwich, Matrix.of_apply, LinearMap.comp_apply, h2, map_sum, map_smul, h1, Matrix.mul_apply, smul_eq_mul,
    mul_comm]

end

theorem twist_twist (g g' : GL ι ℤ_[ℓ]) (r r' : Module.End ℤ_[ℓ] M) (c) :
    twist g r (twist g' r' c) = twist (g * g') (r * r') c := by
  simp only [twist, sandwich_lTensor, sandwich_sandwich, mul_inv_rev, Units.val_mul, Module.End.mul_eq_comp,
    LinearMap.lTensor_comp, LinearMap.comp_assoc]

theorem twist_one (c : TensorLinearMaps ℓ ι ι M) : twist 1 1 c = c := by simp [twist, Module.End.one_eq_id]

variable (ℓ ι M n) in
abbrev ResiduePairHom := Res ℤ_[ℓ] ((ι → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] ℤ_[ℓ]) n →+ Res ℤ_[ℓ] ((ι → ℤ_[ℓ]) ⊗[ℤ_[ℓ]] M) n

def tw (g : GL ι ℤ_[ℓ]) (r : Module.End ℤ_[ℓ] M) (c : ResiduePairHom ℓ ι M n) : ResiduePairHom ℓ ι M n :=
  (Res.map n (r.lTensor _)).comp <| (Res.map n (onTate M g.val)).comp <| c.comp (Res.map n (onTate ℤ_[ℓ] g⁻¹.val))

theorem tw_map (g : GL ι ℤ_[ℓ]) (r : Module.End ℤ_[ℓ] M) (c) : tw g r (Res.map n c) = Res.map n (twist g r c) :=
  Res.hom_ext fun _ => rfl

theorem tw_tw (g g' : GL ι ℤ_[ℓ]) (r r' : Module.End ℤ_[ℓ] M) (c : ResiduePairHom ℓ ι M n) : tw g r (tw g' r' c) = tw (g * g') (r * r') c := by
  obtain ⟨c, rfl⟩ := Res.exists_map c
  simp only [tw_map, twist_twist]

theorem tw_one (c : ResiduePairHom ℓ ι M n) : tw 1 1 c = c := by
  obtain ⟨c, rfl⟩ := Res.exists_map c
  simp only [tw_map, twist_one]

theorem modN_eq_iff {A B : Matrix ι ι ℤ_[ℓ]} : padicMatrixToZModPow n A = padicMatrixToZModPow n B ↔ ∀ j k, (ℓ : ℤ_[ℓ]) ^ n ∣ A j k - B j k :=
  Matrix.ext_iff.symm.trans <| forall₂_congr fun _ _ => Adic.toZMod_eq_iff (R := ℤ_[ℓ])

theorem modN_mul (A B : Matrix ι ι ℤ_[ℓ]) : padicMatrixToZModPow n (A * B) = padicMatrixToZModPow n A * padicMatrixToZModPow n B := Matrix.map_mul

theorem modN_one : padicMatrixToZModPow n (1 : Matrix ι ι ℤ_[ℓ]) = 1 := by simp [padicMatrixToZModPow]

theorem map_onTate_eq_id {A : Matrix ι ι ℤ_[ℓ]} (h : padicMatrixToZModPow n A = 1) : Res.map n (onTate M A) = .id _ := by
  choose B e using modN_eq_iff.1 (h.trans modN_one.symm)
  obtain rfl : A = 1 + (ℓ : ℤ_[ℓ]) ^ n • Matrix.of B := by ext j k; simp [← e]
  rw [← Res.map_id, Res.map_eq_map]
  exact fun z => ⟨onTate M (.of B) z, by simp [onTate, -Matrix.smul_of]⟩

theorem tw_eq_self {g : GL ι ℤ_[ℓ]} {r : Module.End ℤ_[ℓ] M} (hg : padicMatrixToZModPow n g.val = 1) (hr : ∀ y, r y - y ∈ mults ℤ_[ℓ] M n)
    (c : ResiduePairHom ℓ ι M n) : tw g r c = c := by
  have hg' : padicMatrixToZModPow n g⁻¹.val = 1 := by rw [← mul_one (padicMatrixToZModPow _ _), ← hg, ← modN_mul, g.inv_mul, hg, modN_one]
  have : Res.map n (r.lTensor (ι → ℤ_[ℓ])) = .id _ := by
    rw [← Res.map_id, Res.map_eq_map]
    intro z
    induction z with
    | add a b ha hb => rw [map_add, map_add, add_sub_add_comm]; exact add_mem ha hb
    | tmul t y => simpa [tmul_sub] using map_mem_mults (TensorProduct.mk ℤ_[ℓ] _ M t) (hr y)
  rw [tw, map_onTate_eq_id hg, map_onTate_eq_id hg', this]
  rfl

theorem modN_entry {c c' : TensorLinearMaps ℓ ι ι M} (h : Res.map n c = Res.map n c') (l) : padicMatrixToZModPow n (entry c l) = padicMatrixToZModPow n (entry c' l) :=
  modN_eq_iff.2 fun j k => by
    have := mem_mults_self.1 (map_mem_mults (l ∘ₗ contract M (Pi.single j 1)) (Res.map_eq_map.1 h (Pi.single k 1 ⊗ₜ 1)))
    rwa [map_sub] at this

theorem exists_gen [Module.Finite ℤ_[ℓ] M] [Module.Free ℤ_[ℓ] M] : ∃ r, ∀ n, Gen (ResiduePairHom ℓ ι M n) r := by
  obtain ⟨r, e, h⟩ := Module.Finite.exists_fin (R := ℤ_[ℓ]) (M := TensorLinearMaps ℓ ι ι M)
  refine ⟨r, fun n => ⟨fun k => Res.map n (e k), fun c => ?_⟩⟩
  obtain ⟨c, rfl⟩ := Res.exists_map c
  obtain ⟨z, rfl⟩ := (Submodule.top_le_span_range_iff_forall_exists_fun _).1 h.ge c
  refine ⟨fun k => (Adic.toZMod n (z k)).val, ?_⟩
  rw [Res.map_sum]
  refine Finset.sum_congr rfl fun k _ => AddMonoidHom.ext fun y => ?_
  rw [Res.map_smul, natCast_zsmul]
  exact (Res.smul_eq_nsmul (z k) _).symm

instance [Module.Finite ℤ_[ℓ] M] : Finite (ResiduePairHom ℓ ι M n) := .of_injective _ DFunLike.coe_injective

namespace Rational
variable {X : Family ℓ ι} (D : Rational X)

theorem conj_one (x) : D.conj 1 x = x := D.injective (D.coord_conj ..)

theorem conj_mul (σ τ x) : D.conj (σ * τ) x = D.conj σ (D.conj τ x) := D.injective (by simp only [D.coord_conj]; rfl)

theorem gal_one (x) : D.gal 1 x = 1 := by simpa [conj_one] using D.gal_mul 1 1 x

theorem exists_fixing (x) : ∃ H : OpenSubgroup GalQ, ∀ σ ∈ H, D.conj σ x = x := by
  refine ⟨⟨⨅ k, MulAction.stabilizer GalQ (D.coord x k), ?_⟩, fun σ h => D.injective ?_⟩
  · change IsOpen ((⨅ k, _ : Subgroup GalQ) : Set GalQ)
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun k => stabilizer_isOpen_of_isIntegral _
  · rw [D.coord_conj]; exact funext (Subgroup.mem_iInf.1 h)

structure Near (v : AlgebraicPrime) (Δ : ℝ) (x x' : X.Pt) : Prop where
  prime : v.p.Prime
  large : D.p₀ ≤ v.p
  pos : 0 < Δ
  close : Close v Δ (D.coord x) (D.coord x')

variable {D} {v : AlgebraicPrime} {Δ : ℝ} {x x' : X.Pt}

theorem Near.log_pos (h : D.Near v Δ x x') : 0 < Real.log v.p := Real.log_pos (Nat.one_lt_cast.2 h.prime.one_lt)

theorem Near.cong (h : D.Near v Δ x x') : X.Cong v (Δ / Real.log v.p) x x' :=
  D.cong h.prime h.large (div_pos h.pos h.log_pos) (by rw [div_mul_cancel₀ _ h.log_pos.ne']; exact h.close)

theorem Near.conj (h : D.Near v Δ x x') (σ : GalQ) : D.Near (σ • v) Δ (D.conj σ x) (D.conj σ x') :=
  ⟨h.prime, h.large, h.pos, fun k => by simpa [D.coord_conj] using h.close k⟩

end Rational

variable {X : Family ℓ ι} {G : Subgroup GalQ} {ρ : GalQ → Module.End ℤ_[ℓ] M}

@[ext] structure Pair (D : Rational X) (a : IsAction G ρ) (κ : Type) (n : ℕ) where
  x : X.Pt
  c : κ → ResiduePairHom ℓ ι M n

namespace Pair
variable {D : Rational X} {a : IsAction G ρ}

instance : SMul G (Pair D a κ n) := ⟨fun σ b => ⟨D.conj σ b.x, fun k => tw (D.gal σ b.x) (ρ σ) (b.c k)⟩⟩

@[simp] theorem smul_x (σ : G) (b : Pair D a κ n) : (σ • b).x = D.conj σ b.x := rfl
@[simp] theorem smul_c (σ : G) (b : Pair D a κ n) (k) : (σ • b).c k = tw (D.gal σ b.x) (ρ σ) (b.c k) := rfl

instance : MulAction G (Pair D a κ n) where
  one_smul b := Pair.ext (D.conj_one _) (funext fun k => by simp [D.gal_one, a.one, tw_one])
  mul_smul σ τ b := Pair.ext (D.conj_mul ..) (funext fun k => by simp [D.gal_mul, a.mul _ σ.2 _ τ.2, tw_tw])

theorem isOpen_stab (b : Pair D a κ n) : IsOpen (stab G b : Set GalQ) := by
  obtain ⟨H₁, h₁⟩ := D.exists_fixing b.x
  obtain ⟨H₂, h₂⟩ := D.continuous b.x n
  obtain ⟨H₃, h₃⟩ := a.continuous n
  refine Subgroup.isOpen_of_openSubgroup _ (U := ⟨G, a.isOpen⟩ ⊓ H₁ ⊓ H₂ ⊓ H₃) ?_
  rintro σ ⟨⟨⟨g, m₁⟩, m₂⟩, m₃⟩
  exact ⟨⟨σ, g⟩, Pair.ext (h₁ σ m₁) (funext fun k => tw_eq_self (h₂ σ m₂) (h₃ σ g m₃) _), rfl⟩

structure Rel (Δ : ℝ) (v : AlgebraicPrime) (b b' : Pair D a κ n) : Prop where
  near : D.Near v Δ b.x b'.x
  eq (k) : b'.c k = tw (X.carry v b.x b'.x) 1 (b.c k)

theorem Rel.smul {Δ v} {b b' : Pair D a κ n} (h : Rel Δ v b b') (σ : G) : Rel Δ (σ.1 • v) (σ • b) (σ • b') :=
  ⟨h.near.conj σ, fun k => by
    simp only [smul_c, smul_x, h.eq, tw_tw, mul_one, one_mul, D.gal_carry σ (div_pos h.near.pos h.near.log_pos) h.near.cong]⟩

theorem exists_rel {Δ v x} (b : Pair D a κ n) (h : D.Near v Δ b.x x) : ∃ b', b'.x = x ∧ Rel Δ v b b' :=
  ⟨⟨x, fun k => tw (X.carry v b.x x) 1 (b.c k)⟩, rfl, h, fun _ => rfl⟩

variable (D a κ n) in
theorem exists_over [Fintype κ] [Module.Finite ℤ_[ℓ] M] {r : ℕ} (g : Gen (ResiduePairHom ℓ ι M n) r) (Z : Finset (Fin D.m → Qbar)) :
    ∃ T : Finset (Pair D a κ n), (∀ b, b ∈ T ↔ D.coord b.x ∈ Z) ∧ ∀ f : _ → ℝ, (∀ z, 0 ≤ f z) →
      ∑ b ∈ T, f (D.coord b.x) ≤ ((ℓ : ℝ) ^ n) ^ (r * Fintype.card κ) * ∑ z ∈ Z, f z := by
  classical
  let _ := Fintype.ofFinite (ResiduePairHom ℓ ι M n)
  let e (b : Pair D a κ n) := (D.coord b.x, b.c)
  have inj : e.Injective := fun b b' h => Pair.ext (D.injective (congrArg Prod.fst h)) (congrArg Prod.snd h)
  refine ⟨(Z ×ˢ .univ).preimage e inj.injOn, by simp [e], fun f h => ?_⟩
  have le : Fintype.card (ResiduePairHom ℓ ι M n) ≤ (ℓ ^ n) ^ r :=
    g.card_le (b := (ℓ ^ n : ℕ)) (y := 0) (Nat.cast_ne_zero.2 (NeZero.ne _)) fun c _ =>
      (natCast_zsmul ..).trans (AddMonoidHom.ext fun y => Res.pow_nsmul_eq_zero (c y))
  refine (Finset.sum_preimage' e _ inj.injOn fun z => f z.1).trans_le <|
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => h _).trans ?_
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul, pow_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_left le _) (h z)

end Pair
end ShtukaTheory.Gluing
