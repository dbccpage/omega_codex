import Gln.Motives.Weights.Statement
import Gln.Motives.AbelianVarieties.ArithmeticSquare.Galois.CharacterCoefficient

noncomputable section
namespace Weights.Rep
open Weights.Statement Motives.Galois Module

section
variable (ℓ : ℕ) [Fact ℓ.Prime] {K L : Type} [Field K] [Field L] [Algebra K L]

def χ₁ : Gal(L/K) →* ℚ_[ℓ] :=
  (PadicInt.Coe.ringHom (p := ℓ)).toMonoidHom.comp <|
    (Units.coeHom _).comp ((cyclotomicCharacter L ℓ).comp (MulSemiringAction.toRingAut Gal(L/K) L))

@[simp] theorem coe_χ₁ : ⇑(χ₁ ℓ : Gal(L/K) →* _) = χ ℓ := rfl

def χHom (n : ℤ) : Gal(L/K) →* PadicAlgCl ℓ :=
  (zpowGroupHom n).comp ((algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).toMonoidHom.comp (χ₁ ℓ))

@[simp] theorem coe_χHom (n : ℤ) : ⇑(χHom ℓ n : Gal(L/K) →* _) = χPow ℓ n := rfl
end

variable {k k' G V U W : Type} [Field k] [Field k'] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  [AddCommGroup U] [Module k U] [FiniteDimensional k U] [AddCommGroup W] [Module k W] [FiniteDimensional k W]

def IsClassFun (f : G → k) : Prop := ∀ σ τ, f (σ * τ) = f (τ * σ)

omit [FiniteDimensional k V] in
theorem isClassFun_character (ρ : Representation k G V) : IsClassFun ρ.character := fun _ _ => ρ.char_mul_comm _ _

theorem ev_const_mul (c : k) (f : G → k) (x) : ev (fun g => c * f g) x = c * ev f x := by
  induction x using ring_induction with
  | of g => rw [ev_of, ev_of]
  | add x y hx hy => rw [map_add, map_add, hx, hy, mul_add]
  | smul r x h => rw [map_smul, map_smul, h, mul_smul_comm]

theorem coeff_iff {ψ : G →* k} {f a} :
    Coeff ψ f a ↔ ∃ μ, ev ψ μ = 1 ∧ ∀ g, ev (fun h => f (g * h)) μ = a * ψ g := by
  have e (g μ) : ev (fun h => f (g * h)) μ = ev f (.of k G g * μ) := by
    induction μ using ring_induction with
    | of h => rw [← map_mul, ev_of, ev_of]
    | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy]
    | smul r x h => rw [mul_smul_comm, map_smul, map_smul, h]
  refine exists_congr fun μ => and_congr_right fun _ => ⟨fun h g => by rw [e, h, ev_of], fun h x => ?_⟩
  induction x using ring_induction with
  | of g => rw [← e, h, ev_of]
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, mul_add]
  | smul r x h => rw [smul_mul_assoc, map_smul, map_smul, h, mul_smul_comm]

theorem coeff_smul {ψ : G →* k} {f a} (c : k) (h : Coeff ψ f a) : Coeff ψ (fun g => c * f g) (c * a) :=
  h.imp fun _ h => ⟨h.1, fun x => by rw [ev_const_mul, h.2, mul_assoc]⟩

theorem coeff_map_twist {ψ : G →* k} {f a} (j : k →+* k') (φ : G →* k') (h : Coeff ψ f a) :
    Coeff (φ * j.toMonoidHom.comp ψ) (fun g => φ g * j (f g)) (j a) := by
  have key (μ : MonoidAlgebra k G) : ∃ ν, ∀ f : G → k, ev (fun g => φ g * j (f g)) ν = j (ev f μ) := by
    induction μ using ring_induction with
    | of g => exact ⟨φ g⁻¹ • .of k' G g, fun f => by
        rw [map_smul, ev_of, ev_of, smul_eq_mul, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by simp [ha, hb]⟩
    | smul r x h => exact h.elim fun a ha => ⟨j r • a, by simp [ha]⟩
  obtain ⟨μ, h1, h2⟩ := coeff_iff.1 h
  obtain ⟨ν, hν⟩ := key μ
  refine coeff_iff.2 ⟨ν, (hν ψ).trans (by rw [h1, map_one]), fun g => ?_⟩
  simp [mul_assoc, ev_const_mul, hν, h2, mul_left_comm (j a)]

theorem coeff_unique {ψ : G →* k} {f a b} (hf : IsClassFun f) (ha : Coeff ψ f a) (hb : Coeff ψ f b) : a = b := by
  obtain ⟨μ, h1, h2⟩ := ha
  obtain ⟨ν, h3, h4⟩ := hb
  simpa [h2, h4, h1, h3] using ev_comm hf ν μ

theorem coeff_sum {ι : Type} {ψ : G →* k} (s : Finset ι) (c : ι → k) {f : ι → G → k} {a : ι → k}
    (hf : ∀ i ∈ s, IsClassFun (f i)) (h : ∀ i ∈ s, Coeff ψ (f i) (a i)) :
    Coeff ψ (fun g => ∑ i ∈ s, c i * f i g) (∑ i ∈ s, c i * a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact coeff_iff.2 ⟨.of k G 1, by rw [ev_of, map_one], fun g => by rw [ev_of]; simp⟩
  | insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hf h
    simp only [Finset.sum_insert hi]
    exact (coeff_smul (c i) h.1).add (ih hf.2 h.2) fun σ τ => by rw [hf.1 σ τ]

theorem coeff_map {ψ : G →* k} {f a} (j : k →+* k') (h : Coeff ψ f a) :
    Coeff (j.toMonoidHom.comp ψ) (fun g => j (f g)) (j a) := by
  simpa using coeff_map_twist j 1 h

theorem coeff_twist {ψ : G →* k} {f a} (φ : G →* k) (h : Coeff ψ f a) : Coeff (φ * ψ) (fun g => φ g * f g) a :=
  coeff_map_twist (.id k) φ h

def Chain (ρ : Representation k G V) (ψ : G →* k) (n : ℕ) : Prop :=
  ∃ A B : Fin n → Subrepresentation ρ, (∀ i, A i < B i) ∧ (∀ i j, i < j → B i ≤ A j) ∧
    ∀ i σ, ∀ v ∈ B i, ρ σ v - ψ σ • v ∈ A i

theorem Chain.le_rank {ρ : Representation k G V} {ψ : G →* k} {n μ} (c : Chain ρ ψ n) (h : ev ψ μ = 1) :
    n ≤ finrank k (LinearMap.range (ρ.asAlgebraHom μ)) := by
  obtain ⟨A, B, h1, h2, h3⟩ := c
  set R := LinearMap.range (ρ.asAlgebraHom μ)
  have lt (i) : finrank k ↥(R ⊓ (A i).toSubmodule) < finrank k ↥(R ⊓ (B i).toSubmodule) := by
    obtain ⟨v, hB, hA⟩ := SetLike.exists_of_lt (h1 i)
    have m (x) : ρ.asAlgebraHom x v - ev ψ x • v ∈ (A i).toSubmodule := by
      induction x using ring_induction with
      | of g => rw [ev_of, Representation.asAlgebraHom_of]; exact h3 i g v hB
      | add x y hx hy => simpa [add_smul, add_sub_add_comm] using add_mem hx hy
      | smul r x h => simpa [smul_sub, mul_smul] using Submodule.smul_mem _ r h
    have m := m μ
    rw [h, one_smul] at m
    refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (inf_le_inf_left _ (h1 i).le) fun l => hA ?_)
    exact ((A i).toSubmodule.sub_mem_iff_right
      (l ⟨⟨v, rfl⟩, ((B i).toSubmodule.sub_mem_iff_left hB).1 ((h1 i).le m)⟩).2).1 m
  simpa using Fintype.card_le_of_injective
    (fun i => (⟨_, (lt i).trans_le (Submodule.finrank_mono inf_le_left)⟩ : Fin (finrank k R)))
    (StrictMono.injective fun i j l => (lt i).trans_le (Submodule.finrank_mono (inf_le_inf_left _ (h2 i j l))))

theorem bddAbove_chain (ρ : Representation k G V) (ψ : G →* k) : BddAbove {n | Chain ρ ψ n} :=
  ⟨_, fun _ c => c.le_rank (ev_one ψ)⟩

theorem Chain.le {ρ : Representation k G V} {ψ : G →* k} {n} (c : Chain ρ ψ n) : n ≤ multiplicityOf ρ ψ :=
  le_csSup (bddAbove_chain ρ ψ) c

theorem chain_multiplicityOf (ρ : Representation k G V) (ψ : G →* k) : Chain ρ ψ (multiplicityOf ρ ψ) :=
  Nat.sSup_mem (s := {n | Chain ρ ψ n}) ⟨0, ⊥, ⊥, by simp⟩ (bddAbove_chain ρ ψ)

theorem multiplicityOf_le_finrank (ρ : Representation k G V) (ψ : G →* k) : multiplicityOf ρ ψ ≤ finrank k V :=
  ((chain_multiplicityOf ρ ψ).le_rank (ev_one ψ)).trans (Submodule.finrank_le _)

theorem chain_part (ρ : Representation k G V) (ψ : G →* k) : Chain ρ ψ (finrank k (part ψ ρ)) := by
  have e (σ) (v : part ψ ρ) : ρ σ v = ψ σ • v := End.mem_eigenspace_iff.1 ((Submodule.mem_iInf _).1 v.2 σ)
  let F (i) : Subrepresentation ρ := ⟨((finBasis k (part ψ ρ)).flag i).map (part ψ ρ).subtype, by
    rintro σ _ ⟨v, hv, rfl⟩
    exact ⟨ψ σ • v, Submodule.smul_mem _ _ hv, (e σ v).symm⟩⟩
  have m : StrictMono F := fun i j l =>
    Submodule.map_strictMono_of_injective (part ψ ρ).injective_subtype ((finBasis k (part ψ ρ)).flag_strictMono l)
  refine ⟨fun i => F i.castSucc, fun i => F i.succ, fun i => m Fin.castSucc_lt_succ, fun i j l => m.monotone l, ?_⟩
  rintro i σ _ ⟨v, -, rfl⟩
  rw [Submodule.subtype_apply, e]
  exact sub_self (ψ σ • (v : V)) ▸ (F _).toSubmodule.zero_mem

def quot {ρ : Representation k G V} (S : Subrepresentation ρ) : Representation k G (V ⧸ S.toSubmodule) :=
  ρ.quotient S.toSubmodule S.apply_mem_toSubmodule

theorem character_eq_add {ρ : Representation k G V} (S : Subrepresentation ρ) (g : G) :
    ρ.character g = S.toRepresentation.character g + (quot S).character g := 
  trace_eq_add _ _ (S.apply_mem_toSubmodule g)

omit [FiniteDimensional k V] in
theorem Chain.append {ρ : Representation k G V} {ψ : G →* k} {S : Subrepresentation ρ} {n m}
    (c : Chain S.toRepresentation ψ n) (c' : Chain (quot S) ψ m) : Chain ρ ψ (n + m) := by
  obtain ⟨A, B, h1, h2, h3⟩ := c
  obtain ⟨A', B', h1', h2', h3'⟩ := c'
  let u (X : Subrepresentation S.toRepresentation) : Subrepresentation ρ := ⟨X.toSubmodule.map S.toSubmodule.subtype, by
    rintro σ _ ⟨v, hv, rfl⟩
    exact ⟨_, X.apply_mem_toSubmodule σ hv, rfl⟩⟩
  let q (X : Subrepresentation (quot S)) : Subrepresentation ρ :=
    ⟨X.toSubmodule.comap S.toSubmodule.mkQ, fun σ v hv => X.apply_mem_toSubmodule σ hv⟩
  have hu : StrictMono u := fun X Y l =>
    Submodule.map_strictMono_of_injective S.toSubmodule.injective_subtype (show X.toSubmodule < Y.toSubmodule from l)
  have hq : StrictMono q := fun X Y l =>
    Submodule.comap_strictMono_of_surjective S.toSubmodule.mkQ_surjective (show X.toSubmodule < Y.toSubmodule from l)
  refine ⟨Fin.append (u ∘ A) (q ∘ A'), Fin.append (u ∘ B) (q ∘ B'), ?_⟩
  simp only [Fin.forall_fin_add, Fin.append_left, Fin.append_right]
  refine ⟨⟨fun i => hu (h1 i), fun i => hq (h1' i)⟩, ⟨fun i => ⟨fun j l => hu.monotone (h2 i j l), ?_⟩,
    fun i => ⟨fun j l => ?_, fun j l => hq.monotone (h2' i j (by simpa using l))⟩⟩, ?_, fun i σ v hv => h3' i σ _ hv⟩
  · rintro j - _ ⟨v, -, rfl⟩
    exact Submodule.le_comap_mkQ _ (A' j).toSubmodule v.2
  · simp [Fin.lt_def] at l; omega
  · rintro i σ _ ⟨v, hv, rfl⟩
    exact ⟨_, h3 i σ v hv, rfl⟩

omit [FiniteDimensional k V] in
theorem semisimple_of_forall {ρ : Representation k G V} (h : ∀ S : Subrepresentation ρ, S = ⊥ ∨ S = ⊤) :
    ρ.IsSemisimpleRepresentation :=
  ⟨fun S => by rcases h S with rfl | rfl; exacts [⟨⊤, isCompl_bot_top⟩, ⟨⊥, isCompl_top_bot⟩]⟩

theorem exists_chain (ρ : Representation k G V) (ψ : G →* k) : ∃ n μ, Chain ρ ψ n ∧ ev ψ μ = 1 ∧
    finrank k (LinearMap.range (ρ.asAlgebraHom μ)) ≤ n ∧ Coeff ψ ρ.character n := by
  induction hd : finrank k V using Nat.strong_induction_on generalizing V with | _ d ih
  by_cases! h : ∀ S : Subrepresentation ρ, S = ⊥ ∨ S = ⊤
  · obtain ⟨μ, h1, h2⟩ := exists_isProj ψ ρ (semisimple_of_forall h)
    exact ⟨_, μ, chain_part ρ ψ, h1, h2.range ▸ le_rfl, coeff_trace_semisimple ψ ρ (semisimple_of_forall h)⟩
  obtain ⟨S, h0, h1⟩ := h
  have l1 := Submodule.finrank_lt (Subrepresentation.toSubmodule_injective.ne h1)
  have l0 := mt Submodule.finrank_eq_zero.1 (Subrepresentation.toSubmodule_injective.ne h0)
  have := S.toSubmodule.finrank_quotient_add_finrank
  obtain ⟨n, μ, c, e, r, t⟩ := ih _ (by omega) S.toRepresentation rfl
  obtain ⟨m, ν, c', e', r', t'⟩ := ih _ (by omega) (quot S) rfl
  refine ⟨n + m, μ * ν, c.append c', by rw [ev_mul, e, e', one_mul], ?_, ?_⟩
  · have a (x) (v : S.toSubmodule) : (S.toRepresentation.asAlgebraHom x v : V) = ρ.asAlgebraHom x v := by
      induction x using ring_induction with
      | of g => simp only [Representation.asAlgebraHom_of]; rfl
      | add x y hx hy => simp [hx, hy]
      | smul r x h => simp [h]
    have b (x v) : (quot S).asAlgebraHom x (S.toSubmodule.mkQ v) = S.toSubmodule.mkQ (ρ.asAlgebraHom x v) := by
      induction x using ring_induction with
      | of g => simp only [Representation.asAlgebraHom_of]; rfl
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
      | smul r x h => simp only [map_smul, LinearMap.smul_apply, h]
    obtain ⟨s, hs⟩ := S.toSubmodule.mkQ.exists_rightInverse_of_surjective S.toSubmodule.range_mkQ
    refine (Submodule.finrank_mono ?_).trans ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add
      ((Submodule.finrank_map_le S.toSubmodule.subtype _).trans r)
      ((Submodule.finrank_map_le (ρ.asAlgebraHom μ ∘ₗ s) _).trans r')))
    rintro _ ⟨v, rfl⟩
    have m : ρ.asAlgebraHom ν v - s (S.toSubmodule.mkQ (ρ.asAlgebraHom ν v)) ∈ S.toSubmodule :=
      (Submodule.Quotient.eq _).1 (LinearMap.congr_fun hs _).symm
    exact Submodule.mem_sup.2 ⟨_, ⟨_, ⟨⟨_, m⟩, rfl⟩, a _ _⟩, _, ⟨_, ⟨_, b ν v⟩, rfl⟩, by simp⟩
  · rw [Nat.cast_add, funext (character_eq_add S)]
    exact t.add t' (isClassFun_character _)

theorem coeff_character (ρ : Representation k G V) (ψ : G →* k) : Coeff ψ ρ.character (multiplicityOf ρ ψ) := by
  obtain ⟨n, μ, c, h1, h2, h⟩ := exists_chain ρ ψ
  rwa [le_antisymm (((chain_multiplicityOf ρ ψ).le_rank h1).trans h2) c.le]

theorem multiplicityOf_pos_iff (ρ : Representation k G V) (ψ : G →* k) :
    0 < multiplicityOf ρ ψ ↔ ∃ A B : Subrepresentation ρ, A < B ∧ ∀ σ, ∀ v ∈ B, ρ σ v - ψ σ • v ∈ A := by
  refine ⟨fun h => ?_, fun ⟨A, B, l, h⟩ => Chain.le (n := 1) ⟨fun _ => A, fun _ => B, fun _ => l, by simp, fun _ => h⟩⟩
  obtain ⟨A, B, h1, -, h3⟩ := chain_multiplicityOf ρ ψ
  exact ⟨_, _, h1 ⟨0, h⟩, h3 _⟩

theorem isRoot_of_multiplicityOf_pos {ρ : Representation k G V} {ψ : G →* k} (h : 0 < multiplicityOf ρ ψ) (σ : G) :
    (ρ σ).charpoly.IsRoot (ψ σ) := by
  obtain ⟨A, B, l, h⟩ := (multiplicityOf_pos_iff ρ ψ).1 h
  obtain ⟨v, hB, hA⟩ := SetLike.exists_of_lt l
  rw [← End.hasEigenvalue_iff_isRoot_charpoly, End.hasEigenvalue_iff, End.eigenspace_def, Ne, LinearMap.ker_eq_bot]
  intro inj
  have m : ∀ x ∈ A.toSubmodule, (ρ σ - ψ σ • 1) x ∈ A.toSubmodule := fun x hx =>
    sub_mem (A.apply_mem_toSubmodule σ hx) (Submodule.smul_mem _ _ hx)
  obtain ⟨w, hw, e⟩ := (LinearMap.injOn_iff_surjOn m).1 inj.injOn (h σ v hB)
  exact hA (inj e ▸ hw)

theorem finrank_part_le (ρ : Representation k G V) (ψ : G →* k) : finrank k (part ψ ρ) ≤ multiplicityOf ρ ψ :=
  (chain_part ρ ψ).le

theorem multiplicityOf_semisimple {ρ : Representation k G V} (h : ρ.IsSemisimpleRepresentation) (ψ : G →* k) :
    multiplicityOf ρ ψ = finrank k (part ψ ρ) := by
  obtain ⟨μ, h1, h2⟩ := exists_isProj ψ ρ h
  exact le_antisymm (h2.range ▸ (chain_multiplicityOf ρ ψ).le_rank h1) (finrank_part_le ρ ψ)

variable [CharZero k]

theorem multiplicityOf_map {T : Type} [AddCommGroup T] [Module k' T] [FiniteDimensional k' T] (j : k →+* k')
    {ρ : Representation k G V} {τ : Representation k' G T} (h : ∀ g, τ.character g = j (ρ.character g))
    (ψ : G →* k) : multiplicityOf τ (fun g => j (ψ g)) = multiplicityOf ρ ψ := by
  have := coeff_map j (coeff_character ρ ψ)
  rw [← funext h] at this
  have := coeff_unique (isClassFun_character τ) (coeff_character τ _) this
  rw [← map_natCast j] at this
  exact Nat.cast_injective (j.injective this)

theorem multiplicityOf_congr {ρ : Representation k G V} {τ : Representation k G U}
    (h : ∀ g, τ.character g = ρ.character g) (ψ : G →* k) : multiplicityOf τ ψ = multiplicityOf ρ ψ :=
  multiplicityOf_map (.id k) h ψ

theorem multiplicityOf_add {ρ : Representation k G V} {ρ' : Representation k G W} {τ : Representation k G U}
    (h : ∀ g, τ.character g = ρ.character g + ρ'.character g) (ψ : G →* k) :
    multiplicityOf τ ψ = multiplicityOf ρ ψ + multiplicityOf ρ' ψ := by
  have := (coeff_character ρ ψ).add (coeff_character ρ' ψ) (isClassFun_character ρ)
  rw [← show τ.character = ρ.character + ρ'.character from funext h] at this
  exact_mod_cast coeff_unique (isClassFun_character τ) (coeff_character τ _) this

theorem multiplicityOf_sum {ι : Type} (s : Finset ι) {T : ι → Type} [∀ i, AddCommGroup (T i)] [∀ i, Module k (T i)]
    [∀ i, FiniteDimensional k (T i)] {ρ : ∀ i, Representation k G (T i)} {τ : Representation k G U}
    (h : ∀ g, τ.character g = ∑ i ∈ s, (ρ i).character g) (ψ : G →* k) :
    multiplicityOf τ ψ = ∑ i ∈ s, multiplicityOf (ρ i) ψ := by
  have := coeff_sum s 1 (fun i _ => isClassFun_character (ρ i)) fun i _ => coeff_character (ρ i) ψ
  simp only [Pi.one_apply, one_mul, ← h] at this
  exact_mod_cast coeff_unique (isClassFun_character τ) (coeff_character τ _) this

theorem multiplicityOf_twist {ρ : Representation k G V} {τ : Representation k G U} (φ : G →* k)
    (h : ∀ g, τ.character g = φ g * ρ.character g) (ψ : G →* k) :
    multiplicityOf τ (fun g => φ g * ψ g) = multiplicityOf ρ ψ := by
  have := coeff_twist φ (coeff_character ρ ψ)
  rw [← funext h] at this
  have e := coeff_unique (isClassFun_character τ) (coeff_character τ (φ * ψ)) this
  rw [Nat.cast_inj] at e
  exact e

section
variable {ℓ : ℕ} [Fact ℓ.Prime] {T : Type} [AddCommGroup T] [Module ℚ_[ℓ] T] [FiniteDimensional ℚ_[ℓ] T]

omit [FiniteDimensional ℚ_[ℓ] T] in
theorem overClosure_apply (ρ : Representation ℚ_[ℓ] G T) (g : G) : overClosure ρ g = (ρ g).baseChange (PadicAlgCl ℓ) := rfl

theorem character_overClosure (ρ : Representation ℚ_[ℓ] G T) (g : G) :
    (overClosure ρ).character g = algebraMap _ _ (ρ.character g) := by
  rw [Representation.character, overClosure_apply, LinearMap.trace_baseChange, Representation.character]

theorem charpoly_overClosure (ρ : Representation ℚ_[ℓ] G T) (g : G) :
    (overClosure ρ g).charpoly = (ρ g).charpoly.map (algebraMap _ _) := by
  rw [overClosure_apply, LinearMap.charpoly_baseChange]
end

end Weights.Rep
