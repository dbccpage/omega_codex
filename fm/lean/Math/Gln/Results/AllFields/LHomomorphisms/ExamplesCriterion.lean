import Gln.Results.AllFields.LHomomorphisms.ExamplesStatement
import Gln.Results.AllFields.LGroups.Main

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex Kronecker
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.Ex
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory FunctorialOperations LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal GalOver)
open AutomorphicTensorProduct (Isob dualI twI)
open BaseChangeAndInduction (cjI)
open Topology

variable {k K : Fld} {s s' m : ℕ} {E : Fin s → Fld} {E' : Fin s' → Fld} {n : Fin s → ℕ} {n' : Fin s' → ℕ}

variable (k E n) in
abbrev Reg : Subalgebra ℂ (ComplexDualGroup k E n → ℂ) := Algebra.adjoin ℂ {φ | ∃ i t b c, (φ = fun a : ComplexDualGroup k E n => (a i t).val b c) ∨ φ = fun a => (a i t)⁻¹.val b c}

theorem entry_mem (i t b c) : (fun a => (a i t).val b c) ∈ Reg k E n := Algebra.subset_adjoin ⟨i, t, b, c, .inl rfl⟩
theorem entry_inv_mem (i t b c) : (fun a => (a i t)⁻¹.val b c) ∈ Reg k E n := Algebra.subset_adjoin ⟨i, t, b, c, .inr rfl⟩

theorem pull {F : ComplexDualGroup k E n → ComplexDualGroup k E' n'} (a : ∀ i t b c, (fun g => (F g i t).val b c) ∈ Reg k E n) (b : ∀ i t b c, (fun g => (F g i t)⁻¹.val b c) ∈ Reg k E n)
    {φ} (h : φ ∈ Reg k E' n') : (fun g => φ (F g)) ∈ Reg k E n := by
  refine Algebra.adjoin_induction (p := fun φ _ => (fun g => φ (F g)) ∈ Reg k E n) ?_ (fun c => algebraMap_mem _ c) (fun _ _ _ _ => add_mem) (fun _ _ _ _ => mul_mem) h
  rintro _ ⟨i, t, p, q, rfl | rfl⟩
  exacts [a i t p q, b i t p q]

theorem ev_field {N : Fld} (_ : FiniteDimensional ℚ N) : ∀ᶠ g : Gal k in 𝓝 1, g.1 ∈ Gal N :=
  (N.fixingSubgroup_isOpen.preimage continuous_subtype_val).mem_nhds (one_mem N.fixingSubgroup)

theorem ev_fix [NumberField K] : ∀ᶠ g : Gal k in 𝓝 1, ∀ t : Emb k K, g • t = t :=
  let ⟨_, fd, h⟩ := LGroupRepresentations.exists_fix (k := k) (K := K); (ev_field fd).mono h

theorem inv_mul_smul {G T : Type} [Group G] [MulAction G T] (a b : G) (t : T) : (a * b)⁻¹ • t = b⁻¹ • a⁻¹ • t := by rw [_root_.mul_inv_rev, mul_smul]
theorem mul_left (a b : ComplexLGroup k E n) (i t) : (a * b).left i t = a.left i t * b.left i (a.right⁻¹ • t) := rfl

theorem comp {s₀ : ℕ} {E₀ : Fin s₀ → Fld} {n₀} {u : ComplexLGroup k E n →* ComplexLGroup k E' n'} {v : ComplexLGroup k E₀ n₀ →* ComplexLGroup k E n} (hu : IsLHomomorphism u) (hv : IsLHomomorphism v) : IsLHomomorphism (u.comp v) :=
  ⟨fun a => (hu.1 _).trans (hv.1 a), fun m r a => hv.2 m _ (hu.2 m r a)⟩

theorem exists_hom (M : ComplexLGroup k E n → ∀ j, Emb k (E' j) → LocalLanglandsTheory.Mat (n' j)) (mul : ∀ a b j t, M (a * b) j t = M a j t * M b j (a.right⁻¹ • t))
    (ev : ∀ᶠ g : Gal k in 𝓝 1, ∀ j t, M ⟨1, g⟩ j t = 1) (reg : ∀ j t p q, (fun a => M ⟨a, 1⟩ j t p q) ∈ Reg k E n) :
    ∃ u : ComplexLGroup k E n →* ComplexLGroup k E' n', IsLHomomorphism u ∧ ∀ a j t, ((u a).left j t).val = M a j t := by
  have inv (a j t) : M a j t * M a⁻¹ j (a.right⁻¹ • t) = 1 := by
    rw [← mul, mul_inv_cancel]
    exact ev.self_of_nhds j t
  let u : ComplexLGroup k E n →* ComplexLGroup k E' n' := .mk' (fun a => ⟨fun j t => ⟨_, _, inv a j t, mul_eq_one_comm.1 (inv a j t)⟩, a.right⟩) fun a b =>
    SemidirectProduct.ext (funext₂ fun j t => Units.ext (mul a b j t)) rfl
  refine ⟨u, ⟨fun _ => rfl, fun m r ⟨⟨N, fd, h⟩, h'⟩ => ⟨LGroupRepresentations.exists_field (S := {g | r (u ⟨1, g⟩) = 1}) ?_, fun p q => ?_⟩⟩, fun _ _ _ => rfl⟩
  · filter_upwards [ev, ev_field fd] with g a b
    exact (congrArg r (show u ⟨1, g⟩ = ⟨1, g⟩ from SemidirectProduct.ext (funext₂ fun j t => Units.ext (a j t)) rfl)).trans (h g b)
  · refine pull (F := fun a => (u ⟨a, 1⟩).left) reg (fun j t b c => ?_) (h' p q)
    have e (a : ComplexDualGroup k E n) : ((u ⟨a, 1⟩).left j t)⁻¹.val = M ⟨a⁻¹, 1⟩ j t :=
      congrArg₂ (fun x y => M x j y) (map_inv SemidirectProduct.inl a).symm (inv_smul_eq_iff.2 (one_smul _ t).symm)
    simp only [e]
    exact pull (F := fun a => a⁻¹) entry_inv_mem entry_mem (reg j t b c)

theorem entry_conj {a b c : ComplexLGroup k E n} (e : a * b = b * c) {i t} (h : a.right⁻¹ • t = t) : (a.left i t).val.trace = (c.left i (b.right⁻¹ • t)).val.trace := by
  have e1 := mul_left a b i t
  rw [e, mul_left, h] at e1
  rw [eq_mul_inv_of_mul_eq e1.symm, Units.val_mul, Units.val_mul, trace_units_conj]

variable [NumberField k] [NumberField K] [∀ i, NumberField (E i)] [∀ i, NumberField (E' i)]

omit [∀ i, NumberField (E i)] in
theorem of_hom {u : ComplexLGroup k E n →* ComplexLGroup k E' n'} (le : ∀ j, k ≤ E' j) (hu : IsLHomomorphism u) (j) :
    (∀ᶠ g : Gal k in 𝓝 1, ∀ t, ((u ⟨1, g⟩).left j t).val = 1) ∧ ∀ t p q, (fun a => ((u ⟨a, 1⟩).left j t).val p q) ∈ Reg k E n := by
  obtain ⟨⟨r, hr⟩, -, h⟩ := representations k s' E' le n' j
  obtain ⟨⟨N, fd, a⟩, b⟩ := hu.2 _ r ((h _ r).1 hr).2.1
  obtain ⟨e, he⟩ := hr
  have val (a t) (o : a.right • t = t) (p q) : ((u a).left j t).val p q = (r.comp u a).val (e (t, p)) (e (t, q)) :=
    ((he (u a) _ _ p q).trans (ite_eq_left (by rwa [hu.1]))).symm
  refine ⟨?_, fun t p q => ?_⟩
  · filter_upwards [ev_field fd, ev_fix (K := E' j)] with g x y t
    ext p q
    rw [val _ t (y t), a g x]
    simp [one_apply]
  · simp only [val ⟨_, 1⟩ t (one_smul _ t)]
    exact b _ _

structure PrimeCharacterConditions : Prop where
  pt (k : Fld) [NumberField k] {Q : Ideal (𝓞 Qb)} : Q.IsMaximal → ∃ v, ∃ b ∈ Gal k, Q = b • (ptV k v).P
  max (b : GQ) {Q : Ideal (𝓞 Qb)} : Q.IsMaximal → (b • Q).IsMaximal
  deg {k : Fld} [NumberField k] (v) (a b : WW k (ptV k v).P) : deg k (ptV k v).P (a * b) = deg k (ptV k v).P a + deg k (ptV k v).P b
  conj {k : Fld} [NumberField k] {A : Isob k} {Q : Ideal (𝓞 Qb)} {g u : GQ} {c} : Q.IsMaximal → u ∈ Gal k → characterAt A (u⁻¹ • Q) (u⁻¹ * g * u) c = characterAt A Q g c
  off {k : Fld} [NumberField k] {A : Isob k} {Q : Ideal (𝓞 Qb)} {g : GQ} {c} : Q.IsMaximal → g ∉ Gal k → characterAt A Q g c = 0
  res {k K : Fld} [NumberField k] [NumberField K] {h : k ≤ K} {A X} {Q : Ideal (𝓞 Qb)} {g : GQ} {c} : Q.IsMaximal → Transfer.IsBaseChange h A X → g ∈ Gal K → characterAt X Q g c = characterAt A Q g c
  ind {k K : Fld} [NumberField k] [NumberField K] {h : k ≤ K} {A X} {Q : Ideal (𝓞 Qb)} {g u : GQ} {c} : Q.IsMaximal → Transfer.IsInduction h X A → u ∈ Gal k →
    characterAt A Q g c = ∑ y : Emb k K, characterAt X ((u * y.out)⁻¹ • Q) ((u * y.out)⁻¹ * g * (u * y.out)) c
  mul {k : Fld} [NumberField k] {A B Y : Isob k} {Q : Ideal (𝓞 Qb)} {g : GQ} {c} : Q.IsMaximal → IsProduct A B Y → characterAt Y Q g c = characterAt A Q g c * characterAt B Q g c
  tw {k : Fld} [NumberField k] (χ : Gal k →* ℂˣ) (N : Fld) : FiniteDimensional ℚ N → (∀ g, g.1 ∈ Gal N → χ g = 1) → (∃ η, IsArt χ η) ∧ ∀ η A v c (g : Gal k), IsArt χ η → g.1 ∈ WW k (ptV k v).P →
    characterAt (twI η A) (ptV k v).P g c = χ g * characterAt A (ptV k v).P g c
  cj {k : Fld} [NumberField k] (A : Isob k) (θ : k ≃+* k) (a : GQ) (v c g) : (∀ y, (θ y : Qb) = a⁻¹ y) → g ∈ WW k (ptV k v).P →
    characterAt (cjI θ A) (ptV k v).P g c = characterAt A (a⁻¹ • (ptV k v).P) (a⁻¹ * g * a) c
  aut {k N : Fld} [NumberField k] [NumberField N] (a : Gal k) : GalOver k N → ∃ θ : N ≃+* N, ∀ y, (θ y : Qb) = (a : GQ)⁻¹ y
  members {k : Fld} [NumberField k] (A : Isob k) : ∃ (s : ℕ) (f : Fin s → Isob k) (x : Fin s → ℝ), (∀ i, AutomorphicTensorProduct.Unit (f i) ∧ (f i).card = 1) ∧ A = ∑ i, (f i).map (normTwist (x i))

structure IsPar {Q : Ideal (𝓞 Qb)} (φ : WW k Q × SU2 →* ComplexLGroup k E n) (B : ∀ i, Isob (E i)) : Prop where
  right : ∀ g, ((φ g).right : GQ) = g.1
  entry : ∀ g i (t : Gal k), (t : GQ)⁻¹ * g.1 * t ∈ Gal (E i) → ((φ g).left i t).val.trace = characterAt (B i) ((t : GQ)⁻¹ • Q) ((t : GQ)⁻¹ * g.1 * t) g.2

omit [NumberField k] in
theorem IsPar.one {Q : Ideal (𝓞 Qb)} {φ : WW k Q × SU2 →* ComplexLGroup k E n} {B} (p : IsPar φ B) (g i) (h : g.1.1 ∈ Gal (E i)) :
    ((φ g).left i (1 : Gal k)).val.trace = characterAt (B i) Q g.1 g.2 := by
  simpa only [OneMemClass.coe_one, inv_one, one_mul, mul_one, one_smul] using p.entry g i 1 (Hom.one_mid h)

theorem exists_twist (S : PrimeCharacterConditions) {f : ∀ i, Isob (E i)} (x : Fin s → ℝ) (l : Lift.Parameters k f) (v) : ∃ T : WW k (ptV k v).P × SU2 →* _, ∀ g, T g = normTwistFinite x l v g :=
  ⟨Std.twist x (l.fin v) (fun g => deg k (ptV k v).P g.1 * Real.log (ptV k v).q) fun a b => by
    rw [Prod.fst_mul, Subgroup.coe_mul, S.deg, Int.cast_add, add_mul], fun _ => rfl⟩

theorem exists_move {G C : Type} [Group G] [Group C] {A B : Subgroup G} {b : G} (mem : ∀ g ∈ A, b⁻¹ * g * b ∈ B) :
    ∃ ψ : A × C →* B × C, (∀ g, ((ψ g).1 : G) = b⁻¹ * g.1 * b) ∧ ∀ g, (ψ g).2 = g.2 :=
  ⟨.mk' (fun g => (⟨_, mem _ g.1.2⟩, g.2)) fun g g' => Prod.ext (Subtype.ext (by
    simp only [Prod.fst_mul, Subgroup.coe_mul]
    group)) rfl, fun _ => rfl, fun _ => rfl⟩

theorem exists_conj {G H : Type} [Group G] [Group H] (T : G →* H) (b : H) : ∃ φ : G →* H, ∀ g, φ g = b * T g * b⁻¹ := ⟨(MulAut.conj b).toMonoidHom.comp T, fun _ => rfl⟩

theorem exists_par (S : PrimeCharacterConditions) {f : ∀ i, Isob (E i)} (hf : ∀ i, k ≤ E i ∧ AutomorphicTensorProduct.Unit (f i)) (x : Fin s → ℝ) {Q : Ideal (𝓞 Qb)} (hQ : Q.IsMaximal) :
    ∃ φ : WW k Q × SU2 →* ComplexLGroup k E fun i => AutomorphicTensorProduct.rank (f i),
      (∀ {s' : ℕ} {E' : Fin s' → Fld} [∀ i, NumberField (E' i)] {n'} {u : _ →* ComplexLGroup k E' n'} {A}, IsLHomomorphism u → IsTransfer f x u A → IsPar (u.comp φ) A) ∧
      ∀ {m : ℕ} {r : _ →* GL (Fin m) ℂ} {Y}, IsComplexLift f x r Y → ∀ g, (r (φ g)).val.trace = characterAt Y Q g.1 g.2 := by
  obtain ⟨-, -, ⟨l⟩, -⟩ := exactLifts.2.2.2.2.2.2.1 k s E f hf
  obtain ⟨v, b, hb, e⟩ := S.pt k hQ
  replace e : (ptV k v).P = b⁻¹ • Q := by rw [e, inv_smul_smul]
  obtain ⟨T, hT⟩ := exists_twist S x l v
  obtain ⟨ψ, ψ₁, ψ₂⟩ := exists_move (C := SU2) (A := WW k Q) (B := WW k (ptV k v).P) (b := b) fun g o => by
    rw [e]
    exact (Ind.conj_mem hQ hb _).1.2 o
  obtain ⟨β, rfl⟩ : ∃ β : ComplexLGroup k E fun i => AutomorphicTensorProduct.rank (f i), (β.right : GQ) = b := ⟨⟨1, ⟨b, hb⟩⟩, rfl⟩
  obtain ⟨φ, val⟩ := exists_conj (T.comp ψ) β
  simp only [MonoidHom.comp_apply, hT] at val
  have right (g) : ((φ g).right : GQ) = g.1 := by
    rw [val, SemidirectProduct.mul_right, SemidirectProduct.mul_right, SemidirectProduct.inv_right, show (normTwistFinite x l v (ψ g)).right = (l.fin v (ψ g)).right from mul_one _,
      Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, (l.isFin v _).1, ψ₁]
    group
  refine ⟨φ, fun {_ E' _ _ u A} hu a => ⟨fun g => by rw [MonoidHom.comp_apply, hu.1, right], fun g i t m => ?_⟩, fun {_ r Y} y g => ?_⟩
  · have q : ((β.right⁻¹ * t : Gal k) : GQ)⁻¹ * (ψ g).1 * (β.right⁻¹ * t : Gal k) = (t : GQ)⁻¹ * g.1 * t := by
      rw [ψ₁, Subgroup.coe_mul, Subgroup.coe_inv]
      group
    have q' : ((β.right⁻¹ * t : Gal k) : GQ)⁻¹ • (ptV k v).P = (t : GQ)⁻¹ • Q := by rw [e, Subgroup.coe_mul, Subgroup.coe_inv, _root_.mul_inv_rev, mul_smul, inv_smul_smul]
    have := (a l i (β.right⁻¹ * t)).1 v (ψ g) (by rwa [q])
    rw [q, q', ψ₂] at this
    refine (entry_conj (b := u β) (c := u (normTwistFinite x l v (ψ g))) ?_ ((FunctorialityConsequences.fix_iff _ t t).2 ?_)).trans (.trans ?_ this)
    · rw [MonoidHom.comp_apply, ← map_mul, ← map_mul, val, inv_mul_cancel_right]
    · rwa [MonoidHom.comp_apply, hu.1, right]
    · rw [hu.1, MulAction.Quotient.smul_coe, smul_eq_mul]
  · rw [val, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, trace_units_conj, (y l).1, ← S.conj hQ hb, ← e, ψ₁, ψ₂]

theorem ext (le : k ≤ K) {Y Y' : Isob K} (h : ∀ w (g : WW k (ptV K w).P × SU2), g.1.1 ∈ Gal K → characterAt Y (ptV K w).P g.1 g.2 = characterAt Y' (ptV K w).P g.1 g.2) : Y = Y' :=
  eq_of_characterAt fun w g p c => have m := (Ind.mem_sub le (ptV K w).max g).1 p; h w (⟨g, m.1⟩, c) m.2

theorem example_of (S : PrimeCharacterConditions) (lE : ∀ i, k ≤ E i) (le : k ≤ K) (M : ComplexLGroup k E n → Emb k K → LocalLanglandsTheory.Mat m) {R : (∀ i, Isob (E i)) → Isob K → Prop}
    (mul : ∀ a b t, M (a * b) t = M a t * M b (a.right⁻¹ • t)) (ev : ∀ᶠ g : Gal k in 𝓝 1, ∀ t, M ⟨1, g⟩ t = 1) (reg : ∀ t p q, (fun a => M ⟨a, 1⟩ t p q) ∈ Reg k E n)
    (key : ∀ B, (∀ i, AutomorphicTensorProduct.rank (B i) = n i) → (∃ Y, R B Y) ∧ ∀ Y w (φ : WW k (ptV K w).P × SU2 →* _) g, R B Y → IsPar φ B → g.1.1 ∈ Gal K →
      (M (φ g) (1 : Gal k)).trace = characterAt Y (ptV K w).P g.1 g.2) : Example (fun a t => M a t) R := by
  obtain ⟨u, hu, val⟩ := exists_hom (E' := fun _ : Fin 1 => K) (n' := fun _ => m) (fun a _ => M a) (fun a b _ => mul a b) (ev.mono fun _ h _ => h) fun _ => reg
  refine ⟨u, hu, fun a t => val a 0 t, fun s₀ E₀ _ f x v B hf hv b => ?_⟩
  have H := (lGroupsMore.2.2.1 k s₀ E₀ (fun i => (hf i).1) f x fun i => (hf i).2).2
  obtain ⟨⟨Y₀, y₀⟩, key⟩ := key B fun i => ((H s E n v lE hv).2 B b i).1
  obtain ⟨A, a, -⟩ := (H 1 _ _ _ (fun _ => le) (comp hu hv)).1
  have same (Y A) (y : R B Y) (a : IsTransfer f x (u.comp v) A) : A 0 = Y := ext le fun w g m => by
    obtain ⟨φ, p, -⟩ := exists_par S hf x (ptV K w).max
    exact ((p (comp hu hv) a).one g 0 m).symm.trans ((congrArg Matrix.trace (val _ 0 _)).trans (key Y w _ g y (p hv b) m))
  refine ⟨comp hu hv, fun Y => ⟨fun y => ?_, fun y => ?_⟩⟩
  · obtain rfl : Y = Y₀ := same Y₀ _ y₀ y
    exact y₀
  obtain rfl : A = fun _ => Y := funext fun i => by rw [Subsingleton.elim i 0, same Y A y a]
  exact a

end MainClauses.ArithmeticGeometry.Rest.Ex
