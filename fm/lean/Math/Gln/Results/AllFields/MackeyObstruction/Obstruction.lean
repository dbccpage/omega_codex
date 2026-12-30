import Gln.Results.AllFields.MackeyObstruction.Steps

set_option autoImplicit false

open NumberField Matrix
open Matrix.GeneralLinearGroup (det)
open scoped Classical

noncomputable section
namespace SectionsAndComplements.Close.Gu
open MainClauses.ArithmeticGeometry.DescentOverNumberFields
namespace Obstruction

theorem gl_comm (a b : GL (Fin 1) ℂ) : a * b = b * a := by
  ext i j
  simp [Matrix.mul_apply, Subsingleton.elim i 0, Subsingleton.elim j 0, mul_comm]

theorem eq_singleton {α : Type} (f : Multiset α → ℕ) (add : ∀ A B, f (A + B) = f A + f B) (ne : ∀ a, f {a} ≠ 0) {A} (h : f A = 1) : ∃ a, A = {a} := by
  have z := add 0 0
  rw [add_zero] at z
  induction A using Multiset.induction_on with
  | empty => omega
  | cons a s _ =>
    induction s using Multiset.induction_on with
    | empty => exact ⟨a, rfl⟩
    | cons b t _ =>
      rw [← Multiset.singleton_add, ← Multiset.singleton_add, add, add] at h
      have := ne a
      have := ne b
      omega

theorem eq_bind {α β : Type} (f : Multiset α → Multiset β) (add : ∀ A B, f (A + B) = f A + f B) (A) : f A = A.bind fun a => f {a} := by
  induction A using Multiset.induction_on with
  | empty => exact add_eq_left.1 ((add 0 0).symm.trans (by rw [add_zero]))
  | cons a s ih => rw [Multiset.cons_bind, ← ih, ← add, Multiset.singleton_add]

variable {rec : LocalCorrespondence.Rec} {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]

theorem rank_singleton (π : CuspidalRepresentation F) : rank {π} = π.1.1 := by simp [rank]

theorem card_ne {A : Sum F} (h : rank A ≠ 0) : A.card ≠ 0 := fun e => h (by rw [Multiset.card_eq_zero.1 e]; rfl)

variable [Algebra F K]

variable (rec) in
def Has (π : CuspidalRepresentation K) (x : Multiplier Gal(K/F)) : Prop := ∃ (τ : CuspidalRepresentation F) (π₀ χ : CuspidalRepresentation K) (r : Galois K ℂ 1),
  {π₀} = bc rec K {τ} ∧ IsArtin rec {χ} r ∧ Inv F r ∧ {π} = mul rec {π₀} {χ} ∧ IsTransgression r x

variable (rec) in
def Matches (π : CuspidalRepresentation K) (x : Multiplier Gal(K/F)) : Prop := ∀ m : ℕ,
  (∀ A : Sum F, IsBaseChange rec A (m • {π}) → ∃ P : _ → GL (Fin m) ℂ, IsProjective P x ∧ (A.card = 1 ↔ Irr P)) ∧
  ∀ P : _ → GL (Fin m) ℂ, IsProjective P x → ∃ A : Sum F, IsBaseChange rec A (m • {π}) ∧ (A.card = 1 ↔ Irr P)

theorem Matches.multiple {π : CuspidalRepresentation K} {x : Multiplier Gal(K/F)} (h : Matches rec π x) (m : ℕ) : Descends rec F (m • {π}) ↔ ∃ P : _ → GL (Fin m) ℂ, IsProjective P x :=
  ⟨fun ⟨A, a⟩ => ((h m).1 A a).imp fun _ p => p.1, fun ⟨P, p⟩ => ((h m).2 P p).imp fun _ a => a.1⟩

theorem Matches.zero (S : St_schur) {π : CuspidalRepresentation K} {x : Multiplier Gal(K/F)} (h : Matches rec π x) : Descends rec F {π} ↔ x = 0 := by
  rw [← (S _ x).1, ← h.multiple, one_nsmul]

variable (L : Laws rec)
include L

omit [Algebra F K] in
theorem rank_one {χ : CuspidalRepresentation K} {r : Galois K ℂ 1} (a : IsArtin rec {χ} r) : χ.1.1 = 1 :=
  (rank_singleton χ).symm.trans ((L.field K).pair 1 r _ a).1

omit [Algebra F K] in
theorem exists_character {r : Galois K ℂ 1} (c : Continuous r) : ∃ χ : CuspidalRepresentation K, IsArtin rec {χ} r := by
  obtain ⟨A, a, -⟩ := (L.field K).artin 1 r c
  obtain ⟨χ, rfl⟩ := eq_singleton rank (fun _ _ => by simp [rank]) (fun π => by rw [rank_singleton]; exact ((L.field K).pos π).ne') ((L.field K).pair 1 r A a).1
  exact ⟨χ, a⟩

omit [Algebra F K] in
theorem exists_twist {χ : CuspidalRepresentation K} (h : χ.1.1 = 1) : ∃ t : CuspidalRepresentation K → CuspidalRepresentation K, t.Injective ∧ ∀ B, mul rec B {χ} = B.map t := by
  have E := L.field K
  choose t ht using fun π => E.twist π χ h
  obtain ⟨ν, -, one, inv⟩ := E.one
  obtain ⟨χ', -, e⟩ := inv χ h
  refine ⟨t, fun a b ab => Multiset.singleton_inj.1 ?_, fun B => ?_⟩
  · rw [← one {a}, ← one {b}, ← e, ← E.assoc, ← E.assoc, ht, ht, ab]
  · rw [eq_bind (mul rec · {χ}) (fun _ _ => E.add_mul _ _ _) B, ← Multiset.bind_singleton]
    simp only [ht]

omit [NumberField F] in
theorem conjugate_iff {χ : CuspidalRepresentation K} {r : Galois K ℂ 1} (a : IsArtin rec {χ} r) (g : Gal(K/F)) : ∃ (res : Gal(AlgebraicClosure K/K) →* Gal(AlgebraicClosure K/K))
    (j : AlgebraicClosure K ≃+* AlgebraicClosure K), (∀ x, j (algebraMap K _ x) = algebraMap K _ (g x)) ∧ (∀ n z, j (res n z) = n (j z)) ∧
    (IsConjugate rec g {χ} {χ} ↔ ∀ n, r (res n) = r n) := by
  obtain ⟨⟨-, -, -, res, h⟩, -⟩ := @(L.descents K).2 K _ _ g.toRingEquiv.toRingHom.toAlgebra
  obtain ⟨iff, -, -, -, -, -, -, -, -, rs, -⟩ := @Laws.extension rec L K K _ _ _ _ g.toRingEquiv.toRingHom.toAlgebra
  have b := rs 1 r _ res h a
  obtain ⟨j, p, q⟩ := h
  refine ⟨res, j, p, q, (iff _ _).trans ⟨fun e n => ?_, fun e => ?_⟩⟩
  · rw [← e] at b
    obtain ⟨u, hu⟩ := (((L.field K).pair 1 r _ a).2.2.2 _).1 b
    exact (hu n).trans (by rw [gl_comm u, mul_inv_cancel_right])
  · rw [show r.comp res = r from MonoidHom.ext e] at b
    exact ((L.field K).artin 1 r a.1).unique a b

theorem invariant_mul {B B' : Sum K} (h : IsInvariant rec F B) (h' : IsInvariant rec F B') : IsInvariant rec F (mul rec B B') := fun g => by
  obtain ⟨c, hc⟩ := (L.extension F K).action
  obtain ⟨iff, m, -⟩ := hc g
  rw [iff, ← m, ← (iff _ _).1 (h g), ← (iff _ _).1 (h' g)]

theorem descends_of_members {Y : Sum K} (h : ∀ π ∈ Y, Descends rec F {π}) : Descends rec F Y := by
  have E := L.extension F K
  induction Y using Multiset.induction_on with
  | empty => exact ⟨0, (E.bc_iff _ _).2 (eq_bind _ E.baseChange_map_add 0).symm⟩
  | cons π Y ih =>
    obtain ⟨A, a⟩ := h π (Multiset.mem_cons_self _ _)
    obtain ⟨A', a'⟩ := ih fun π' p => h π' (Multiset.mem_cons_of_mem p)
    exact ⟨A + A', (E.bc_iff _ _).2 (by rw [E.baseChange_map_add, ← (E.bc_iff _ _).1 a, ← (E.bc_iff _ _).1 a', Multiset.singleton_add])⟩

theorem has_character {χ : CuspidalRepresentation K} {r : Galois K ℂ 1} {x : Multiplier Gal(K/F)} (a : IsArtin rec {χ} r) (i : Inv F r) (t : IsTransgression r x) : Has rec χ x := by
  obtain ⟨τ, p, -⟩ := (L.field F).one
  obtain ⟨ν, q, one, -⟩ := (L.field K).one
  obtain ⟨res, h⟩ := ((L.descents F).2 K).exist.2.2.2
  exact ⟨τ, ν, χ, r, ((L.field K).artin 1 1 q.1).unique q ((L.extension F K).restriction 1 1 _ res h p), a, i, by rw [(L.field K).comm, one], t⟩

variable [N : IsGalois F K]

omit [NumberField F] in
theorem inv_iff {χ : CuspidalRepresentation K} {r : Galois K ℂ 1} (a : IsArtin rec {χ} r) : Inv F r ↔ IsInvariant rec F {χ} := by
  refine ⟨fun i g => ?_, fun i s n n' e => ?_⟩
  · obtain ⟨res, j, p, q, iff⟩ := conjugate_iff L a g
    exact iff.2 fun n => i (.ofRingEquiv (f := j) fun x => by rw [IsScalarTower.algebraMap_apply F K (AlgebraicClosure K), p, g.commutes]) _ _ (q n)
  · obtain ⟨res, j, p, q, iff⟩ := conjugate_iff L a (s.restrictNormal K)
    let t : Gal(AlgebraicClosure K/K) := .ofRingEquiv (f := s.toRingEquiv.trans j.symm) fun x =>
      j.symm_apply_eq.2 (((p x).trans (s.restrictNormal_commutes K x)).symm)
    have jt (z) : j (t z) = s z := j.apply_symm_apply _
    have : t * n = res n' * t := AlgEquiv.ext fun z => j.injective (by rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, q, jt, jt, e])
    have := congrArg r this
    rwa [map_mul, map_mul, gl_comm, mul_left_inj, iff.1 (i _)] at this

theorem counts {τ : CuspidalRepresentation F} {π : CuspidalRepresentation K} {B : Sum K} (b : IsBaseChange rec {τ} B) (p : π ∈ B) :
    (orbit rec F π).Finite ∧ ∀ π', B.count π' = if π' ∈ orbit rec F π then B.count π else 0 := by
  obtain ⟨fin, -, h, -⟩ := ((L.descents F).2 K).clifford N π
  refine ⟨fin, fun π' => ?_⟩
  convert ((h τ B _ b (((L.extension F K).predicate_iff_characterization _ _).2 rfl)).2 p).1 π'
  rfl

theorem descends_of_mem {Y : Sum K} {π : CuspidalRepresentation K} (d : Descends rec F Y) (nd : Y.Nodup) (p : π ∈ Y) (i : IsInvariant rec F {π}) : Descends rec F {π} := by
  have E := L.extension F K
  obtain ⟨A, a⟩ := d
  rw [(E.bc_iff _ _).1 a, eq_bind _ E.baseChange_map_add] at nd p
  obtain ⟨τ, m, p⟩ := Multiset.mem_bind.1 p
  refine ⟨{τ}, (E.bc_iff _ _).2 ((Multiset.Nodup.ext (Multiset.nodup_singleton _) ((Multiset.nodup_bind.1 nd).1 τ m)).2 fun π' => ?_)⟩
  refine ⟨fun e => Multiset.mem_singleton.1 e ▸ p, fun q => ?_⟩
  have c := (counts L ((E.bc_iff _ _).2 rfl) p).2 π'
  split_ifs at c with o
  · obtain ⟨g, o⟩ := o
    obtain ⟨B, -, u⟩ := ((L.descents F).2 K).exist.2.2.1 g {π}
    rw [(u _).1 (i g), ← (u _).1 o]
    exact Multiset.mem_singleton_self _
  · exact absurd q (Multiset.count_eq_zero.1 c)

variable (G : St_group)
include G

theorem exists_has {π : CuspidalRepresentation K} (i : IsInvariant rec F {π}) : ∃ x : Multiplier Gal(K/F), Has rec π x := by
  have E := L.field K
  obtain ⟨χ, π', r, τ, a, j, -, -, p, b⟩ := ((L.descents F).2 K).twisted N π i
  let r' : Galois K ℂ 1 := .mk' (fun g => r g⁻¹) fun g h => by rw [_root_.mul_inv_rev, map_mul, gl_comm]
  have i' : Inv F r' := fun s n n' e => show r n⁻¹ = r n'⁻¹ by rw [map_inv, map_inv, (inv_iff L a).2 j s n n' e]
  obtain ⟨χ', a'⟩ := exists_character L (r := r') (a.1.comp continuous_inv)
  obtain ⟨x, t, -⟩ := (G F K N r' i').1
  obtain ⟨ν, q, one, -⟩ := E.one
  have e := (E.artin 1 1 q.1).unique (E.characters χ χ' r r' 1 a a' fun g => show 1 = r g * r g⁻¹ by rw [map_inv, mul_inv_cancel]) q
  exact ⟨x, τ, π', χ', r', ((L.extension F K).bc_iff _ _).1 b, a', i', by rw [(E.mul_iff _ _ _).1 p, E.assoc, e, one], t⟩

theorem Has.mul {π π' ρ : CuspidalRepresentation K} {x x' : Multiplier Gal(K/F)} (h : Has rec π x) (h' : Has rec π' x') (p : {ρ} = mul rec {π} {π'}) : Has rec ρ (x + x') := by
  have E := L.field K
  have X := L.extension F K
  obtain ⟨τ, π₀, χ, r, b, a, i, e, t⟩ := h
  obtain ⟨τ', π₀', χ', r', b', a', i', e', t'⟩ := h'
  let u : Galois K ℂ 1 := .mk' (fun g => r g * r' g) fun g h => by rw [map_mul, map_mul, mul_assoc, mul_assoc, ← mul_assoc (r h), gl_comm (r h), mul_assoc]
  have c := E.characters χ χ' r r' u a a' fun _ => rfl
  obtain ⟨ξ, q⟩ := E.twist χ χ' (rank_one L a')
  rw [q] at c
  rw [e, e', E.assoc, ← E.assoc {χ}, E.comm {χ}, E.assoc, ← E.assoc, q] at p
  obtain ⟨w, -, hw⟩ := exists_twist L (rank_one L c)
  obtain ⟨σ₀, s₀⟩ := Multiset.card_eq_one.1 ((Multiset.card_map w _).symm.trans (congrArg Multiset.card (p.trans (hw _))).symm)
  have s : bc rec K (Gu.mul rec {τ} {τ'}) = {σ₀} := by rw [X.mul_compatibility, ← b, ← b', s₀]
  obtain ⟨σ, s'⟩ := eq_singleton (fun A : Sum F => (bc rec K A).card) (fun _ _ => by rw [X.baseChange_map_add, Multiset.card_add])
    (fun τ => card_ne (by rw [X.rank_base_change, rank_singleton]; exact ((L.field F).pos τ).ne')) (congrArg Multiset.card s)
  exact ⟨σ, σ₀, ξ, u, by rw [← s', s], c, fun s n n' e => show r n * r' n = r n' * r' n' by rw [i s n n' e, i' s n n' e], by rw [p, s₀],
    ((G F K N r i).2 x t).1 r' u x' i' t' fun _ => rfl⟩

theorem matches_character {χ : CuspidalRepresentation K} {r : Galois K ℂ 1} {x : Multiplier Gal(K/F)} (a : IsArtin rec {χ} r) (i : Inv F r) (t : IsTransgression r x) : Matches rec χ x := fun m => by
  have X := L.extension F K
  obtain ⟨res, h⟩ := ((L.descents F).2 K).exist.2.2.2
  obtain ⟨ρ₀, v, a₀⟩ := (L.field K).scalar χ r m a
  obtain ⟨p, q⟩ := ((G F K N r i).2 x t).2 res h m
  refine ⟨fun A b => ?_, fun P hP => ?_⟩
  · rw [(X.bc_iff _ _).1 b] at a₀
    obtain ⟨ρ, c⟩ := X.down m ρ₀ A a₀
    obtain ⟨u, hu⟩ := (((L.field K).pair m ρ₀ _ a₀).2.2.2 _).1 (X.restriction m ρ A res h c)
    obtain ⟨P, hP, e⟩ := p ρ fun g => (congrArg Units.val (hu g)).trans (by rw [Units.val_mul, Units.val_mul, v, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Units.mul_inv])
    exact ⟨P, hP, ((L.field F).pair m ρ A c).2.1.trans e⟩
  · obtain ⟨ρ, c, w, e⟩ := q P hP a.1
    obtain ⟨A, b, -⟩ := (L.field F).artin m ρ c
    have d := X.restriction m ρ A res h b
    rw [show ρ.comp res = ρ₀ from MonoidHom.ext fun g => Units.ext ((w g).trans (v g).symm)] at d
    exact ⟨A, (X.bc_iff _ _).2 (((L.field K).artin m ρ₀ a₀.1).unique a₀ d), ((L.field F).pair m ρ A b).2.1.trans e⟩

variable (C : ForGalois (Clifford rec))
include C

theorem Has.matches {π : CuspidalRepresentation K} {x : Multiplier Gal(K/F)} (h : Has rec π x) : Matches rec π x := fun m => by
  obtain ⟨τ, π₀, χ, r, b, a, i, p, t⟩ := h
  obtain ⟨u, v⟩ := matches_character L G a i t m
  obtain ⟨e, he⟩ := (C F K N).gallagher τ π₀ χ π m (((L.extension F K).bc_iff _ _).2 b) ((inv_iff L a).1 i) (((L.field K).mul_iff _ _ _).2 p)
  refine ⟨fun A c => ?_, fun P hP => ?_⟩
  · obtain ⟨A', q⟩ := e.surjective ⟨A, c⟩
    have := (he A').2
    rw [q] at this
    rw [this]
    exact u A'.1 A'.2
  · obtain ⟨A, c, d⟩ := v P hP
    exact ⟨_, (e ⟨A, c⟩).2, by rwa [(he _).2]⟩

variable (S : St_schur)
include S

theorem degree {τ : CuspidalRepresentation F} {B : Sum K} (b : IsBaseChange rec {τ} B) : B.card ∣ Module.finrank F K := by
  obtain ⟨π, p⟩ := Multiset.card_pos_iff_exists_mem.1 (Nat.pos_of_ne_zero (card_ne (A := B) (by
    rw [((L.extension F K).bc_iff _ _).1 b, (L.extension F K).rank_base_change, rank_singleton]; exact ((L.field F).pos τ).ne')))
  obtain ⟨fin, c⟩ := counts L b p
  obtain ⟨M, st, i, o⟩ := (C F K N).stabiliser π
  obtain ⟨e, he⟩ := (C F K N).correspondence π M _ B ((st M).2 rfl) c
  obtain ⟨A, q⟩ := e.surjective ⟨{τ}, b⟩
  obtain ⟨x, h⟩ := exists_has L G i
  obtain ⟨P, hP, ir⟩ := (h.matches L G C _).1 A.1 A.2
  have d := (S _ x).2 _ P hP (ir.1 (by rw [← (he A).2, q]; rfl))
  have : B = B.count π • fin.toFinset.val := Multiset.ext.2 fun π' => by
    rw [Multiset.count_nsmul, Multiset.count_eq_of_nodup fin.toFinset.nodup, c π']
    simp
  rw [this, Multiset.card_nsmul, ← Finset.card_def, ← Set.ncard_eq_toFinset_card _ fin, o, ← Module.finrank_mul_finrank F M K, mul_comm, ← IsGalois.card_aut_eq_finrank M K]
  exact Nat.mul_dvd_mul_left _ d

theorem obstruction (O : ∀ x, ∃ r : Galois K ℂ 1, Continuous r ∧ Inv F r ∧ IsTransgression (F := F) r x) : ∃ o, IsObstruction rec (F := F) (K := K) o := by
  have E := L.field K
  have onto (x : Multiplier Gal(K/F)) : ∃ χ : CuspidalRepresentation K, IsFinite rec χ ∧ IsInvariant rec F {χ} ∧ Has rec χ x := by
    obtain ⟨r, c, i, t⟩ := O x
    obtain ⟨χ, a⟩ := exists_character L c
    exact ⟨χ, ⟨r, a⟩, (inv_iff L a).1 i, has_character L a i t⟩
  have uniq {π : CuspidalRepresentation K} {x x' : Multiplier Gal(K/F)} (h : Has rec π x) (h' : Has rec π x') : x = x' := by
    obtain ⟨χ, ⟨r, a⟩, -, k⟩ := onto (-x')
    obtain ⟨ρ, p⟩ := E.twist π χ (rank_one L a)
    exact add_neg_eq_zero.1 ((((h.mul L G k p.symm).matches L G C).zero S).1 ((((h'.mul L G k p.symm).matches L G C).zero S).2 (add_neg_cancel _)))
  choose! o ho using fun π : CuspidalRepresentation K => exists_has (F := F) (π := π) L G
  have product (π π' ρ : CuspidalRepresentation K) (i : IsInvariant rec F {π}) (i' : IsInvariant rec F {π'}) (p : {ρ} = mul rec {π} {π'}) : IsInvariant rec F {ρ} ∧ o ρ = o π + o π' :=
    have j : IsInvariant rec F {ρ} := p ▸ invariant_mul L i i'
    ⟨j, uniq (ho ρ j) ((ho π i).mul L G (ho π' i') p)⟩
  refine ⟨o, fun χ r x a i => ?_, fun x => ?_, fun π π' ρ i i' p => product π π' ρ i i' ((E.mul_iff _ _ _).1 p), fun π i => ?_, fun B nd i => ⟨?_, fun h => ?_⟩⟩
  · have j := (inv_iff L a).2 i
    obtain ⟨y, t, -⟩ := (G F K N r j).1
    exact ⟨fun t => uniq (has_character L a j t) (ho χ i), fun e => by rwa [e, uniq (ho χ i) (has_character L a j t)]⟩
  · obtain ⟨χ, f, i, h⟩ := onto x
    exact ⟨χ, f, i, uniq (ho χ i) h⟩
  · have h := (ho π i).matches L G C
    refine ⟨h.zero S, fun m => ⟨h.multiple m, fun ⟨τ, b⟩ => ((h m).1 _ b).imp fun P p => ⟨p.1, p.2.1 rfl⟩, fun ⟨P, p, ir⟩ => ?_⟩⟩
    obtain ⟨A, b, e⟩ := (h m).2 P p
    obtain ⟨τ, rfl⟩ := Multiset.card_eq_one.1 (e.2 ir)
    exact ⟨τ, b⟩
  · rintro ⟨χ, Y, ⟨r, a⟩, j, p, d⟩
    obtain ⟨t, inj, ht⟩ := exists_twist L (rank_one L a)
    rw [(E.mul_iff _ _ _).1 p, ht] at d
    have z (π) (m : π ∈ B) : o π + o χ = 0 := by
      obtain ⟨k, e⟩ := product π χ (t π) (i π m) j (ht {π}).symm
      exact e ▸ (((ho _ k).matches L G C).zero S).1 (descends_of_mem L d (nd.map inj) (Multiset.mem_map_of_mem t m) k)
    exact fun π m π' m' => add_right_cancel ((z π m).trans (z π' m').symm)
  · obtain ⟨x, hx⟩ : ∃ x, ∀ π ∈ B, o π = x := by
      rcases B.empty_or_exists_mem with rfl | ⟨π', m⟩
      exacts [⟨0, by simp⟩, ⟨_, fun π n => h π n π' m⟩]
    obtain ⟨χ, ⟨r, a⟩, j, k⟩ := onto (-x)
    obtain ⟨t, -, ht⟩ := exists_twist L (rank_one L a)
    refine ⟨χ, _, ⟨r, a⟩, j, (E.mul_iff _ _ _).2 (ht B).symm, descends_of_members L fun ρ m => ?_⟩
    obtain ⟨π, n, rfl⟩ := Multiset.mem_map.1 m
    exact ((((ho π (i π n)).mul L G k (ht {π}).symm).matches L G C).zero S).2 (by rw [hx π n, add_neg_cancel])

end Obstruction

theorem st_obstruction : St_obstruction := fun S G O T _ L C F K _ _ _ _ _ N =>
  ⟨Obstruction.obstruction L G C S (O T F K N), fun _ _ b => Obstruction.degree L G C S b⟩

end SectionsAndComplements.Close.Gu
