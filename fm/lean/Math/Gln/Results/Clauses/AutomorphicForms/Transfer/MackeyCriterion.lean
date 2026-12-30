import Gln.Results.Clauses.AutomorphicForms.Transfer.FinitePlaces
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspidalBasics.FieldIsomorphismTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Transfer
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal GalOver)
open AutomorphicTensorProduct (CF Isob dualI twI cf)
open BaseChangeAndInduction (pE ipI cjI twistOrbitSum ov)

namespace Cosets
variable {k K K' L : Fld} [NumberField k] [NumberField K] [NumberField K'] [NumberField L] {t : ℂˣ} {Q : Ideal (𝓞 Qb)} {g s : GQ}

def parameterInvariantAtPrime (t : ℂˣ) (Q : Ideal (𝓞 Qb)) (g : GQ) : Isob k →+ ℂ := AddMonoidHom.mk' (fun A => AutomorphicRepresentationsGL.CM.TransportedLocalInvariant (fun v => finiteParameter (ptV k v) A) t Q g) fun A B =>
  (congrArg (fun φ => AutomorphicRepresentationsGL.CM.TransportedLocalInvariant φ t Q g) (funext fun _ => Multiset.add_bind _ _ _)).trans (AutomorphicRepresentationsGL.CM.Tg_add_fam (fun v => finiteParameter (ptV k v) A) (fun v => finiteParameter (ptV k v) B) t Q g)

theorem ext {A B : Isob k} (h : ∀ t (Q : Ideal (𝓞 Qb)), Q.IsMaximal → ∀ g ∈ Gal k, parameterInvariantAtPrime t Q g A = parameterInvariantAtPrime t Q g B) : A = B := by
  have e : (fun v => finiteParameter (ptV k v) A) = fun v => finiteParameter (ptV k v) B := AutomorphicRepresentationsGL.CM.fam_ext_of_Tg_eq fun t Q hQ g => by
    by_cases m : g ∈ Gal k
    · exact h t Q hQ g m
    · rw [AutomorphicRepresentationsGL.CM.Tg_eq_zero_of_not_mem_gal _ t hQ m, AutomorphicRepresentationsGL.CM.Tg_eq_zero_of_not_mem_gal _ t hQ m]
  refine AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds compatibilityPrerequisites_holds.inn k A B ?_
  filter_upwards [Finite.unr_ae A, Finite.unr_ae B] with v a b
  exact a.2.symm.trans ((congrArg SymmetricPowerDeduction.Loc.sat (congrFun e v)).trans b.2)

theorem move (A : Isob k) (hQ : Q.IsMaximal) {u : GQ} (hu : u ∈ Gal k) : parameterInvariantAtPrime t ((s * u)⁻¹ • Q) ((s * u)⁻¹ * g * (s * u)) A = parameterInvariantAtPrime t (s⁻¹ • Q) (s⁻¹ * g * s) A := by
  rw [show (s * u)⁻¹ * g * (s * u) = u⁻¹ * (s⁻¹ * g * s) * u by group, _root_.mul_inv_rev, mul_smul]
  exact AutomorphicRepresentationsGL.CM.transportedLocalInvariant_conj (fun v => finiteParameter (ptV k v) A) t (WeilDeligneTheory.max_smul s⁻¹ hQ) hu (s⁻¹ * g * s)

theorem res {h : k ≤ K} {A : Isob k} {X : Isob K} (b : IsBaseChange h A X) (hQ : Q.IsMaximal) (hg : g ∈ Gal K) : parameterInvariantAtPrime t Q g X = parameterInvariantAtPrime t Q g A := by
  obtain ⟨w, u, hu, e⟩ := AutomorphicRepresentationsGL.CM.exists_pt K hQ
  have o : PlaceLiesOver₆ h (AutomorphicTensorProduct.und h w) w := (BaseChangeAndInduction.placeUnder_eq_iff_comap₂.1 rfl).symm
  have O := AutomorphicRepresentationsGL.CM.liesOver_point_of_placeLiesOver o
  have f := b.fin _ _ o
  generalize mv _ _ = a at O f
  have e' : Q = (u * a) • (ptV k (AutomorphicTensorProduct.und h w)).P := by rw [mul_smul, ← O.eq]; exact e
  refine (AutomorphicRepresentationsGL.CM.Tg_eq_Z_conj (fun v => finiteParameter (ptV K v) X) t hu e g).trans (Eq.trans ?_ (AutomorphicRepresentationsGL.CM.Tg_eq_Z_conj (fun v => finiteParameter (ptV k v) A) t (mul_mem (CharactersWithLocalConditions.Gal_anti h hu) O.mem) e' g).symm)
  rw [show (u * a)⁻¹ * g * (u * a) = a⁻¹ * (u⁻¹ * g * u) * a by group]
  refine (congrArg (fun φ => WeilDeligneTheory.Z _ φ t _) f).trans ((Z_res weil O _ t _).trans ?_)
  by_cases m : u⁻¹ * g * u ∈ (ptV K w).W
  · exact restrictConjCharacter_of_mem m
  · refine (restrictConjCharacter_of_not_mem m).trans (Z_not _ _ _ fun n => m ?_).symm
    rw [O.eqW weil]
    exact ⟨(O.memW weil).2 n, (Gal K).mul_mem ((Gal K).mul_mem ((Gal K).inv_mem hu) hg) hu⟩

theorem ind {h : k ≤ K} {B : Isob K} {A : Isob k} (b : IsInduction h B A) (hQ : Q.IsMaximal) {T : Type} [Fintype T] {r : T → GQ} (H : Reps (Gal k) (Gal K) r) :
    parameterInvariantAtPrime t Q g A = ∑ τ, parameterInvariantAtPrime t ((r τ)⁻¹ • Q) ((r τ)⁻¹ * g * r τ) B :=
  (congrArg (fun φ => AutomorphicRepresentationsGL.CM.TransportedLocalInvariant φ t Q g) (funext b.fin)).trans (AutomorphicRepresentationsGL.CM.Tg_indFin_eq_sum_reps h _ t hQ H g)

theorem conj {π : CF K} {σ : K ≃+* K'} {π' : Cusp K' (Fin π.rk)} (e : ∀ a, (σ a : Qb) = s a) (c : IsConj σ π.f π') (hQ : Q.IsMaximal) :
    parameterInvariantAtPrime t Q g {cf π' π.2} = parameterInvariantAtPrime t (s⁻¹ • Q) (s⁻¹ * g * s) {π} := by
  have hQ' := WeilDeligneTheory.max_smul s⁻¹ hQ
  have p : (ptk K' Q hQ).P = s • (ptk K _ hQ').P := (smul_inv_smul s Q).symm
  have f := (LocalCoefficients.Det.parOps compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ π.rk (ptk K _ hQ') π.f).2.2.2.2.2.2 (ptk K' Q hQ) s σ π' p e c
  refine (Finite.Tg_recF_eq_Z _ t hQ g).trans (Eq.trans ?_ (Finite.Tg_recF_eq_Z _ t hQ' _).symm)
  refine (congrArg (fun φ => WeilDeligneTheory.Z _ φ t _) ((Multiset.singleton_bind _ _).trans f)).trans (Eq.trans ?_ (congrArg (fun φ => WeilDeligneTheory.Z _ φ t _) (Multiset.singleton_bind _ _)).symm)
  by_cases m : g ∈ (ptk K' Q hQ).W
  · exact AutomorphicRepresentationsGL.GaloisRepresentationBasics.Z_tr p (AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr.of σ e) _ t m
  · exact (Z_not _ _ _ m).trans (Z_not _ _ _ fun n => m ((AutomorphicRepresentationsGL.GaloisRepresentationBasics.trW p (AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr.of σ e)).2 n)).symm

theorem exists_conj (σ : K ≃+* K') {n : ℕ} (π : Cusp K (Fin n)) : ∃ π', IsConj σ π π' := by
  obtain ⟨π', c, -⟩ := (AutomorphicRepresentationsGL.conj K' K σ.symm n).2 π
  refine ⟨π', (isConj_iff σ).2 (Submodule.ext fun φ => ?_)⟩
  have e (ψ : GA K (Fin n) → ℂ) : LinearMap.funLeft ℂ ℂ (cjG σ) (LinearMap.funLeft ℂ ℂ (cjG σ.symm) ψ) = ψ := funext fun x => congrArg ψ (adelicTransport_symm_apply σ x)
  rw [(isConj_iff σ.symm).1 c]
  refine ⟨fun m => ⟨_, ⟨φ, m, rfl⟩, e φ⟩, ?_⟩
  rintro ⟨_, ⟨ψ, m, rfl⟩, rfl⟩
  exact (e ψ).symm ▸ m

theorem unitary {σ : K ≃+* K'} {n : ℕ} {π : Cusp K (Fin n)} {π' : Cusp K' (Fin n)} (c : IsConj σ π π') (u : π.Unitary) : π'.Unitary := by
  obtain ⟨z, hz, u⟩ := u
  refine ⟨z, hz, fun φ m x y => ?_⟩
  have e : φ (cjG σ (_ * _)) = _ * φ (cjG σ _) := u (LinearMap.funLeft ℂ ℂ (cjG σ) φ) (((isConj_iff σ).1 c).symm ▸ ⟨φ, m, rfl⟩) x (cjG σ.symm y)
  have i : cjG σ (cjG σ.symm y) = y := adelicTransport_symm_apply σ.symm y
  rwa [adelicTransport_mul, adelicTransport_adelicScalar, ideleTransport_archIdele, i] at e

variable {T : Type} [Fintype T] (r : T → GQ) (π : CF K)
def IsConjugateSum₂ (s : GQ) (W : Isob K) : Prop := ∀ t (Q : Ideal (𝓞 Qb)), Q.IsMaximal → ∀ g ∈ Gal K, parameterInvariantAtPrime t Q g W = ∑ τ, parameterInvariantAtPrime t ((r τ * s)⁻¹ • Q) ((r τ * s)⁻¹ * g * (r τ * s)) {π}
variable {r π}

theorem IsConjugateSum₂.eq {W W' : Isob K} {s' : GQ} (a : IsConjugateSum₂ r π s W) (a' : IsConjugateSum₂ r π s' W') (m : s⁻¹ * s' ∈ Gal K) : W = W' := ext fun t Q hQ g hg => by
  rw [a t Q hQ g hg, a' t Q hQ g hg]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [← move (s := r τ * s) _ hQ m, mul_assoc (r τ), mul_inv_cancel_left]

theorem avg_one (H : ∀ τ, r τ ∈ Gal K) : IsConjugateSum₂ r π 1 (Fintype.card T • {π}) := fun t Q hQ g _ => by
  rw [map_nsmul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [mul_one]
  exact (AutomorphicRepresentationsGL.CM.transportedLocalInvariant_conj (fun v => finiteParameter (ptV K v) ({π} : Isob K)) t hQ (H τ) g).symm

theorem avg_ind (H : Reps (Gal K) (Gal K).normalCore r) {σ : K ≃+* K'} {π' : Cusp K' (Fin π.rk)} {i : K ≤ L} {i' : K' ≤ L} (l : L = K ⊔ K') (e : ∀ a, (σ a : Qb) = s a)
    (c : IsConj σ π.f π') {X' : Isob L} {Y : Isob K} (b : IsBaseChange i' {cf π' π.2} X') (y : IsInduction i X' Y) : ∃ n : ℕ, 0 < n ∧ IsConjugateSum₂ r π s (n • Y) := by
  have := gal_fi (N := K) inferInstance
  have tr := AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr.of σ e
  have gl : Gal L = Gal K ⊓ Gal K' := by rw [l, CharactersWithLocalConditions.Gal_sup]
  have core : ∀ u ∈ (Gal K).normalCore, s⁻¹ * u * s ∈ Gal K := fun u m => by simpa using m s⁻¹
  have back : ∀ u, s⁻¹ * u * s ∈ Gal K ↔ u ∈ Gal K' := fun u => by simpa [mul_assoc] using tr (s⁻¹ * u * s)
  have le : (Gal K).normalCore ≤ Gal L := fun u m => gl.symm ▸ ⟨(Gal K).normalCore_le m, (back u).1 (core u m)⟩
  obtain ⟨T₁, _, a, Ha⟩ := AutomorphicRepresentationsGL.CM.reps_gal K L
  obtain ⟨T₂, _, d, Hd⟩ := exists_reps (Gal L) (Gal K).normalCore inferInstance
  obtain ⟨τ₀, -⟩ := Hd.ex 1 (one_mem _)
  refine ⟨Fintype.card T₂, Fintype.card_pos_iff.2 ⟨τ₀⟩, fun t Q hQ g hg => ?_⟩
  have step (x u : GQ) (m : s⁻¹ * u * s ∈ Gal K) : parameterInvariantAtPrime t ((x * u * s)⁻¹ • Q) ((x * u * s)⁻¹ * g * (x * u * s)) {π} = parameterInvariantAtPrime t ((x * s)⁻¹ • Q) ((x * s)⁻¹ * g * (x * s)) {π} := by
    rw [← move (s := x * s) _ hQ m, show x * s * (s⁻¹ * u * s) = x * u * s by group]
  rw [H.sum_eq (AutomorphicRepresentationsGL.CM.Reps.tower (CharactersWithLocalConditions.Gal_anti i) le Ha Hd) (fun x => parameterInvariantAtPrime t ((x * s)⁻¹ • Q) ((x * s)⁻¹ * g * (x * s)) {π}) fun x _ u _ m => step x u (core u m),
    Fintype.sum_prod_type, map_nsmul, ind y hQ Ha, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Finset.sum_congr rfl fun τ' _ => step (a τ) (d τ') ((back _).2 (CharactersWithLocalConditions.Gal_anti i' (Hd.mem τ'))), Finset.sum_const, Finset.card_univ]
  refine congrArg _ ?_
  have hQ' := WeilDeligneTheory.max_smul (a τ)⁻¹ hQ
  rw [show (a τ * s)⁻¹ * g * (a τ * s) = s⁻¹ * ((a τ)⁻¹ * g * a τ) * s by group, _root_.mul_inv_rev, mul_smul, ← conj e c hQ']
  by_cases m : (a τ)⁻¹ * g * a τ ∈ Gal L
  · exact res b hQ' m
  · refine (AutomorphicRepresentationsGL.CM.Tg_eq_zero_of_not_mem_gal (fun v => finiteParameter (ptV L v) X') t hQ' m).trans (AutomorphicRepresentationsGL.CM.Tg_eq_zero_of_not_mem_gal (fun v => finiteParameter (ptV K' v) ({cf π' π.2} : Isob K')) t hQ' fun n => m ?_).symm
    exact gl.symm ▸ ⟨(Gal K).mul_mem ((Gal K).mul_mem ((Gal K).inv_mem (Ha.mem τ)) hg) (Ha.mem τ), n⟩

theorem avg_sum {h : k ≤ K} (H : ∀ τ, r τ ∈ Gal K) {A : Isob k} {X : Isob K} (a : IsInduction h {π} A) (b : IsBaseChange h A X) {S : Type} [Fintype S] {y : S → GQ}
    (Hy : Reps (Gal k) (Gal K) y) {W : S → Isob K} (w : ∀ j, IsConjugateSum₂ r π (y j) (W j)) : Fintype.card T • X = ∑ j, W j := ext fun t Q hQ g hg => by
  rw [map_nsmul, map_sum, Finset.sum_congr rfl fun j _ => w j t Q hQ g hg, Finset.sum_comm, res b hQ hg, ← Finset.card_univ, ← Finset.sum_const]
  exact Finset.sum_congr rfl fun τ _ => ind a hQ (Hy.mul_left (CharactersWithLocalConditions.Gal_anti h (H τ)))

theorem count_zero {D : Datum} (M : TransferHypotheses D) (u : π.f.Unitary) {σ : K ≃+* K'} {π' : Cusp K' (Fin π.rk)} {i : K ≤ L} {i' : K' ≤ L} (c : IsConj σ π.f π') {X X' : Isob L} {Y : Isob K}
    (x : IsBaseChange i {π} X) (b : IsBaseChange i' {cf π' π.2} X') (y : IsInduction i X' Y) : Y.count π = 0 ↔ Disjoint X X' := by
  have u' : AutomorphicTensorProduct.Unit X' := (((M.bc K' L i' _).2 X').2 b).2 fun τ m => by rw [Multiset.mem_singleton.1 m]; exact unitary c u
  have e := ((M.frob K L i {π} Y X X' x y).2 (fun τ m => by rw [Multiset.mem_singleton.1 m]; exact u) u').2.2
  have e' : ipI {π} Y = Y.count π := by simp [ipI]
  rw [← e', e, ipI, Multiset.sum_eq_zero_iff, Multiset.forall_mem_map_iff, Multiset.disjoint_left]
  simp only [Multiset.count_eq_zero]

end Cosets
open Cosets

theorem s_mackey : St_mackey := fun D M => by
  refine ⟨fun K K' _ _ σ n π => exists_conj σ π, fun k K _ _ h π A u a => ?_⟩
  have := gal_fi (N := K) inferInstance
  obtain ⟨T, _, r, H⟩ := exists_reps (Gal K) (Gal K).normalCore inferInstance
  obtain ⟨S, _, y, Hy⟩ := AutomorphicRepresentationsGL.CM.reps_gal k K
  obtain ⟨τ₀, -⟩ := H.ex 1 (one_mem _)
  have pos : 0 < Fintype.card T := Fintype.card_pos_iff.2 ⟨τ₀⟩
  obtain ⟨j₀, hj⟩ := Hy.ex 1 (one_mem _)
  obtain ⟨Z, z, -⟩ := (M.bc k K h A).1
  have data (s : GQ) : ∃ (K' L : Fld) (_ : NumberField K') (_ : NumberField L) (σ : K ≃+* K') (π' : Cusp K' (Fin π.rk)) (i : K ≤ L) (i' : K' ≤ L) (X X' : Isob L) (Y : Isob K),
      L = K ⊔ K' ∧ (∀ a, (σ a : Qb) = s a) ∧ IsConj σ π.f π' ∧ IsBaseChange i {π} X ∧ IsBaseChange i' {cf π' π.2} X' ∧ IsInduction i X' Y := by
    obtain ⟨K', σ, e⟩ : ∃ (K' : Fld) (σ : K ≃+* K'), ∀ a, (σ a : Qb) = s a := ⟨_, (IntermediateField.intermediateFieldMap s K).toRingEquiv, fun _ => rfl⟩
    have fd := (AutomorphicRepresentationsGL.GaloisRepresentationBasics.Tr.of σ e).fd inferInstance
    have : NumberField K' := { to_finiteDimensional := fd }
    have : NumberField (K ⊔ K' : Fld) := { to_finiteDimensional := IntermediateField.finiteDimensional_sup K K' }
    obtain ⟨π', c⟩ := exists_conj σ π.f
    obtain ⟨X, x, -⟩ := (M.bc K (K ⊔ K') le_sup_left {π}).1
    obtain ⟨X', x', -⟩ := (M.bc K' (K ⊔ K') le_sup_right {cf π' π.2}).1
    obtain ⟨Y, b, -⟩ := (M.ai K (K ⊔ K') le_sup_left X').1
    exact ⟨K', K ⊔ K', _, _, σ, π', _, _, X, X', Y, rfl, e, c, x, x', b⟩
  have ex (s : GQ) : ∃ W, IsConjugateSum₂ r π s W := by
    obtain ⟨K', L, _, _, σ, π', i, i', X, X', Y, l, e, c, -, x', b⟩ := data s
    obtain ⟨n, -, w⟩ := avg_ind H l e c x' b
    exact ⟨_, w⟩
  choose W w using ex
  have sum := congrArg (Multiset.count π) (avg_sum H.mem a z Hy fun j => w (y j))
  rw [Multiset.count_nsmul, Multiset.count_sum', ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), (w (y j₀)).eq (avg_one H.mem) hj, Multiset.count_nsmul,
    Multiset.count_singleton_self] at sum
  have key : A.card = 1 ↔ ∀ j, j ≠ j₀ → (W (y j)).count π = 0 := by
    rw [(M.cusp k K h).2 {π} Z A (fun τ m => by rw [Multiset.mem_singleton.1 m]; exact u) a z]
    constructor
    · rintro ⟨τ, e, c⟩ j ne
      obtain rfl := Multiset.singleton_inj.1 e
      rw [c] at sum
      exact Finset.sum_eq_zero_iff.1 (left_eq_add.1 sum) j (Finset.mem_erase.2 ⟨ne, Finset.mem_univ _⟩)
    · intro c
      rw [Finset.sum_eq_zero fun j m => c j (Finset.mem_erase.1 m).1, add_zero] at sum
      exact ⟨π, rfl, Nat.eq_of_mul_eq_mul_left pos sum⟩
  have y₀ : y j₀ ∈ Gal K := by simpa using hj
  rw [key]
  constructor
  · rintro c K' L _ _ σ π' i i' l fix ⟨b, ne⟩ cj X X' x x'
    obtain ⟨φ, hφ⟩ := CharactersWithLocalConditions.exists_ext K ((D.e.comp (inc K')).comp σ.toRingHom)
    obtain ⟨p, rfl⟩ := (s_weil D).embOnto φ
    have e : ∀ a, (σ a : Qb) = D.gal p a := fun a => D.e.injective (hφ a).symm
    obtain ⟨j, m⟩ := Hy.ex (D.gal p) (CharactersWithLocalConditions.mem_Gal.2 fun a ha => (e (incl h ⟨a, ha⟩)).symm.trans (fix ⟨a, ha⟩))
    obtain ⟨Y, v, -⟩ := (M.ai K L i X').1
    obtain ⟨n, hn, o⟩ := avg_ind H l e cj x' v
    have zero := c j fun q => ne ((e b).trans (CharactersWithLocalConditions.mem_Gal.1 (mul_inv_cancel_left (y j₀) (D.gal p) ▸ mul_mem y₀ (q ▸ m)) b b.2))
    rw [(w (y j)).eq o m, Multiset.count_nsmul] at zero
    exact (count_zero M u cj x x' v).1 ((Nat.mul_eq_zero.1 zero).resolve_left hn.ne')
  · intro c j ne
    obtain ⟨K', L, _, _, σ, π', i, i', X, X', Y, l, e, cj, x, x', v⟩ := data (y j)
    obtain ⟨n, -, o⟩ := avg_ind H l e cj x' v
    have d := c K' L σ π' i i' l (fun a => (e _).trans (CharactersWithLocalConditions.mem_Gal.1 (Hy.mem j) a a.2)) (by
      by_contra q
      exact ne (Hy.inj _ _ (mul_mem (inv_mem (CharactersWithLocalConditions.mem_Gal.2 fun a ha => (e ⟨a, ha⟩).symm.trans (not_not.1 fun f => q ⟨⟨a, ha⟩, f⟩))) y₀))) cj X X' x x'
    rw [(w (y j)).eq o (by simp), Multiset.count_nsmul, (count_zero M u cj x x' v).2 d, mul_zero]

end MainClauses.ArithmeticGeometry.Transfer
