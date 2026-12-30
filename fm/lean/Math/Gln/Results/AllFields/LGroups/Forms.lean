import Gln.Results.AllFields.LGroups.GlobalParameters
import Gln.Results.AllFields.WeilFormLifts.Statement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex

noncomputable section
namespace SectionsAndComplements.Close.Gq
open MainClauses.ArithmeticGeometry MainClauses.ArithmeticGeometry.Model FunctorialLifts
open Gr (IsGlobal IsParameter)
open AllSums (Rep Globalises Given Families)
open CharactersWithLocalConditions (Fld Qb Gal)
open AutomorphicRepresentation (Fam)
open LocalLanglandsTheory (Datum)
open Transfer (Grp)

namespace Other
variable {a ε rec} (L : LocalCorrespondence.IsLocalLanglandsData a ε rec) {D : Datum} {pos : D.Z → ℝ} (G : Given D pos) {k : Fld} [NumberField k] {F : Type} [Field F] [NumberField F] {σ : k ≃+* F} {J : Qb ≃+* AlgebraicClosure F}
  (lies : Gr.Lies σ J) {s s' m : ℕ} {E : Fin s → Type} {E' : Fin s' → Type} [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] [∀ i, Field (E' i)] [∀ i, NumberField (E' i)]
  [∀ i, Algebra F (E' i)] {n : Fin s → ℕ} {n' : Fin s' → ℕ} {ψ ψ' : ∀ i, Fam (E i) (n i)} {φ : Grp D k →* LGroup ℂ F E n} (g : IsGlobal J ψ φ)

variable (E) in
def base (i) : Emb F (E i) := (nonempty_algHom F (E i) _).some

variable (rec D σ J) in
def Globals : Prop := Over F fun E _ _ _ n => ∀ ψ : ∀ i, Fam (E i) (n i), (∀ i, Isobaric rec (ψ i) .univ) → (∃ φ : Grp D k →* LGroup ℂ F E n, IsGlobal J ψ φ) ∧ ∀ φ : Grp D k →* LGroup ℂ F E n,
  IsGlobal J ψ φ → (∀ φ', IsGlobal J ψ φ' ↔ IsConjugate φ φ') ∧ ∀ m χ (r : _ →* GL (Fin m) ℂ), IsHolomorphic r → (IsFunctorialLift r ψ χ ↔ IsParameter σ (r.comp φ) χ)

include L G

theorem families (σ : k ≃+* F) (n) : Families rec D σ n := AllSums.s_families.2 D pos G k a ε rec L F σ n

include g

omit [NumberField k] [NumberField F] in
theorem global_iso (e : ∀ i, (ψ i).Iso (ψ' i)) : IsGlobal J ψ' φ := ⟨g.cont, g.galois, fun i t K _ τ fit =>
  (g.entry i t K τ fit).imp fun _ p => ⟨p.1.imp fun ρ q => ⟨q.1, (((families L G τ _).pairs ρ _ q.2).2.1 _).2 (e i)⟩, p.2⟩⟩

include lies

theorem isobaric (i) : Isobaric rec (ψ i) .univ ∧ ((∀ z, φ z ∈ compact F E n) → Isobaric rec (ψ i) {0}) := by
  obtain ⟨K, _, τ, _, h, fit⟩ := exists_isChart n lies (base E)
  obtain ⟨ρ, p, e⟩ := global_entry g (fit i)
  exact ⟨((families L G _ _).isobaric _).2 ⟨ρ, p⟩, fun u => ((families L G _ _).pairs ρ _ p).2.2.2.2 (exists_unitary ρ fun z => e (inc (h.le i) z) z.2 ▸ u _ i _)⟩

theorem exists_normal : ∃ (x : ∀ i, Fin (n i) → ℝ) (φ' : Grp D k →* LGroup ℂ F E n), IsConjugate φ φ' ∧ (∀ (z : Grp D k) i t, IsPolar (x i) (pos z) ((φ' z).left i t)) ∧
    ∀ i, Isobaric rec (ψ i) {0} → x i = 0 := by
  obtain ⟨K, _, τ, _, -, fit⟩ := exists_isChart n lies (base E)
  choose ρ p e using fun i => global_entry g (fit i)
  have key (i) : ∃ x, (Isobaric rec (ψ i) {0} → x = 0) ∧ ∃ T, ∀ z : Grp D (K i), IsPolar x (pos z) (T⁻¹ * ρ i z * T) := by
    by_cases u : Isobaric rec (ψ i) {0}
    · obtain ⟨r, j⟩ := ((families L G _ _).pairs _ _ (p i)).2.2.2.1 u
      exact ⟨0, fun _ => rfl, polar (Param.on_mat r) (fun _ _ _ h => (h rfl).elim) (j.trans (AllSums.Polar.iso_of_eq fun z => by ext; simp))⟩
    · obtain ⟨x, U, o, c, j⟩ := (G.2.2.2.2 (K i)).1.choose_spec.polar _ _ (p i).choose_spec.2.semisimple
      exact ⟨x, fun h => (u h).elim, polar o c j⟩
  choose x zero T h using key
  obtain ⟨φ', c, q⟩ := normal (onto g.galois lies) (base E) T (pos := fun z => pos z) (fun a b => G.2.2.2.1.add a b) x fun i z f =>
    e i z ((fix_iff g.galois (fit i) z).1 f) ▸ h i _
  exact ⟨x, φ', c, q, zero⟩

variable (Q : LGroups rec F) {u : LGroup ℂ F E n →* LGroup ℂ F E' n'} (hu : IsLHom u)
include Q hu

theorem transfer {χ} (g' : IsGlobal J χ (u.comp φ)) : IsTransfer u ψ χ := by
  obtain ⟨K, _, τ, Φ, h, -⟩ := exists_isChart n lies (base E)
  obtain ⟨K', _, τ', Φ', h', -⟩ := exists_isChart n' lies (base E')
  choose A p _ using fun i => LiftsAlongModels.has_of L (τ i) (isobaric L G lies g i).1
  choose B q _ using fun i => LiftsAlongModels.has_of L (τ' i) (isobaric L G lies g' i).1
  obtain ⟨hom, tr⟩ := ((((Q s E n).1 k σ).2 J).2 K τ Φ ψ A h p).2.2 s' E' n' K' τ' Φ' u (Φ'.symm.toMonoidHom.comp (u.comp Φ.toMonoidHom)) h' fun _ => (Φ'.apply_symm_apply _).symm
  refine (tr χ hu).2 ⟨B, q, ((LawsOfLifts.result.1.1.2.1 k s K h.le s' K' h'.le A n n' _ (fun i => LiftsAlongModels.has_rank L (p i)) (hom.1 hu)).2 B).1 ?_⟩
  filter_upwards [satake G g h p, satake G g' h' q] with v c c'
  have M := Param.localMaps (Pairs.base G.2.2.1) k
  obtain ⟨y, x, e⟩ := M.2.1 _ (WeilDeligneTheory.ptV k v).max
  obtain ⟨l, -, hl⟩ := e ▸ (M.1 y x).2
  have f := WeilDeligneTheory.weil.phi (WeilDeligneTheory.ptV k v)
  exact ⟨_, c y x l e hl (⟨_, f.1⟩, 1) f.2.1, (congrArg (fun b => LawsOfLifts.IsSatake _ B v (Φ'.symm (u b))) (Φ.apply_symm_apply _)).mpr (c' y x l e hl (⟨_, f.1⟩, 1) f.2.1)⟩

theorem exists_global (P : Globals rec D σ J) : ∃ χ, IsGlobal J χ (u.comp φ) := by
  obtain ⟨K, _, τ, _, h, fit⟩ := exists_isChart n' lies (base E')
  have iso (i) := (isobaric L G lies g i).1
  have gal (z y) : (u.comp φ z).right (J y) = J (D.gal z y) := (congrArg (· (J y)) (hu.1 _)).trans (g.galois z y)
  have c : Continuous fun z => (φ z).right := ((continuous_galOf lies).comp (((LocalLanglandsTheory.WeilAux.gal_cont D).comp continuous_subtype_val).subtype_mk _)).congr fun z => (right_eq g.galois lies z).symm
  choose ρ e using fun j => exists_entry gal (fit j) (hu.2.1.comp (g.cont.prodMk c)) (h.le j)
  have R := (FunctorialLifts.result a ε rec L F).2.2.2.2.2.2
  have ss (j) : IsSemisimple (ρ j).toMonoidHom := by
    obtain ⟨r, b, hb⟩ := ((R s' E' n').1.induced j).1
    have hol := (((Q s E n).2.1 s' E' n' u).1 hu.1).2.1 hu j _ r ⟨b, hb⟩
    obtain ⟨Z, z⟩ := (((R s E n).2.1 ψ iso).2 _ _ hol).1
    obtain ⟨T, eT, _, -, par⟩ := (((P s E n ψ iso).2 φ g).2 _ Z _ hol).1 ((z Z).2 (LiftsAlongModels.iso_refl Z))
    refine subrepresentation ((1 : Matrix _ _ ℂ).submatrix id fun q => b (base E' j, q)) (fun v w d => funext fun q => ?_) (fun z => ?_) (restrict G (h.le j) par.semisimple)
    · simpa [mulVec, dotProduct, one_apply] using congrFun d (b (base E' j, q))
    · show (T (inc (h.le j) z)).val * _ = _ * (ρ j z).val
      ext x q
      obtain ⟨⟨t, x⟩, rfl⟩ := b.surjective x
      have d := hb (u.comp φ (inc (h.le j) z)) t (base E' j) x q
      rw [(fix_iff gal (fit j) _).2 z.2, ← show T (inc (h.le j) z) = r (u.comp φ _) from congrFun eT _] at d
      by_cases y : base E' j = t
      · subst y
        simp [mul_apply, one_apply, d, e]
      · simp [mul_apply, one_apply, d, y, Ne.symm y]
  choose χ p using fun j => ((families L G (τ j) _).semisimple _).1 (ss j)
  obtain ⟨⟨φ', g'⟩, un⟩ := P s' E' n' χ fun j => ((families L G _ _).isobaric _).2 ⟨_, p j⟩
  choose ρ' p' e' using fun j => global_entry g' (fit j)
  choose T q using fun j => (((families L G _ _).pairs _ _ (p' j)).1 _).1 (p j)
  exact ⟨χ, ((un φ' g').1 _).2 (conjugate (onto g'.galois lies) (base E') T (fun z => (right_eq gal lies z).trans (right_eq g'.galois lies z).symm) fun j z f =>
    have m := (fix_iff g'.galois (fit j) z).1 f
    (e j ⟨z, m⟩).symm.trans ((q j _).trans (by rw [e'])))⟩
end Other

open Other in
theorem otherForms (R : Gr.Result) (Q : Result) : OtherForms := fun a ε rec L D d c F _ _ k _ σ J lies s E _ _ _ n ψ iso => by
  obtain ⟨pos, G⟩ := AllSums.given D d c
  obtain ⟨⟨𝒲, W⟩, -, R⟩ := R a ε rec L F
  replace Q := (Q a ε rec L F).2.2.2.2.2.2
  have P : Globals rec D σ J := fun s E _ _ _ n ψ i => (((((R 𝒲 W).2 J).2.2 s E n).2.2.2 D d c k σ lies).2 ψ i).imp_right fun h φ g => (h φ g).imp_right fun h m χ => (h m χ).1
  obtain ⟨⟨φ₁, g₁⟩, un⟩ := P s E n ψ iso
  obtain ⟨x, φ₀, cj, pol, zero⟩ := exists_normal L G lies g₁
  have g₀ := ((un _ g₁).1 _).2 cj
  have cpt (h : ∀ i, Isobaric rec (ψ i) {0}) (z) : φ₀ z ∈ compact F E n := fun i t => (zero i (h i) ▸ pol z i t :).unitary
  refine ⟨⟨⟨_, g₀⟩, fun h => ⟨_, g₀, cpt h⟩, fun ⟨_, g, h⟩ i => (isobaric L G lies g i).2 h⟩, fun φ g s' E' _ _ _ n' u χ hu => ⟨fun t => ?_, transfer L G lies g Q hu⟩,
    fun _ _ _ _ _ => trick, fun H _ _ p w m r cw gw hr => ?_⟩
  · obtain ⟨χ', g'⟩ := exists_global L G lies g Q hu P
    obtain ⟨_, one⟩ := (((Q s E n).2.2 ψ iso).1 s' E' n' u hu).exist
    exact global_iso L G g' fun j => LiftsAlongModels.iso_trans (LiftsAlongModels.iso_symm ((one _).1 (transfer L G lies g Q hu g') j)) ((one _).1 t j)
  · have e (z) : p (w z) = (φ₀ z).right := AlgEquiv.ext (J.surjective.forall.2 fun y => (gw z y).trans (g₀.galois z y).symm)
    let Φ : Grp D k →* Form E n p := .mk' (fun z => ⟨(φ₀ z).left, w z⟩) fun y z => SemidirectProduct.ext
      ((congrArg (·.left) (map_mul φ₀ y z)).trans (congrArg (fun γ => (φ₀ y).left * permute ℂ F E n γ (φ₀ z).left) (e y).symm)) (map_mul w y z)
    let ρ : Rep D k m := ⟨r.comp Φ, hr.1.comp (g₀.cont.prodMk cw)⟩
    have f := families L G σ m
    obtain ⟨χ, q⟩ := (f.semisimple ρ).1 (semisimple hr x fun z => ⟨_, pol z⟩)
    refine ⟨χ, (f.isobaric χ).2 ⟨ρ, q⟩, fun h => ?_, fun φ g => ?_⟩
    · have := (f.pairs ρ χ q).2.2.2.2 (exists_unitary ρ fun z => hr.2.2 _ (cpt h z))
      exact ⟨this, ((FunctorialLifts.result a ε rec L F).1.riemann m χ this).exists⟩
    · obtain ⟨⟨b, _⟩, rfl, cj⟩ := ((un _ g₀).1 φ).1 g
      let ρ' : Rep D k m := ⟨(MulAut.conj (r ⟨b, 1⟩)).toMonoidHom.comp ρ.toMonoidHom, (continuous_const.mul ρ.continuous).mul continuous_const⟩
      have q' := f.pairs ρ' χ (((f.pairs ρ χ q).1 ρ').2 ⟨_, fun _ => rfl⟩)
      refine ⟨ρ'.toMonoidHom, fun z => ?_, fun χ' => .trans ⟨fun ⟨_, y, z⟩ => DFunLike.coe_injective (a₂ := ρ') y ▸ z, fun z => ⟨ρ', rfl, z⟩⟩ (q'.2.1 χ'), q'.2.2.1⟩
      show r (.inl b) * r (Φ z) * (r (.inl b))⁻¹ = _
      rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, cj]
      refine congrArg r (SemidirectProduct.ext ?_ (by simp [Φ]))
      simp [Φ, e]

end SectionsAndComplements.Close.Gq
