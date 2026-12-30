import Gln.Reciprocity.LocalLanglands.Compatibility.Propositions
import Gln.Reciprocity.LocalLanglands.Consequences.IdentityTheorem

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace LocalLanglandsTheory.GlobalCorrespondence₂
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction LocalLanglandsCorrespondence SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob satI SphI cf)

variable {D : Datum} {k : Fld} [NumberField k] {A : Isob k} {n : ℕ} {ρ : D.Z → Mat n}

theorem attached_of_compatible (B : Base D) (cA : Compatibility D) (hA : AutomorphicTensorProduct.Unit A) (h : D.IsRep (inc k) ρ) (c : Compatible A D ρ) : IsAttachedParameter A D ρ := by
  obtain ⟨r, hr⟩ := (B.lawsA k).par A hA
  refine ⟨hA, h, hr.2.2.mono fun v hv p x σ m u hw => ?_⟩
  have hσ := ((((B.bridge k).2 D).2 p x (B.weil.max p x).1 v σ _).1 hw).2.1
  rw [c.fin p x u σ hσ, ← (cA k A _ r hr).fin p x u σ hσ]
  exact hv p x σ m u hw

theorem rank_pos : 0 < AutomorphicTensorProduct.rank A ↔ A ≠ 0 := by
  induction A using Multiset.induction_on with
  | empty => simp [AutomorphicTensorProduct.rank]
  | cons π A _ =>
    refine iff_of_true ?_ Multiset.cons_ne_zero
    rw [AutomorphicTensorProduct.rank, Multiset.map_cons, Multiset.sum_cons]
    exact Nat.add_pos_left π.2 _

theorem irr (B : Base D) (h : IsAttachedParameter A D ρ) : A.card = 1 ↔ LocalLanglandsTheory.Irreducible k D ρ := by
  have L := B.lawsA k
  have R := B.reps k
  have hn := L.dim n ρ A h
  unfold LocalLanglandsTheory.Irreducible
  rw [R.irr n ρ h.2.1]
  constructor
  · intro c
    refine ⟨hn ▸ rank_pos.2 fun e => by simp [e] at c, ?_⟩
    rintro ⟨a, b, f, g, ha, hb, ⟨r, hr, ef⟩, ⟨r', hr', eg⟩, e⟩
    obtain ⟨X, hX⟩ := L.aut a r hr
    obtain ⟨Y, hY⟩ := L.aut b r' hr'
    have e' := (L.inj n n ρ ρ A (X + Y) h (L.add a b n r r' ρ X Y hX hY h.2.1 fun z hz => by rw [e z hz, ef z hz, eg z hz])).2 fun _ _ => rfl
    have c1 := Multiset.card_pos.2 (rank_pos.1 (L.dim a r X hX ▸ ha))
    have c2 := Multiset.card_pos.2 (rank_pos.1 (L.dim b r' Y hY ▸ hb))
    rw [e', Multiset.card_add] at c
    omega
  · rintro ⟨h0, c⟩
    obtain ⟨π, hπ⟩ := Multiset.exists_mem_of_ne_zero (rank_pos.1 (hn ▸ h0))
    obtain ⟨Y, rfl⟩ := Multiset.exists_cons_of_mem hπ
    by_cases hY : Y = 0
    · simp [hY]
    obtain ⟨r, hr⟩ := L.par {π} fun τ hτ => h.1 τ (by rw [Multiset.mem_singleton.1 hτ]; exact hπ)
    obtain ⟨r', hr'⟩ := L.par Y fun τ hτ => h.1 τ (Multiset.mem_cons_of_mem hτ)
    have c1 : D.IsChar (inc k) _ fun z => (r z).trace := ⟨r, hr.2.1, fun _ _ => rfl⟩
    have c2 : D.IsChar (inc k) _ fun z => (r' z).trace := ⟨r', hr'.2.1, fun _ _ => rfl⟩
    obtain ⟨t, ht, et⟩ := R.add _ _ _ _ c1 c2
    refine (c ⟨_, _, _, _, rank_pos.2 (Multiset.singleton_ne_zero π), rank_pos.2 hY, c1, c2, fun z hz => ?_⟩).elim
    exact ((L.inj _ _ ρ t _ _ h (L.add _ _ _ r r' t _ _ hr hr' ht et)).1 (Multiset.singleton_add π Y).symm z hz).trans (et z hz)

theorem tr_sym (j : ℕ) {c : SU2} {t : ℂ} (h : Diag c t) : (TotallyRealAndCMFunctoriality.symPowerMatrix j c.val).trace = ∑ i ∈ Finset.range (j + 1), t ^ (j - i) * conj t ^ i := by
  rw [show c.val = _ from h, ← Fin.sum_univ_eq_sum_range (fun i => t ^ (j - i) * conj t ^ i), Matrix.trace]
  exact Finset.sum_congr rfl fun i _ => Root.coeff_diag t (conj t) (j - i) i

theorem chP_eq_sum_mul_sy (x : Pt) (hq : (x.q : ℂ) ≠ 0) {φ : Par x} (h : ∀ a ∈ φ, a.2 = 0) (σ : GQ) :
    chP x φ σ = (φ.map fun a => a.1.1.1 σ * Root.sy a.1.2 (log x.q * deg x.k x.P σ / 2)).sum := by
  refine (Root.sum_app φ _ σ).trans (congrArg _ (Multiset.map_congr rfl fun a ha => ?_))
  show a.1.1.1 σ * WeilDeligneTheory.seg x a.1.2 a.2 σ = _
  rw [WeilDeligneTheory.seg, Finset.sum_apply, h a ha]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [nrm, cpow_def_of_ne_zero hq]
  congr 1
  push_cast
  ring

theorem chP_eq_of_boundedParameterCharacter_eq (circle : St_circle) (x : Pt) (hq : (x.q : ℂ) ≠ 0) {φ φ' : Par x} (h : ∀ a ∈ φ, a.2 = 0) (h' : ∀ a ∈ φ', a.2 = 0) (e : boundedParameterCharacter x φ = boundedParameterCharacter x φ') :
    chP x φ = chP x φ' := by
  funext σ
  rw [chP_eq_sum_mul_sy x hq h, chP_eq_sum_mul_sy x hq h']
  refine congrFun (Root.eq_of_axis (Root.diff_sum φ (fun a z => a.1.1.1 σ * Root.sy a.1.2 z) fun a => (Root.differentiable_sy _).const_mul _)
    (Root.diff_sum φ' (fun a z => a.1.1.1 σ * Root.sy a.1.2 z) fun a => (Root.differentiable_sy _).const_mul _) fun r => ?_) _
  obtain ⟨c, hc⟩ := (circle.1 (exp (r * I))).1 (norm_exp_ofReal_mul_I r)
  have := congrFun (congrFun e σ) c
  simp only [boundedParameterCharacter, tr_sym _ hc, Root.sum_exp_pow_mul_conj_pow_eq_sy] at this
  exact this

theorem temp (small : St_small) (B : Base D) (cA : Compatibility D) (π : CF k) (u : π.f.Unitary) :
    (∀ v, ∀ a ∈ π.f.par (ptV k v), a.2 = 0) ∧ (∀ w, ∀ a ∈ π.f.parR w, a.2 = 0) ∧ ∀ w, ∀ a ∈ π.f.parC w, a.2.re = 0 := by
  obtain ⟨r, hr⟩ := (B.lawsA k).par {π} fun τ hτ => by rw [Multiset.mem_singleton.1 hτ]; exact u
  have c := cA k _ _ r hr
  exact ⟨fun v a ha => ((small B.prerequisites₃ k {π}).2 v).2.2 c.temperedFin a (Multiset.mem_bind.2 ⟨π, Multiset.mem_singleton_self π, ha⟩),
    fun w a ha => c.temperedInf.1 w a (Multiset.mem_bind.2 ⟨π, Multiset.mem_singleton_self π, ha⟩),
    fun w a ha => c.temperedInf.2 w a (Multiset.mem_bind.2 ⟨π, Multiset.mem_singleton_self π, ha⟩)⟩

theorem locality (small : St_small) (B : Base D) (cA : Compatibility D) : Locality := fun k _ n hn π π' v u u' => by
  have R := (LocalCoefficients.recs B.prerequisites₃.supercuspidalCorrespondence₅).1 (ptV k v)
  have g := fun τ : Cusp k (Fin n) => (LocalCoefficients.locF_holds k n τ v).1.1
  have e : ∀ τ : Cusp k (Fin n), finiteParameterCharacter {cf τ hn} (ptV k v).P = boundedParameterCharacter (ptV k v) (rec' (ptV k v) (Fin n) (τ.loc v)) := fun τ =>
    ((small B.prerequisites₃ k {cf τ hn}).2 v).2.1.trans (congrArg (boundedParameterCharacter (ptV k v)) (Multiset.singleton_bind _ _))
  rw [e, e]
  constructor
  · rintro ⟨i, hi⟩
    exact congrArg _ (R.iso _ _ (.refl _) _ _ (g π) ⟨i, fun z y => hi z y⟩)
  · intro h
    have t := (temp small B cA (cf π hn) u).1 v
    have t' := (temp small B cA (cf π' hn) u').1 v
    have hq : ((ptV k v).q : ℂ) ≠ 0 := by
      obtain ⟨h1, -, h2⟩ := (B.bridge k).1 v
      rw [h1] at h2
      exact Nat.cast_ne_zero.2 fun c => by rw [c] at h2; norm_num at h2
    refine R.inj _ _ _ (g π) (g π') (B.prerequisites₃.exP _ _ _ (fun a ha => ?_) (fun a ha => ?_)
      (((B.prerequisites₃.recS B.prerequisites₃.supercuspidalCorrespondence₅ (ptV k v)).2 _ _).1.1 (chP_eq_of_boundedParameterCharacter_eq B.circle _ hq t t' h)))
    · rw [t a ha]; norm_num
    · rw [t' a ha]; norm_num

end LocalLanglandsTheory.GlobalCorrespondence₂

namespace LocalLanglandsTheory
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction LocalLanglandsCorrespondence SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob satI SphI cf)

theorem correspondenceOfCompatibility_holds : CorrespondenceOfCompatibility := fun small D B cA => by
  refine ⟨fun k _ => ⟨fun A hA => ?_, fun n ρ h => ⟨?_, fun A hA c => ⟨GlobalCorrespondence₂.irr B (GlobalCorrespondence₂.attached_of_compatible B cA hA h c), fun n' ρ' h' c' => ?_⟩⟩⟩,
    fun k _ π => GlobalCorrespondence₂.temp small B cA (cf π.1.2 π.2.1) π.2.2, GlobalCorrespondence₂.locality small B cA⟩
  · obtain ⟨ρ, h⟩ := (B.lawsA k).par A hA
    exact ⟨ρ, h.2.1, cA k A _ ρ h⟩
  · obtain ⟨A, hA⟩ := (B.lawsA k).aut n ρ h
    exact ⟨A, ⟨hA.1, cA k A n ρ hA⟩, fun X hX => ((B.lawsA k).inj n n ρ ρ X A (GlobalCorrespondence₂.attached_of_compatible B cA hX.1 h hX.2) hA).2 fun _ _ => rfl⟩
  · exact ((B.lawsA k).inj n n' ρ ρ' A A (GlobalCorrespondence₂.attached_of_compatible B cA hA h c) (GlobalCorrespondence₂.attached_of_compatible B cA hA h' c')).1 rfl

end LocalLanglandsTheory
