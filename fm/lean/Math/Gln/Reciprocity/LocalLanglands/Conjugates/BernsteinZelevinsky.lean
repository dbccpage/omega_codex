import Gln.Reciprocity.LocalLanglands.Conjugates.Propositions
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.HenniartEpsilonFactors
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace LocalLanglandsTheory.ConjugatesUnderAutComplex
open WeilDeligneTheory AutomorphicRepresentationsGL AutomorphicRepresentationsGL.Lc LocalCorrespondence.SupercuspidalReciprocityUniqueness
open AutomorphicComparison (Rp GLv)
namespace All
variable {x : Pt} {γ : ℂ ≃+* ℂ}

theorem ht : LocalLanglandsGL := LocalCoefficients.ht LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal

def tc (a : IrrF x × ℝ) (c : ℂ) : CharactersWithLocalConditions.G → ℂ := a.1.1.1 * nrm x.k x.P (a.2 + (a.1.2 : ℂ) / 2 + c)
def Rel (γ : ℂ ≃+* ℂ) (c : ℂ) (a a' : IrrF x × ℝ) : Prop := a'.1.2 = a.1.2 ∧ tc a' c = γ ∘ tc a c

theorem tc_tw1_eq_tc_add (z c : ℂ) (a : IrrF x × ℝ) : tc (tw1 z a) c = tc a (z + c) := by
  conv_rhs => rw [← Complex.re_add_im z]
  simp only [tc, tw1, twI, Complex.ofReal_add, nrm_add weil]; ring

theorem aut_nrm (k : ℤ) (g) : γ (nrm x.k x.P k g) = nrm x.k x.P k g := by
  rw [nrm, ← Int.cast_mul, Complex.cpow_intCast, map_zpow₀, map_natCast]

theorem Rel.prec {c : ℂ} {a a' b b' : IrrF x × ℝ} (h : Rel γ c a a') (h' : Rel γ c b b')
    (p : SymmetricPowerDeduction.Loc.ZelevinskySegmentPrecedes (l := locOf x) a' b') : SymmetricPowerDeduction.Loc.ZelevinskySegmentPrecedes (l := locOf x) a b := by
  obtain ⟨⟨a, j⟩, s⟩ := a; obtain ⟨⟨b, k⟩, t⟩ := b; obtain ⟨⟨a', j'⟩, s'⟩ := a'; obtain ⟨⟨b', k'⟩, t'⟩ := b'
  obtain rfl : j' = j := h.1
  obtain rfl : k' = k := h'.1
  obtain ⟨rfl, m, m1, m2, m3, m4⟩ := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.segmentPrecedes_iff_exponents.1 p
  have e : ∀ (u : BoundedIrreducibleWeilCharacter x.k x.P) (r : ℝ), tc ((u, k'), r - j' / 2 + m + k' / 2) c = tc ((u, j'), r) c * nrm x.k x.P (m + k' - j' : ℤ) := fun u r => by
    rw [tc, tc, mul_assoc, ← nrm_add weil]; congr 2; push_cast; ring
  have e1 : tc ((b, k'), t) c = tc ((a, k'), s - j' / 2 + m + k' / 2) c := funext fun g => γ.injective <| by
    have := congrFun (e a' s') g
    rw [← m3, sub_add_cancel, h'.2, h.2] at this
    rw [e, Pi.mul_apply, map_mul, aut_nrm]; exact this
  have e2 : (b, t) = (a, s - j' / 2 + m + k' / 2) := (li0 weil x).injective <| funext fun g =>
    mul_right_cancel₀ (nrm_ne weil x (k' / 2 + c) g) <| by
      have := congrFun e1 g
      rw [tc, tc, add_assoc _ _ c, add_assoc _ _ c, nrm_add weil, nrm_add weil x (_ : ℝ), ← mul_assoc, ← mul_assoc] at this
      exact this
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  exact LocalHarmonicAnalysis.BernsteinZelevinskyTheory.segmentPrecedes_iff_exponents.2 ⟨rfl, m, m1, m2, by ring, m4⟩

theorem aut_tw {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι' ≃ ι) {σ τ : Rp (GLv ι x.v)} {c : ℂ}
    (h : IsAutC γ (σ.tw c) τ) (k : ℤ) : IsAutC γ ((reidx e σ).tw (k + c)) ((reidx e (τ.tw (-c))).tw (k + c)) := by
  obtain ⟨E, h1, h2⟩ := h
  refine ⟨E, h1, fun g y => ?_⟩
  have n0 : (‖g.val.det‖ : ℂ) ≠ 0 := by simpa using g.det_ne_zero
  have n1 : γ (‖g.val.det‖ : ℂ) = ‖g.val.det‖ := by
    obtain ⟨j, hj⟩ := DefiniteUnitaryGroup.v_unit (Matrix.GeneralLinearGroup.det g)
    rw [SymplecticTransfer.norm_of_val x.v (x := g.val.det) hj, q_eq]; simp
  have h3 : E ((‖(rx e g).val.det‖ : ℂ) ^ c • σ.π (rx e g) y) = τ.π (rx e g) (E y) := h2 (rx e g) y
  show E ((‖g.val.det‖ : ℂ) ^ (k + c) • σ.π (rx e g) y) = (‖g.val.det‖ : ℂ) ^ (k + c) • (‖(rx e g).val.det‖ : ℂ) ^ (-c) • τ.π (rx e g) (E y)
  rw [det_reindexGL₂] at h3 ⊢
  rw [smul_smul, ← Complex.cpow_add _ _ n0, add_neg_cancel_right, Complex.cpow_add _ _ n0, mul_smul, ← h3]
  refine (h1 _ _).trans ?_
  rw [Complex.cpow_intCast, map_zpow₀, n1]

def Seg (x : Pt) (γ : ℂ ≃+* ℂ) (j : ℕ) : Prop := ∀ (m : ℕ) (σ σ' : Rp (GLv (Fin m) x.v)) a t, σ.Good → IsAutC γ σ σ' →
  rec' x _ σ = {((a, j), t)} → ∃ a', rec' x _ σ' = {a'} ∧ Rel γ ((1 - (m : ℂ)) / 2) ((a, j), t) a'

theorem Seg.block {a : IrrF x × ℝ} (H : Seg x γ a.1.2) {m : ℕ} {σ : Rp (GLv (Fin m) x.v)} (g : σ.Good) (h : rec' x _ σ = {a}) (c : ℂ) :
    ∃ (σ' : Rp (GLv (Fin m) x.v)) (a' : _), (σ'.Good ∧ rec' x _ σ' = {a'}) ∧ Rel γ c a a' ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι ≃ Fin m) (k : ℤ) w,
      w = k + (c - (1 - (m : ℂ)) / 2) → IsAutC γ ((reidx e σ).tw w) ((reidx e σ').tw w) := by
  obtain ⟨d, rfl⟩ : ∃ d, c = d + (1 - (m : ℂ)) / 2 := ⟨_, (sub_add_cancel _ _).symm⟩
  have s := DefiniteUnitaryGroup.isConjugateRep_conjugate γ (σ.tw d)
  have g' := DefiniteUnitaryGroup.good_aut s (good_tw g d)
  obtain ⟨b, hb, r1, r2⟩ := H m _ _ _ _ (good_tw g d) s (by rw [Red.rec_tw LocalCoefficients.wlf ht g, h]; rfl)
  refine ⟨_, tw1 (-d) b, ⟨good_tw g' (-d), by rw [Red.rec_tw LocalCoefficients.wlf ht g', hb]; rfl⟩, ⟨r1, ?_⟩, fun ι _ _ e k w hw => ?_⟩
  · rw [tc_tw1_eq_tc_add, neg_add_cancel_left, r2, ← tc_tw1_eq_tc_add]; rfl
  · rw [hw, add_sub_cancel_right]; exact aut_tw e s k

theorem eulerFactorSegments_zero (H : DefiniteUnitaryGroup.HenniartGaloisEquivariance) : Seg x γ 0 := fun m σ σ' a t g s h => by
  have R := weak (isRec ht x)
  have c := sc_of R (LocalCoefficients.wlf.laws x) g h
  have g' := DefiniteUnitaryGroup.good_aut s g
  obtain ⟨a', t', h'⟩ := sc_rec R ⟨c.1, g', DefiniteUnitaryGroup.supercuspidal_of_isConjugateRep s c.2.2⟩
  refine ⟨_, h', rfl, funext fun w => ?_⟩
  have e : ∀ (u : BoundedIrreducibleWeilCharacter x.k x.P) (r : ℝ) z, chP x (twP z {((u, 0), r)}) = tc ((u, 0), r) z := fun u r z => by
    rw [← add_zero z, ← tc_tw1_eq_tc_add, add_zero, twistParameter_singleton]; simp [chP, tc, WeilDeligneTheory.seg, tw1]
  have := H x m γ σ _ _ σ' c.1 g c.2.2 s rfl rfl w
  rwa [Red.rec_tw LocalCoefficients.wlf ht g, Red.rec_tw LocalCoefficients.wlf ht g', h, h', e, e] at this

theorem seg (H : DefiniteUnitaryGroup.HenniartGaloisEquivariance) (I : St_induction) (j : ℕ) : Seg x γ j := fun n ρ ρ' a t g s h => by
  have R := weak (isRec ht x)
  obtain ⟨m, σ, ⟨c, -, β, π, hr, f, q⟩, hσ⟩ := seg_ex R (LocalCoefficients.wlf.laws x) g h
  choose f hf using f
  obtain rfl : π = _ := funext hf
  obtain ⟨σ', ⟨⟨a', _⟩, t'⟩, ⟨g', h'⟩, ⟨rfl, r⟩, k⟩ := Seg.block (γ := γ) (a := ((a, 0), t)) (eulerFactorSegments_zero H) c.2.1 hσ (j / 2 + (1 - (n : ℂ)) / 2)
  refine ⟨((a', j), t'), R.seg _ _ σ' _ _ _ _ ⟨sc_of R (LocalCoefficients.wlf.laws x) g' h', DefiniteUnitaryGroup.good_aut s g, β, fun i => reidx (f i) σ', hr, fun i => ⟨_, rfl⟩,
    I x γ n β _ _ _ _ ρ ρ' (fun i => k _ _ (i.val + n - j - m) _ ?_) s q⟩ h', rfl, by simpa [tc, add_assoc] using r⟩
  rw [Fintype.card_congr (f i), Fintype.card_fin, rhoB, show (β.r : ℂ) = j + 1 by exact_mod_cast hr]; push_cast; ring

theorem top_sum {r : ℕ} (a : Fin r → IrrF x × ℝ) (c : ℂ) (j : ℕ) (g) :
    top (twP c (∑ i, {a i})) j g = ∑ i, if (a i).1.2 = j then tc (a i) c g else 0 := by
  rw [AutomorphicComparison.sum_sing, top, twP, Multiset.map_map, Multiset.map_map, multiset_map_sum_apply₃]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_zero c, ← tc_tw1_eq_tc_add, add_zero]
  by_cases h : (a i).1.2 = j <;> simp [tc, tw1, h]
end All

open All in
theorem all : DefiniteUnitaryGroup.HenniartGaloisEquivariance → St_induction → St_all := fun H I x γ n ρ ρ' _ g s j => funext fun w => by
  have g' := DefiniteUnitaryGroup.good_aut s g
  obtain ⟨β, d, π, f, a, e, h, m, q⟩ := std (weak (isRec ht x)) (LocalCoefficients.wlf.laws x) g
  choose π' a' h' r k using fun i => (All.seg (γ := γ) H I (a i).1.2).block (h i).1 (h i).2 ((1 - (n : ℂ)) / 2)
  have e' := (isRec ht x).lang n β (fun i => reidx (f i) (π' i)) a' ρ' (fun i => ⟨good_reidx _ (h' i).1, (reciprocity_reindex (isRec ht x) _ (h' i).1).trans (h' i).2⟩)
    (fun i j l p => noPrec m i j l ((r i).prec (r j) p)) g' (I x γ n β _ _ _ _ ρ ρ' (fun i => k i _ _ (n - d i) _ (by
      rw [Fintype.card_congr (f i), Fintype.card_fin]; simp; ring)) s q)
  rw [Function.comp, recTateNormalised, recTateNormalised, Red.rec_tw LocalCoefficients.wlf ht g, Red.rec_tw LocalCoefficients.wlf ht g', e, e', top_sum, top_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(r i).1, (r i).2]; split_ifs <;> simp

end LocalLanglandsTheory.ConjugatesUnderAutComplex
