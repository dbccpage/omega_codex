import Gln.Reciprocity.RegularWeight.Statements.EndStatements.GaloisDefinitions
import Gln.Reciprocity.RegularWeight.Statements.EndStatements.LocalGlobalCompatibility
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Semisimple.StableSubspaces
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace ConjugateIrreducibilityLemmas

theorem castRep {p a b : ℕ} [Fact p.Prime] (h : a = b) (ρ : Rep p a) : ∃ ρ' : Rep p b, (∀ g, trc ρ' g = trc ρ g) ∧
    (∀ k, IsRep k ρ → IsRep k ρ') ∧ (∀ k, Irr k ρ → Irr k ρ') ∧ (∀ k, IrrInf k ρ → IrrInf k ρ') := by
  subst h
  exact ⟨ρ, fun _ => rfl, fun _ h => h, fun _ h => h, fun _ h => h⟩

theorem rep_one {p n : ℕ} [Fact p.Prime] (k : Fld) (ρ : Rep p n) (hρ : IsRep k ρ) : ρ 1 = 1 := by
  have h := hρ.1 1 (one_mem _) 1 (one_mem _)
  rw [one_mul] at h
  have h2 := congrArg (fun z => (ρ 1)⁻¹ * z) h
  simpa using h2.symm

theorem trace_rep_inv_mul_mul {p n : ℕ} [Fact p.Prime] (k : Fld) (ρ : Rep p n) (hρ : IsRep k ρ) (s g : AbsGaloisRat) (hs : s ∈ Gal k)
    (hg : g ∈ Gal k) : trc ρ (s⁻¹ * g * s) = trc ρ g := by
  have hsi : s⁻¹ ∈ Gal k := inv_mem hs
  have e1 := hρ.1 (s⁻¹ * g) (mul_mem hsi hg) s hs
  have e2 := hρ.1 s⁻¹ hsi g hg
  have e3 := hρ.1 s hs s⁻¹ hsi
  rw [mul_inv_cancel, rep_one k ρ hρ] at e3
  unfold trc
  rw [e1, e2, Units.val_mul, Units.val_mul, Matrix.trace_mul_cycle, ← Units.val_mul, ← e3]
  simp

def rankOneCharacter {p : ℕ} [Fact p.Prime] (θ : Rep p 1) : AbsGaloisRat → (Ql p)ˣ := fun g => Matrix.GeneralLinearGroup.det (θ g)

theorem chRep_chOf_eq_self {p : ℕ} [Fact p.Prime] (θ : Rep p 1) : chRep (rankOneCharacter θ) = θ := by
  funext g
  ext i j
  fin_cases i; fin_cases j
  simp [chRep, rankOneCharacter]

theorem trc_eq_chOf {p : ℕ} [Fact p.Prime] (θ : Rep p 1) (g : AbsGaloisRat) : trc θ g = (rankOneCharacter θ g : Ql p) := by
  simp [trc, rankOneCharacter, Matrix.trace_fin_one]


theorem sumset_finset_sum (s : Multiset ℤ) {c : ℕ} (t : Fin c → Multiset ℤ) : pairwiseSums s (∑ i, t i) = ∑ i, pairwiseSums s (t i) := by
  unfold pairwiseSums
  induction (Finset.univ : Finset (Fin c)) using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; simp [Multiset.map_add, Multiset.bind_add]

theorem sumset_singleton₂ (s : Multiset ℤ) (a : ℤ) : pairwiseSums s {a} = s.map (· + a) := by
  simp [pairwiseSums, Multiset.bind_singleton]

theorem nodup_sum_disj {c : ℕ} (f : Fin c → Multiset ℤ) (h : (∑ i, f i).Nodup) (i i' : Fin c) (hne : i ≠ i') :
    Disjoint (f i) (f i') := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ i'⟩), ← add_assoc] at h
  exact (Multiset.nodup_add.1 (Multiset.nodup_add.1 h).1).2.2

def Core (k K : Fld) {I : Type} (x : I → AbsGaloisRat) : Subgroup AbsGaloisRat where
  carrier := {g | g ∈ Gal k ∧ ∀ i, (x i)⁻¹ * g * x i ∈ Gal K}
  one_mem' := ⟨one_mem _, fun i => by simp⟩
  mul_mem' := by
    intro a b ha hb
    refine ⟨mul_mem ha.1 hb.1, fun i => ?_⟩
    have := mul_mem (ha.2 i) (hb.2 i)
    simpa [mul_assoc] using this
  inv_mem' := by
    intro a ha
    refine ⟨inv_mem ha.1, fun i => ?_⟩
    have := inv_mem (ha.2 i)
    simpa [mul_assoc] using this

theorem core (B : Basic) (k K : Fld) {I : Type} [Finite I] (x : I → AbsGaloisRat) (hk : IsFiniteOverRat k) (hK : IsFiniteOverRat K) :
    ∃ K', IsFiniteOverRat K' ∧ ∀ g, g ∈ Gal K' ↔ g ∈ Gal k ∧ ∀ i, (x i)⁻¹ * g * x i ∈ Gal K := by
  have ho : IsOpen ((Core k K x : Subgroup AbsGaloisRat) : Set AbsGaloisRat) := by
    have he : ((Core k K x : Subgroup AbsGaloisRat) : Set AbsGaloisRat) = (Gal k : Set AbsGaloisRat) ∩ ⋂ i, (fun g => (x i)⁻¹ * g * x i) ⁻¹' (Gal K : Set AbsGaloisRat) := by
      ext g; simp [Core]
    rw [he]
    exact ((B.gal.2.1 k hk).1).inter (isOpen_iInter_of_finite fun i =>
      ((B.gal.2.1 K hK).1).preimage ((continuous_const.mul continuous_id).mul continuous_const))
  obtain ⟨K', hK', hG⟩ := B.gal.2.2.1 _ ho
  exact ⟨K', hK', fun g => by rw [hG]; rfl⟩

end ConjugateIrreducibilityLemmas
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace ConjugateIrreducibilityLemmas

theorem wt_one {p : ℕ} [Fact p.Prime] (M : Fld) (ν : HTw p) (θ : Rep p 1) (hg : Geo .dR M ν θ) :
    ∃ a : (Qb →+* Ql p) → ℤ, ∀ j, ν j = {a j} := by
  choose a ha using fun j => Multiset.card_eq_one.1 (hg.card j)
  exact ⟨a, ha⟩

theorem geo_tw (H : Hodge) {p n : ℕ} [Fact p.Prime] (M : Fld) (hfd : IsFiniteOverRat M) (μ ν : HTw p) (ρ : Rep p n) (θ : Rep p 1)
    (a : (Qb →+* Ql p) → ℤ) (ha : ∀ j, ν j = {a j}) (hgρ : Geo .dR M μ ρ) (hgθ : Geo .dR M ν θ) :
    Geo .dR M (fun j => (μ j).map (· + a j)) (twRep (rankOneCharacter θ) ρ) := by
  have h1 : Geo .dR M ν (chRep (rankOneCharacter θ)) := by rw [chRep_chOf_eq_self]; exact hgθ
  have h2 : Geo .pcr M (fun j => {a j}) (chRep (rankOneCharacter θ)) := by
    have := H.char p M ν _ hfd h1
    have he : ν = fun j => {a j} := funext ha
    rw [he] at this; exact this
  exact (H.twist p).1 n .dR M μ a (rankOneCharacter θ) ρ hfd h2 hgρ

theorem wt_eq (B : Basic) (H : Hodge) {p m : ℕ} [Fact p.Prime] (F KF : Fld) (s t : AbsGaloisRat) (hfd : IsFiniteOverRat F)
    (hfdKF : IsFiniteOverRat KF) (hFKF : F ≤ KF) (hs : Moves s F F) (ht : Moves t F F) (σ : Rep p m) (w : HTw p)
    (hσ : IsRep F σ) (hirr : Irr KF (conjugateRep s σ)) (hg : Geo .dR F w σ)
    (htr : ∀ g ∈ Gal KF, trc (conjugateRep s σ) g = trc (conjugateRep t σ) g) :
    ∀ j : Qb →+* Ql p, w (j.comp (s : Qb →+* Qb)) = w (j.comp (t : Qb →+* Qb)) := by
  have hcs : IsRep F (conjugateRep s σ) := ((B.ops p m F σ hfd hσ).2.2.2.1 s F hs).1
  have hct : IsRep F (conjugateRep t σ) := ((B.ops p m F σ hfd hσ).2.2.2.1 t F ht).1
  have hcsK : IsRep KF (conjugateRep s σ) := ((B.ops p m F _ hfd hcs).2.2.2.2.2 KF hfdKF hFKF).1
  have hctK : IsRep KF (conjugateRep t σ) := ((B.ops p m F _ hfd hct).2.2.2.2.2 KF hfdKF hFKF).1
  have hiso : Iso KF (conjugateRep s σ) (conjugateRep t σ) := (B.bn p m KF _ hfdKF hcsK).2.1 _ hctK hirr htr
  have g1 := H.res p m .dR F KF _ _ hfdKF hFKF (H.conj p m .dR F F s w σ hfd hfd hs hg)
  have g1' := H.iso p m .dR KF _ _ _ hfdKF hiso g1
  have g2 := H.res p m .dR F KF _ _ hfdKF hFKF (H.conj p m .dR F F t w σ hfd hfd ht hg)
  have hu := (H.uniq p m .dR .dR KF _ _ _ hfdKF g1' g2).1
  exact fun j => congrFun hu j

theorem wt_x (H : Hodge) {p n : ℕ} [Fact p.Prime] (L : Fld) (hfd : IsFiniteOverRat L) (μ : HTw p) (ρ : Rep p n)
    (hg : Geo .dR L μ ρ) (s : AbsGaloisRat) (hs : s ∈ Gal L) (j : Qb →+* Ql p) : μ (j.comp (s : Qb →+* Qb)) = μ j := by
  refine (H.uniq p n .dR .dR L μ μ ρ hfd hg hg).2 _ _ fun y hy => ?_
  have := (IntermediateField.mem_fixingSubgroup_iff L s).1 hs y hy
  simp [this]

theorem wt_ne (H : Hodge) {p n c : ℕ} [Fact p.Prime] (L : Fld) (hfd : IsFiniteOverRat L) (x : Fin c → AbsGaloisRat) (hxL : ∀ i, x i ∈ Gal L)
    (μ ν : HTw p) (ρ : Rep p n) (hn : 0 < n) (hg : Geo .dR L μ ρ) (a : (Qb →+* Ql p) → ℤ) (ha : ∀ j, ν j = {a j})
    (hreg : ∃ j : Qb →+* Ql p, (pairwiseSums (μ j) (∑ i, ν (j.comp (x i : Qb →+* Qb)))).Nodup) (i i' : Fin c) (hne : i ≠ i')
    (he : ∀ j : Qb →+* Ql p, (μ (j.comp (x i : Qb →+* Qb))).map (· + a (j.comp (x i : Qb →+* Qb))) =
      (μ (j.comp (x i' : Qb →+* Qb))).map (· + a (j.comp (x i' : Qb →+* Qb)))) : False := by
  obtain ⟨j, hj⟩ := hreg
  simp only [ha, sumset_finset_sum, sumset_singleton₂] at hj
  have hd := nodup_sum_disj _ hj i i' hne
  have h1 := he j
  rw [wt_x H L hfd μ ρ hg _ (hxL i), wt_x H L hfd μ ρ hg _ (hxL i')] at h1
  rw [h1] at hd
  have hcard : 0 < ((μ j).map (· + a (j.comp (x i' : Qb →+* Qb)))).card := by
    rw [Multiset.card_map, hg.card j]; exact hn
  obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.1 hcard
  exact Multiset.disjoint_left.1 hd hy hy

end ConjugateIrreducibilityLemmas
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St
namespace ConjugateIrreducibilityLemmas

theorem conjIff (S : Subgroup AbsGaloisRat) (t y : AbsGaloisRat) (ht : t ∈ S) : t⁻¹ * y * t ∈ S ↔ y ∈ S := by
  rw [S.mul_mem_cancel_right ht, S.mul_mem_cancel_left (S.inv_mem ht)]

theorem irreducible_restrict_of_ker_cyclotomic_le (B : Basic) (H : Hodge) {p n c : ℕ} [Fact p.Prime] (L M : Fld) (x : Fin c → AbsGaloisRat) (ρ : Rep p n)
    (θ : Rep p 1) (V : Rep p c) (τ : Rep p (n * c)) (μ ν : HTw p) (hfdM : IsFiniteOverRat M) (hLM : L ≤ M)
    (hst : Stable (Gal L) M) (hx : ∀ i, eps p (x i) = 1) (hn : 0 < n) (hgρ : Geo .dR L μ ρ) (hiρ : IrrInf M ρ)
    (hgθ : Geo .dR M ν θ) (hVr : IsRep L V) (hind : IsInd L M x θ V) (hten : IsTens (Gal L) ρ V τ)
    (hreg : ∃ j : Qb →+* Ql p, (pairwiseSums (μ j) (∑ i, ν (j.comp (x i : Qb →+* Qb)))).Nodup)
    (K : Fld) (hfdK : IsFiniteOverRat K) (hLK : L ≤ K) (hK : ∀ g ∈ Gal L, eps p g = 1 → g ∈ Gal K) : Irr K τ := by
  have hfdL : IsFiniteOverRat L := ((B.gal.1 L M).2.2.2 hfdM hLM).1
  have hρL : IsRep L ρ := hgρ.rep
  have hρM : IsRep M ρ := ((B.ops p n L ρ hfdL hρL).2.2.2.2.2 M hfdM hLM).1
  have hθM : IsRep M θ := hgθ.rep
  have hχM : IsRep M (chRep (rankOneCharacter θ)) := by rw [chRep_chOf_eq_self]; exact hθM
  obtain ⟨a, ha⟩ := wt_one M ν θ hgθ
  have hgρM : Geo .dR M μ ρ := H.res p n .dR L M μ ρ hfdM hLM hgρ
  have hgσ := geo_tw H M hfdM μ ν ρ θ a ha hgρM hgθ
  have htw := (B.ops p n M ρ hfdM hρM).2.2.1 (rankOneCharacter θ) hχM
  have hσM : IsRep M (twRep (rankOneCharacter θ) ρ) := htw.1
  have hσi : IrrInf M (twRep (rankOneCharacter θ) ρ) := htw.2.2.2.2.1 hiρ
  have hreps : Reps L M x := hind.1
  have hxL : ∀ i, x i ∈ Gal L := hreps.1
  have hxK : ∀ i, x i ∈ Gal K := fun i => hK _ (hxL i) (hx i)
  obtain ⟨X, hX, hXind⟩ := (B.ind p n L M (Fin c) x _ hfdM hLM hσM).1 hreps
  have hI := (B.ind p n L M (Fin c) x _ hfdM hLM hσM).2 _ X hX hXind
  have hindK : IsInd K (K ⊔ M) x (twRep (rankOneCharacter θ) ρ) X :=
    hI.2.2.2.2.2.2 K x hLK (fun i => ⟨hxK i, by rw [inv_mul_cancel]; exact one_mem _⟩)
  have hfdKM : IsFiniteOverRat (K ⊔ M) := (B.gal.1 K M).2.2.1 hfdK hfdM
  have hgKM : Gal (K ⊔ M) = Gal K ⊓ Gal M := (B.gal.1 K M).2.1
  have hMKM : M ≤ K ⊔ M := le_sup_right
  have hKKM : K ≤ K ⊔ M := le_sup_left
  have hGM : Gal M ≤ Gal L := (B.gal.1 L M).1.2 hLM
  have hGK : Gal K ≤ Gal L := (B.gal.1 L K).1.2 hLK
  have hXK : IsRep K X := ((B.ops _ _ L X hfdL hX).2.2.2.2.2 K hfdK hLK).1
  have hσKM : IsRep (K ⊔ M) (twRep (rankOneCharacter θ) ρ) := ((B.ops p n M _ hfdM hσM).2.2.2.2.2 _ hfdKM hMKM).1
  have hirr : Irr (K ⊔ M) (twRep (rankOneCharacter θ) ρ) := by
    intro W hW
    exact hσi W fun g hg he1 v hv => hW g (by rw [hgKM]; exact ⟨hK g (hGM hg) he1, hg⟩) v hv
  have hmv : ∀ s ∈ Gal L, Moves s M M := (((B.gal.1 L M).2.2.2 hfdM hLM).2.2.1).1 hst
  have hmvKM : ∀ s ∈ Gal K, Moves s (K ⊔ M) (K ⊔ M) := fun s hs g => by
    rw [hgKM]; simp only [Subgroup.mem_inf]; rw [hmv s (hGK hs) g, conjIff (Gal K) s g hs]
  have hstKM : Stable (Gal K) (K ⊔ M) := (((B.gal.1 K (K ⊔ M)).2.2.2 hfdKM hKKM).2.2.1).2 hmvKM
  have hcrit := ((B.ind p n K (K ⊔ M) (Fin c) x _ hfdKM hKKM hσKM).2 _ X hXK hindK).2.2.2.2.2.1 hn hstKM hirr
  have hXirr : Irr K X := hcrit.2 fun i i' ht => by
    by_contra hne
    apply wt_ne H L hfdL x hxL μ ν ρ hn hgρ a ha hreg i i' hne
    intro j
    have hirri : Irr (K ⊔ M) (conjugateRep (x i) (twRep (rankOneCharacter θ) ρ)) :=
      ((B.ops p n (K ⊔ M) _ hfdKM hσKM).2.2.2.1 (x i) _ (hmvKM _ (hxK i))).2.1 hirr
    exact wt_eq B H M (K ⊔ M) (x i) (x i') hfdM hfdKM hMKM (hmv _ (hxL i)) (hmv _ (hxL i')) _ _ hσM hirri hgσ ht j
  have hnc : Fintype.card (Fin c) * n = n * c := by simp [Nat.mul_comm]
  obtain ⟨X', htrX', hrepX', hirrX', -⟩ := castRep hnc X
  have hVI := (B.ind p 1 L M (Fin c) x θ hfdM hLM hθM).2 c V hVr hind
  have hτ := ((B.ops p n L ρ hfdL hρL).1 c V hVr).2 τ hten
  have hτK : IsRep K τ := ((B.ops _ _ L τ hfdL hτ.1).2.2.2.2.2 K hfdK hLK).1
  have htr : ∀ g ∈ Gal K, trc X' g = trc τ g := by
    intro g hg
    have hgL := hGK hg
    rw [htrX', hI.2.1 g hgL, hτ.2.1 g hgL, hVI.2.1 g hgL, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hh
    · rw [htw.2.2.1, trc_eq_chOf, trace_rep_inv_mul_mul L ρ hρL (x i) g (hxL i) hgL, mul_comm]
    · simp
  have hiso := (B.bn p _ K X' hfdK (hrepX' K hXK)).2.1 τ hτK (hirrX' K hXirr) htr
  exact ((B.ops p _ K X' hfdK (hrepX' K hXK)).2.2.2.2.1 τ hiso).2.2.1 (hirrX' K hXirr)

end ConjugateIrreducibilityLemmas
end RegularReciprocity
end
end
section
open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
open St

theorem irrFil (B : Basic) (H : Hodge) : IrrFil := by
  intro p _ n c L M x ρ θ V τ μ ν hfdM hLM hst hx hn hgρ hiρ hgθ hVr hind hten hreg
  have hfdL : IsFiniteOverRat L := ((B.gal.1 L M).2.2.2 hfdM hLM).1
  have hρL : IsRep L ρ := hgρ.rep
  have hτL : IsRep L τ := (((B.ops p n L ρ hfdL hρL).1 c V hVr).2 τ hten).1
  have hc : 0 < c := by
    obtain ⟨i, -⟩ := (hind.1.2 1 (one_mem _)).exists
    exact Fin.pos i
  have hnc : 0 < n * c := Nat.mul_pos hn hc
  have irrK' := fun K hfdK hLK hK =>
    ConjugateIrreducibilityLemmas.irreducible_restrict_of_ker_cyclotomic_le B H L M x ρ θ V τ μ ν hfdM hLM hst hx hn hgρ hiρ hgθ hVr hind hten hreg K hfdK hLK hK
  have hirrL : Irr L τ := irrK' L hfdL le_rfl (fun g hg _ => hg)
  obtain ⟨K, m, d, y, σ, hfdK, hLK, hKe, hm, hσK, hσi, hyind⟩ := B.cliff p (n * c) L τ hfdL hnc hτL hirrL
  have hGK : Gal K ≤ Gal L := (B.gal.1 L K).1.2 hLK
  have hyL : ∀ i, y i ∈ Gal L := hyind.1.1
  have heps := fun a b => (B.ab.2 p).2.2.2.1 a b
  have h1 : eps p (1 : AbsGaloisRat) = 1 := by
    have e := (heps 1 1).1
    rw [one_mul] at e
    have h0 := (heps 1 1).2
    exact mul_left_cancel₀ h0 (e.symm.trans (mul_one _).symm)
  have hconj : ∀ s g, eps p g = 1 → eps p (s⁻¹ * g * s) = 1 := by
    intro s g hg
    rw [(heps _ _).1, (heps _ _).1, hg, mul_one, ← (heps s⁻¹ s).1, inv_mul_cancel, h1]
  obtain ⟨K', hfdK', hK'⟩ := ConjugateIrreducibilityLemmas.core B L K y hfdL hfdK
  have hLK' : L ≤ K' := (B.gal.1 L K').1.1 (fun g hg => ((hK' g).1 hg).1)
  have hirrK' : Irr K' τ := irrK' K' hfdK' hLK' (fun g hg he => (hK' g).2
    ⟨hg, fun i => hKe _ (mul_mem (mul_mem (inv_mem (hyL i)) hg) (hyL i)) (hconj _ _ he)⟩)
  have hτK' : IsRep K' τ := ((B.ops _ _ L τ hfdL hτL).2.2.2.2.2 K' hfdK' hLK').1
  have hIy := (B.ind p m L K (Fin d) y σ hfdK hLK hσK).2 _ τ hτL hyind
  have hsum := hIy.2.2.1 (Gal K') (fun i g hg => ⟨((hK' g).1 hg).1, ((hK' g).1 hg).2 i⟩)
  have hd1 := ((B.bn p (n * c) K' τ hfdK' hτK').2.2.2.2 (Fin d) (fun _ => m) (fun i => conjugateRep (y i) σ) hsum).2.2.2.2
    hnc hirrK' (fun _ => hm)
  have hd : d = 1 := by simpa using hd1
  subst hd
  have hs : y 0 ∈ Gal K := by
    obtain ⟨i, hi, -⟩ := hyind.1.2 1 (one_mem _)
    have hi0 : i = 0 := Subsingleton.elim _ _
    rw [hi0, mul_one] at hi
    simpa using hi
  have hmv : Moves (y 0) K K := fun g => (ConjugateIrreducibilityLemmas.conjIff (Gal K) (y 0) g hs).symm
  have hcj := (B.ops p m K σ hfdK hσK).2.2.2.1 (y 0) K hmv
  have hmc : m = n * c := by simpa using hIy.1.symm
  obtain ⟨ρ', htr', hrep', -, hinf'⟩ := ConjugateIrreducibilityLemmas.castRep hmc (conjugateRep (y 0) σ)
  have hτK : IsRep K τ := ((B.ops _ _ L τ hfdL hτL).2.2.2.2.2 K hfdK hLK).1
  have htr : ∀ g ∈ Gal K, trc τ g = trc ρ' g := by
    intro g hg
    rw [htr', hIy.2.1 g (hGK hg), Fin.sum_univ_one, if_pos ((ConjugateIrreducibilityLemmas.conjIff _ _ _ hs).2 hg)]
    rfl
  have hiso := (B.bn p _ K τ hfdK hτK).2.1 ρ' (hrep' K hcj.1) (irrK' K hfdK hLK hKe) htr
  have hiso' := ((B.ops p _ K τ hfdK hτK).2.2.2.2.1 ρ' hiso).2.1
  have hinfK : IrrInf K τ := ((B.ops p _ K ρ' hfdK (hrep' K hcj.1)).2.2.2.2.1 τ hiso').2.2.2.1 (hinf' K (hcj.2.2.1 hσi))
  exact ((B.ops p _ L τ hfdL hτL).2.2.2.2.2 K hfdK hLK).2.2.1 hinfK

end RegularReciprocity

end
end
section
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
namespace QuadraticExtensionGalois
open St

theorem fix_eq (k : Fld) : IntermediateField.fixedField (Gal k) = k :=
  InfiniteGalois.fixedField_fixingSubgroup k
theorem gal_le_iff (k K : Fld) : Gal K ≤ Gal k ↔ k ≤ K := by
  constructor
  · intro h
    rw [← fix_eq k, ← fix_eq K]
    exact IntermediateField.fixedField_antitone h
  · intro h; exact IntermediateField.fixingSubgroup_antitone h
theorem gal_inj {k K : Fld} (h : Gal k = Gal K) : k = K :=
  le_antisymm ((gal_le_iff _ _).1 h.ge) ((gal_le_iff _ _).1 h.le)
theorem gal_sup (k K : Fld) : Gal (k ⊔ K) = Gal k ⊓ Gal K := IntermediateField.fixingSubgroup_sup
theorem gal_open (k : Fld) (h : IsFiniteOverRat k) : IsOpen (Gal k : Set AbsGaloisRat) := IntermediateField.fixingSubgroup_isOpen k
theorem open_gal (U : Subgroup AbsGaloisRat) (hU : IsOpen (U : Set AbsGaloisRat)) : ∃ k, IsFiniteOverRat k ∧ Gal k = U := by
  have e : Gal (IntermediateField.fixedField U) = U :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨U, U.isClosed_of_isOpen hU⟩
  refine ⟨IntermediateField.fixedField U, ?_, e⟩
  have : IsOpen ((IntermediateField.fixedField U).fixingSubgroup : Set AbsGaloisRat) := by
    change IsOpen (Gal _ : Set AbsGaloisRat); rw [e]; exact hU
  exact (InfiniteGalois.isOpen_iff_finite _).1 this
end QuadraticExtensionGalois
end RegularReciprocity
end
end
section
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
namespace QuadraticExtensionGalois
open St

theorem mem_gal {k : Fld} {g : AbsGaloisRat} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x :=
  IntermediateField.mem_fixingSubgroup_iff _ _
theorem mem_of_fix {k : Fld} {x : Qb} (h : ∀ g ∈ Gal k, g x = x) : x ∈ k := by
  rw [← fix_eq k]; exact fun g => h g g.2
theorem stable_iff (H : Subgroup AbsGaloisRat) (K : Fld) : Stable H K ↔ ∀ s ∈ H, Moves s K K := by
  constructor
  · intro h s hs g
    have h1 := h s hs
    have h2 := h s⁻¹ (H.inv_mem hs)
    constructor
    · intro hg; rw [mem_gal] at hg ⊢; intro x hx
      simp only [AlgEquiv.mul_apply]
      rw [hg _ (h1 x hx)]; exact AlgEquiv.symm_apply_apply s x
    · intro hg; rw [mem_gal] at hg ⊢; intro x hx
      have := hg _ (h2 x hx)
      simp only [AlgEquiv.mul_apply] at this
      have e : s (s⁻¹ x) = x := AlgEquiv.apply_symm_apply s x
      rw [e] at this
      have := congrArg s this
      rwa [show s (s⁻¹ (g x)) = g x from AlgEquiv.apply_symm_apply s _, e] at this
  · intro h s hs x hx
    apply mem_of_fix; intro g hg
    have := mem_gal.1 (((h s hs) g).1 hg) x hx
    simp only [AlgEquiv.mul_apply] at this
    have := congrArg s this
    rwa [show s (s⁻¹ (g (s x))) = g (s x) from AlgEquiv.apply_symm_apply s _] at this
theorem finiteDimensional_of_le_field {k K : Fld} (hK : IsFiniteOverRat K) (h : k ≤ K) : IsFiniteOverRat k :=
  FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap (IntermediateField.inclusion_injective h)
theorem finiteDimensional_sup_field {k K : Fld} (hk : IsFiniteOverRat k) (hK : IsFiniteOverRat K) : IsFiniteOverRat (k ⊔ K) := IntermediateField.finiteDimensional_sup k K
theorem exists_stable (K : Fld) (hK : IsFiniteOverRat K) : ∃ M : Fld, IsFiniteOverRat M ∧ K ≤ M ∧ Stable ⊤ M := by
  refine ⟨IntermediateField.normalClosure ℚ K Qb, inferInstance, IntermediateField.le_normalClosure K, ?_⟩
  intro s _ x hx
  have hn : Normal ℚ (IntermediateField.normalClosure ℚ K Qb) := by
    have : Algebra.IsAlgebraic ℚ K := Algebra.IsAlgebraic.of_finite ℚ K
    exact normalClosure.normal ℚ K Qb
  exact (IntermediateField.normal_iff_forall_map_le.1 hn) (s : Qb →ₐ[ℚ] Qb) ⟨x, hx, rfl⟩
end QuadraticExtensionGalois
end RegularReciprocity
end
end
section
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
namespace QuadraticExtensionGalois
open St

theorem quot_finite (k K : Fld) (hK : IsFiniteOverRat K) : Finite (Gal k ⧸ (Gal K).subgroupOf (Gal k)) := by
  have : Finite (K →ₐ[ℚ] Qb) := inferInstance
  refine Finite.of_injective (fun q => ((q.out : Gal k) : AbsGaloisRat).toAlgHom.comp K.val) ?_
  intro q1 q2 h
  rw [← q1.out_eq, ← q2.out_eq]
  apply QuotientGroup.eq.2
  change ((q1.out : AbsGaloisRat))⁻¹ * (q2.out : AbsGaloisRat) ∈ Gal K
  rw [mem_gal]; intro x hx
  have e : ((q1.out : Gal k) : AbsGaloisRat) x = ((q2.out : Gal k) : AbsGaloisRat) x := congrArg (fun f : K →ₐ[ℚ] Qb => f ⟨x, hx⟩) h
  rw [AlgEquiv.mul_apply, ← e, AlgEquiv.aut_inv]
  exact AlgEquiv.symm_apply_apply _ _
theorem exists_reps (k K : Fld) (hK : IsFiniteOverRat K) : ∃ (r : ℕ) (x : Fin r → AbsGaloisRat), Reps k K x := by
  have := quot_finite k K hK
  set Q := Gal k ⧸ (Gal K).subgroupOf (Gal k)
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  refine ⟨r, fun i => ((e.symm i).out : AbsGaloisRat), fun i => (e.symm i).out.2, ?_⟩
  intro g hg
  refine ⟨e (QuotientGroup.mk ⟨g, hg⟩), ?_, ?_⟩
  · simp only [Equiv.symm_apply_apply]
    have h1 : (QuotientGroup.mk (QuotientGroup.mk ⟨g, hg⟩ : Q).out : Q) = QuotientGroup.mk ⟨g, hg⟩ :=
      QuotientGroup.out_eq' _
    have h2 := QuotientGroup.eq.1 h1
    exact h2
  · intro j hj
    have h1 : (QuotientGroup.mk (e.symm j).out : Q) = QuotientGroup.mk ⟨g, hg⟩ := QuotientGroup.eq.2 hj
    rw [QuotientGroup.out_eq'] at h1
    exact (Equiv.symm_apply_eq e).1 h1
end QuadraticExtensionGalois
end RegularReciprocity
end
end
section
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
namespace QuadraticExtensionGalois
open St

theorem gal_mul_mem {M : Fld} {a b : AbsGaloisRat} (ha : a ∈ Gal M) (hb : b ∈ Gal M) : a * b ∈ Gal M := (Gal M).mul_mem ha hb
def galoisProductSubgroup (k L M : Fld) (hkL : k ≤ L) (hs : Stable (Gal k) M) : Subgroup AbsGaloisRat where
  carrier := {g | ∃ h ∈ Gal L, h⁻¹ * g ∈ Gal M}
  one_mem' := ⟨1, (Gal L).one_mem, by simpa using (Gal M).one_mem⟩
  mul_mem' := by
    rintro a b ⟨h1, m1, e1⟩ ⟨h2, m2, e2⟩
    have hk : h2 ∈ Gal k := (gal_le_iff k L).2 hkL m2
    refine ⟨h1 * h2, (Gal L).mul_mem m1 m2, ?_⟩
    have c : h2⁻¹ * (h1⁻¹ * a) * h2 ∈ Gal M := by
      have := ((stable_iff _ _).1 hs h2 hk (h1⁻¹ * a)).1 e1
      simpa using this
    have := (Gal M).mul_mem c e2
    simpa [mul_assoc] using this
  inv_mem' := by
    rintro a ⟨h, m, e⟩
    have hk : h ∈ Gal k := (gal_le_iff k L).2 hkL m
    refine ⟨h⁻¹, (Gal L).inv_mem m, ?_⟩
    have := ((stable_iff _ _).1 hs h⁻¹ ((Gal k).inv_mem hk) (h⁻¹ * a)⁻¹).1 ((Gal M).inv_mem e)
    have r : h⁻¹⁻¹ * (h⁻¹ * a)⁻¹ * h⁻¹ = h⁻¹⁻¹ * a⁻¹ := by group
    rw [r] at this; exact this
theorem disj (k M L : Fld) (hM : IsFiniteOverRat M) (hkM : k ≤ M) (hkL : k ≤ L) (hs : Stable (Gal k) M) :
    L ⊓ M = k ↔ ∀ g ∈ Gal k, ∃ h ∈ Gal L, h⁻¹ * g ∈ Gal M := by
  set T := galoisProductSubgroup k L M hkL hs
  have hML : Gal M ≤ T := fun g hg => ⟨1, (Gal L).one_mem, by simpa using hg⟩
  have hLT : Gal L ≤ T := fun g hg => ⟨g, hg, by simpa using (Gal M).one_mem⟩
  have hTk : T ≤ Gal k := by
    rintro g ⟨h, m, e⟩
    have := (Gal k).mul_mem ((gal_le_iff k L).2 hkL m) ((gal_le_iff k M).2 hkM e)
    simpa using this
  have hTo : IsOpen (T : Set AbsGaloisRat) := Subgroup.isOpen_mono hML (gal_open M hM)
  obtain ⟨F, -, hF⟩ := open_gal T hTo
  have hFL : F ≤ L := (gal_le_iff F L).1 (hF ▸ hLT)
  have hFM : F ≤ M := (gal_le_iff F M).1 (hF ▸ hML)
  have hTI : T ≤ Gal (L ⊓ M) := by
    rintro g ⟨h, m, e⟩
    rw [mem_gal]; intro x hx
    have e1 := mem_gal.1 m x hx.1
    have e2 := mem_gal.1 e x hx.2
    have : g = h * (h⁻¹ * g) := by group
    rw [this, AlgEquiv.mul_apply, e2, e1]
  have hIF : L ⊓ M ≤ F := (gal_le_iff _ _).1 (hF ▸ hTI)
  have hEq : L ⊓ M = F := le_antisymm hIF (le_inf hFL hFM)
  constructor
  · intro h g hg
    have : g ∈ Gal F := by rw [← hEq, h]; exact hg
    rw [hF] at this; exact this
  · intro h
    apply gal_inj
    rw [hEq, hF]
    exact le_antisymm hTk (fun g hg => h g hg)
end QuadraticExtensionGalois
end RegularReciprocity
end
end
section
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
namespace QuadraticExtensionGalois
open St

theorem niceR_of_algEquiv {k k' : Fld} (e : k ≃ₐ[ℚ] k') (h : IsTotallyRealNumberField k) : IsTotallyRealNumberField k' := by
  obtain ⟨_, h⟩ := h
  have : NumberField k' := NumberField.of_ringEquiv k k' e.toRingEquiv
  exact ⟨this, NumberField.IsTotallyReal.ofRingEquiv e.toRingEquiv⟩
theorem niceC_of_algEquiv {k k' : Fld} (e : k ≃ₐ[ℚ] k') (h : IsCMNumberField₂ k) : IsCMNumberField₂ k' := by
  obtain ⟨_, h⟩ := h
  have nf : NumberField k' := NumberField.of_ringEquiv k k' e.toRingEquiv
  letI : Algebra k k' := e.toRingEquiv.toRingHom.toAlgebra
  have tc : NumberField.IsTotallyComplex k' := NumberField.isTotallyComplex_of_algebra k k'
  let F := NumberField.maximalRealSubfield k
  letI : Algebra F k' := (e.toRingEquiv.toRingHom.comp F.subtype).toAlgebra
  let l : k ≃ₗ[F] k' := { e.toRingEquiv with map_smul' := fun c x => map_mul e.toRingEquiv _ _ }
  have q : Module.finrank F k' = 2 := by
    rw [← l.finrank_eq]; exact Algebra.IsQuadraticExtension.finrank_eq_two F k
  have : Algebra.IsQuadraticExtension F k' := { toFree := Module.Free.of_divisionRing F k', finrank_eq_two' := q }
  exact ⟨nf, NumberField.IsCMField.ofCMExtension F k'⟩
theorem nice_tr {k k' : Fld} (e : k ≃ₐ[ℚ] k') (h : Nice k) : Nice k' := by
  obtain ⟨i, h | h⟩ := h
  · obtain ⟨j, h'⟩ := niceR_of_algEquiv e ⟨i, h⟩; exact ⟨j, Or.inl h'⟩
  · obtain ⟨j, h'⟩ := niceC_of_algEquiv e ⟨i, h⟩; exact ⟨j, Or.inr h'⟩
theorem moves_map (s : AbsGaloisRat) (k : Fld) : Moves s k (k.map (s : Qb →ₐ[ℚ] Qb)) := by
  intro g
  constructor
  · intro hg; rw [mem_gal] at hg ⊢; intro x hx
    have := hg (s x) ⟨x, hx, rfl⟩
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, this, AlgEquiv.aut_inv]
    exact AlgEquiv.symm_apply_apply _ _
  · intro hg; rw [mem_gal] at hg ⊢
    rintro _ ⟨x, hx, rfl⟩
    have := congrArg s (hg x hx)
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply] at this
    exact this
theorem move_ex (k : Fld) (hk : IsFiniteOverRat k) (s : AbsGaloisRat) : ∃ k', IsFiniteOverRat k' ∧ Moves s k k' ∧ (Nice k → Nice k') ∧ (IsCMNumberField₂ k → IsCMNumberField₂ k') := by
  let e : k ≃ₐ[ℚ] k.map (s : Qb →ₐ[ℚ] Qb) := IntermediateField.equivMap k (s : Qb →ₐ[ℚ] Qb)
  exact ⟨_, LinearEquiv.finiteDimensional e.toLinearEquiv, moves_map s k, nice_tr e, niceC_of_algEquiv e⟩
theorem fGal : GaloisCorrespondenceLaws := by
  refine ⟨fun k K => ⟨gal_le_iff k K, gal_sup k K, finiteDimensional_sup_field, fun hK hkK => ⟨finiteDimensional_of_le_field hK hkK, exists_reps k K hK, stable_iff _ _, ?_⟩⟩,
    fun k hk => ⟨gal_open k hk, move_ex k hk⟩, open_gal, fun k M L hM _ hkM hkL hs => disj k M L hM hkM hkL hs⟩
  obtain ⟨M, h1, h2, h3⟩ := exists_stable K hK
  exact ⟨M, h1, h2, fun s _ => h3 s trivial⟩
end QuadraticExtensionGalois
end RegularReciprocity
end
end
section
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
namespace QuadraticExtensionGalois
open St

theorem cc_of (j : Qb →+* ℂ) : ∃ c : AbsGaloisRat, ∀ x, j (c x) = star (j x) := by
  letI : Algebra Qb ℂ := j.toAlgebra
  have : IsScalarTower ℚ Qb ℂ := IsScalarTower.of_algebraMap_eq (fun x => by
    change _ = j _
    exact (map_ratCast j x).symm.trans (by simp))
  let ψ : Qb →ₐ[ℚ] ℂ := ((starRingEnd ℂ).comp j).toRatAlgHom
  refine ⟨ψ.restrictNormal' Qb, fun x => ?_⟩
  have := ψ.restrictNormal_commutes Qb x
  exact this

theorem emb_ne : Nonempty (Qb →+* ℂ) := by
  exact ⟨(IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := Qb)).toRingHom⟩

theorem cc_ex : ∃ c, IsComplexConjugationElement c := by
  obtain ⟨j⟩ := emb_ne
  obtain ⟨c, hc⟩ := cc_of j
  exact ⟨c, j, hc⟩

theorem cc_sq {c : AbsGaloisRat} (h : IsComplexConjugationElement c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := h
  ext z
  apply φ.injective
  simp only [AlgEquiv.mul_apply, AlgEquiv.one_apply, hφ, star_star]

theorem cc_conj {c : AbsGaloisRat} (h : IsComplexConjugationElement c) (g : AbsGaloisRat) : IsComplexConjugationElement (g * c * g⁻¹) := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.comp (g⁻¹ : AbsGaloisRat).toRingEquiv.toRingHom, fun z => ?_⟩
  simp only [RingHom.comp_apply, AlgEquiv.mul_apply]
  change φ (g⁻¹ (g (c (g⁻¹ z)))) = star (φ (g⁻¹ z))
  rw [show g⁻¹ (g (c (g⁻¹ z))) = c (g⁻¹ z) from AlgEquiv.symm_apply_apply g _, hφ]

theorem cc_inv_eq {c : AbsGaloisRat} (h : IsComplexConjugationElement c) : c⁻¹ = c := by
  have := cc_sq h
  exact inv_eq_of_mul_eq_one_right this

theorem cc_root {c : AbsGaloisRat} (h : IsComplexConjugationElement c) {z : Qb} {n : ℕ} (hn : 0 < n) (hz : z ^ n = 1) : c z = z⁻¹ := by
  obtain ⟨φ, hφ⟩ := h
  apply φ.injective
  rw [hφ, map_inv₀]
  have h1 : φ z ^ n = 1 := by rw [← map_pow, hz, map_one]
  have h2 : ‖φ z‖ = 1 := by
    have := congrArg norm h1
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').1 this
  have h3 : φ z ≠ 0 := by intro h0; rw [h0, norm_zero] at h2; exact zero_ne_one h2
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h2]
  simp
end QuadraticExtensionGalois
end RegularReciprocity
end
end
section
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
namespace QuadraticExtensionGalois
open St

instance hasE (q i : ℕ) [Fact q.Prime] : HasEnoughRootsOfUnity Qb (q ^ i) := inferInstance

theorem chi_cc (q : ℕ) [Fact q.Prime] {c : AbsGaloisRat} (h : IsComplexConjugationElement c) :
    ((cyclotomicCharacter Qb q c.toRingEquiv : ℤ_[q]ˣ) : ℤ_[q]) = -1 := by
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  rw [cyclotomicCharacter.toZModPow, map_neg, map_one]
  have hq : 0 < q ^ n := pow_pos (Fact.out : q.Prime).pos n
  haveI : NeZero (q ^ n) := ⟨hq.ne'⟩
  rw [← modularCyclotomicCharacter.unique]
  intro t ht
  have ht' : (t : Qb) ^ (q ^ n) = 1 := by
    have := (mem_rootsOfUnity _ _).1 ht
    rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
  change c (t : Qb) = _
  rw [cc_root h hq ht']
  obtain ⟨m, hm⟩ : ∃ m, q ^ n = m + 1 := ⟨q ^ n - 1, by omega⟩
  have hv : ((-1 : ZMod (q ^ n))).val = q ^ n - 1 := by
    rw [hm]; simp [ZMod.val_neg_one]
  rw [hv]
  have hu : (t : Qb) ≠ 0 := t.ne_zero
  rw [eq_comm, ← mul_eq_one_iff_eq_inv₀ hu, ← pow_succ, Nat.sub_add_cancel hq, ht']

theorem eps_cc (q : ℕ) [Fact q.Prime] {c : AbsGaloisRat} (h : IsComplexConjugationElement c) : eps q c = -1 := by
  unfold eps
  rw [chi_cc q h]
  simp
end QuadraticExtensionGalois
end RegularReciprocity
end
end
section
open DworkFamily.St NumberField
noncomputable section
namespace RegularReciprocity
namespace QuadraticExtensionGalois
open St

def ComplexConjugationProductsFix (k : Fld) : Prop := ∀ c c', IsComplexConjugationElement c → IsComplexConjugationElement c' → c * c' ∈ Gal k

theorem nf_of (k : Fld) (hk : IsFiniteOverRat k) : NumberField k := ⟨⟩

theorem emb_ext (k : Fld) (ψ : k →+* ℂ) : ∃ φ : Qb →+* ℂ, ∀ x : k, φ x = ψ x := by
  letI : Algebra k ℂ := ψ.toAlgebra
  have : Algebra.IsAlgebraic k Qb := Algebra.IsAlgebraic.tower_top (K := ℚ) k
  refine ⟨(IsAlgClosed.lift (M := ℂ) (R := k) (S := Qb)).toRingHom, fun x => ?_⟩
  exact (IsAlgClosed.lift (M := ℂ) (R := k) (S := Qb)).commutes x

theorem gc_act {k : Fld} (h : ComplexConjugationProductsFix k) {c c' : AbsGaloisRat} (hc : IsComplexConjugationElement c) (hc' : IsComplexConjugationElement c') {x : Qb} (hx : x ∈ k) :
    c x = c' x := by
  have e := mem_gal.1 (h c c' hc hc') x hx
  simp only [AlgEquiv.mul_apply] at e
  have := congrArg c e
  rwa [show c (c (c' x)) = (c * c) (c' x) from rfl, cc_sq hc, AlgEquiv.one_apply, eq_comm] at this

theorem gc_stab {k : Fld} (h : ComplexConjugationProductsFix k) {c : AbsGaloisRat} (hc : IsComplexConjugationElement c) {x : Qb} (hx : x ∈ k) : c x ∈ k := by
  apply mem_of_fix
  intro g hg
  have e := gc_act h (cc_conj hc g) hc hx
  simp only [AlgEquiv.mul_apply] at e
  rw [mem_gal.1 (inv_mem hg) x hx] at e
  exact e

theorem real_of {k : Fld} (hk : IsFiniteOverRat k) (h : ∀ c, IsComplexConjugationElement c → c ∈ Gal k) : IsTotallyRealNumberField k := by
  letI := nf_of k hk
  refine ⟨this, ⟨fun v => ?_⟩⟩
  rw [InfinitePlace.isReal_iff]
  obtain ⟨φ, hφ⟩ := emb_ext k v.embedding
  obtain ⟨c, hc⟩ := cc_of φ
  ext x
  change starRingEnd ℂ (v.embedding x) = v.embedding x
  rw [← hφ]
  change star (φ x) = φ x
  rw [← hc]
  congr 1
  exact mem_gal.1 (h c ⟨φ, hc⟩) x x.2

theorem gal_of_real {k : Fld} (h : IsTotallyRealNumberField k) {c : AbsGaloisRat} (hc : IsComplexConjugationElement c) : c ∈ Gal k := by
  obtain ⟨_, hr⟩ := h
  obtain ⟨φ, hφ⟩ := hc
  rw [mem_gal]; intro x hx
  apply φ.injective
  rw [hφ]
  have := IsTotallyReal.complexEmbedding_isReal (φ.comp (algebraMap k Qb))
  have e := RingHom.congr_fun this ⟨x, hx⟩
  exact e
end QuadraticExtensionGalois
end RegularReciprocity
end
end
section
open DworkFamily.St NumberField NumberField.ComplexEmbedding
noncomputable section
namespace RegularReciprocity
namespace QuadraticExtensionGalois
open St

def tau (k : Fld) (h : ComplexConjugationProductsFix k) (c₀ : AbsGaloisRat) (hc : IsComplexConjugationElement c₀) : k ≃ₐ[ℚ] k where
  toFun x := ⟨c₀ x, gc_stab h hc x.2⟩
  invFun x := ⟨c₀ x, gc_stab h hc x.2⟩
  left_inv x := Subtype.ext (by
    change c₀ (c₀ x) = x
    rw [← AlgEquiv.mul_apply, cc_sq hc, AlgEquiv.one_apply])
  right_inv x := Subtype.ext (by
    change c₀ (c₀ x) = x
    rw [← AlgEquiv.mul_apply, cc_sq hc, AlgEquiv.one_apply])
  map_mul' x y := Subtype.ext (map_mul c₀ (x : Qb) y)
  map_add' x y := Subtype.ext (map_add c₀ (x : Qb) y)
  commutes' r := Subtype.ext (c₀.commutes r)

theorem tau_apply (k : Fld) (h : ComplexConjugationProductsFix k) (c₀ : AbsGaloisRat) (hc : IsComplexConjugationElement c₀) (x : k) : (tau k h c₀ hc x : Qb) = c₀ x := rfl

theorem tau_conj (k : Fld) (h : ComplexConjugationProductsFix k) (c₀ : AbsGaloisRat) (hc : IsComplexConjugationElement c₀) (ψ : k →+* ℂ) : IsConj ψ (tau k h c₀ hc) := by
  obtain ⟨φ, hφ⟩ := emb_ext k ψ
  obtain ⟨c, hcφ⟩ := cc_of φ
  ext x
  change starRingEnd ℂ (ψ x) = ψ (tau k h c₀ hc x)
  rw [← hφ, ← hφ, tau_apply, ← gc_act h ⟨φ, hcφ⟩ hc x.2, hcφ]
  rfl

theorem tau_ne (k : Fld) (h : ComplexConjugationProductsFix k) (c₀ : AbsGaloisRat) (hc : IsComplexConjugationElement c₀) (hn : c₀ ∉ Gal k) : tau k h c₀ hc ≠ 1 := by
  intro e
  apply hn
  rw [mem_gal]; intro x hx
  have := congrArg Subtype.val (AlgEquiv.ext_iff.1 e ⟨x, hx⟩)
  exact this

theorem cm_of {k : Fld} (hk : IsFiniteOverRat k) (h : ComplexConjugationProductsFix k) {c₀ : AbsGaloisRat} (hc : IsComplexConjugationElement c₀) (hn : c₀ ∉ Gal k) : IsCMNumberField₂ k := by
  letI := nf_of k hk
  refine ⟨this, ?_⟩
  set σ := tau k h c₀ hc
  have hσ : ∀ φ : k →+* ℂ, IsConj φ σ := tau_conj k h c₀ hc
  have hne := tau_ne k h c₀ hc hn
  have : IsTotallyComplex k := ⟨fun v => by
    rw [InfinitePlace.isComplex_iff]
    exact (isConj_ne_one_iff (hσ _)).1 hne⟩
  let φ : k →+* ℂ := Classical.choice (inferInstance : Nonempty _)
  have hσ' : Nat.card (Subgroup.zpowers σ) = 2 := by
    rw [Nat.card_zpowers, orderOf_isConj_two_of_ne_one (hσ φ)]
    exact hne
  have : Finite (Subgroup.zpowers σ) := Nat.finite_of_card_ne_zero (by positivity)
  let L := FixedPoints.subfield (Subgroup.zpowers σ) k
  have : IsTotallyReal L := ⟨fun w ↦ by
    obtain ⟨W, rfl⟩ := w.comap_surjective (K := k)
    dsimp only
    rw [← InfinitePlace.mk_embedding W, InfinitePlace.comap_mk, InfinitePlace.isReal_mk_iff]
    exact ComplexEmbedding.IsConj.isReal_comp
     (σ := IsGaloisGroup.mulEquivAlgEquiv (Subgroup.zpowers σ) L k ⟨σ, Subgroup.mem_zpowers σ⟩)
      (hσ W.embedding)⟩
  have : Algebra.IsQuadraticExtension L k :=
    { finrank_eq_two' := by rw [← IsGaloisGroup.card_eq_finrank (Subgroup.zpowers σ) L k, hσ'] }
  exact IsCMField.ofCMExtension L k
end QuadraticExtensionGalois
end RegularReciprocity
end
end
section
open DworkFamily.St NumberField NumberField.ComplexEmbedding
noncomputable section
namespace RegularReciprocity
namespace QuadraticExtensionGalois
open St

theorem cm_act {k : Fld} [NumberField k] [IsCMField k] {c : AbsGaloisRat} (hc : IsComplexConjugationElement c) {x : Qb} (hx : x ∈ k) :
    c x = ((IsCMField.complexConj k ⟨x, hx⟩ : k) : Qb) := by
  obtain ⟨φ, hφ⟩ := hc
  apply φ.injective
  rw [hφ]
  have := IsCMField.complexEmbedding_complexConj (K := k) (φ.comp (algebraMap k Qb)) ⟨x, hx⟩
  exact this.symm

theorem nice_gc {k : Fld} (h : Nice k) : ComplexConjugationProductsFix k := by
  obtain ⟨_, h | h⟩ := h
  · intro c c' hc hc'
    exact mul_mem (gal_of_real ⟨inferInstance, h⟩ hc) (gal_of_real ⟨inferInstance, h⟩ hc')
  · intro c c' hc hc'
    rw [mem_gal]; intro x hx
    rw [AlgEquiv.mul_apply, cm_act hc' hx, cm_act hc (SetLike.coe_mem _)]
    simp only [Subtype.coe_eta, IsCMField.complexConj_apply_apply]

theorem notin_of_C {k : Fld} (h : IsCMNumberField₂ k) {c : AbsGaloisRat} (hc : IsComplexConjugationElement c) : c ∉ Gal k := by
  obtain ⟨_, h⟩ := h
  intro hg
  obtain ⟨φ, hφ⟩ := hc
  apply IsTotallyComplex.complexEmbedding_not_isReal (φ.comp (algebraMap k Qb))
  ext x
  change star (φ x) = φ x
  rw [← hφ, mem_gal.1 hg x x.2]

theorem nice_iff {k : Fld} (hk : IsFiniteOverRat k) : Nice k ↔ ComplexConjugationProductsFix k := by
  refine ⟨nice_gc, fun h => ?_⟩
  by_cases hall : ∀ c, IsComplexConjugationElement c → c ∈ Gal k
  · obtain ⟨i, r⟩ := real_of hk hall
    exact ⟨i, Or.inl r⟩
  · push Not at hall
    obtain ⟨c₀, hc, hn⟩ := hall
    obtain ⟨i, r⟩ := cm_of hk h hc hn
    exact ⟨i, Or.inr r⟩

theorem niceC_iff_complexConj_not_mem {k : Fld} (hk : IsFiniteOverRat k) : IsCMNumberField₂ k ↔ Nice k ∧ ∀ c, IsComplexConjugationElement c → c ∉ Gal k := by
  refine ⟨fun h => ⟨?_, fun c hc => notin_of_C h hc⟩, fun ⟨h1, h2⟩ => ?_⟩
  · obtain ⟨i, r⟩ := h
    exact ⟨i, Or.inr r⟩
  · obtain ⟨c₀, hc⟩ := cc_ex
    exact cm_of hk (nice_gc h1) hc (h2 c₀ hc)
end QuadraticExtensionGalois
end RegularReciprocity
end
end
section
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
namespace QuadraticExtensionGalois
open St

def Sg (k : Fld) (c : AbsGaloisRat) (h : ComplexConjugationProductsFix k) (hc : IsComplexConjugationElement c) : Subgroup AbsGaloisRat where
  carrier := {g | (∀ x ∈ k, g x = x) ∨ ∀ x ∈ k, g x = c x}
  one_mem' := Or.inl fun _ _ => rfl
  mul_mem' := by
    intro a b ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact Or.inl fun x hx => by rw [AlgEquiv.mul_apply, hb x hx, ha x hx]
    · exact Or.inr fun x hx => by rw [AlgEquiv.mul_apply, hb x hx, ha _ (gc_stab h hc hx)]
    · exact Or.inr fun x hx => by rw [AlgEquiv.mul_apply, hb x hx, ha x hx]
    · refine Or.inl fun x hx => ?_
      rw [AlgEquiv.mul_apply, hb x hx, ha _ (gc_stab h hc hx), ← AlgEquiv.mul_apply, cc_sq hc,
        AlgEquiv.one_apply]
  inv_mem' := by
    intro a ha
    rcases ha with ha | ha
    · refine Or.inl fun x hx => ?_
      conv_lhs => rw [← ha x hx]
      rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]
    · refine Or.inr fun x hx => ?_
      have e : a (c x) = x := by
        rw [ha _ (gc_stab h hc hx), ← AlgEquiv.mul_apply, cc_sq hc, AlgEquiv.one_apply]
      conv_lhs => rw [← e]
      rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply]

theorem galP_le (k : Fld) (c : AbsGaloisRat) (h : ComplexConjugationProductsFix k) (hc : IsComplexConjugationElement c) : GalP k ≤ Sg k c h hc := by
  refine sup_le (fun g hg => Or.inl fun x hx => mem_gal.1 hg x hx) ?_
  rw [Subgroup.closure_le]
  intro c' hc'
  exact Or.inr fun x hx => gc_act h hc' hc hx

theorem mem_gal_or_complexConj_mul_mem_gal (k : Fld) (h : ComplexConjugationProductsFix k) {c : AbsGaloisRat} (hc : IsComplexConjugationElement c) {g : AbsGaloisRat} (hg : g ∈ GalP k) :
    g ∈ Gal k ∨ c * g ∈ Gal k := by
  rcases galP_le k c h hc hg with e | e
  · exact Or.inl (mem_gal.2 e)
  · refine Or.inr (mem_gal.2 fun x hx => ?_)
    rw [AlgEquiv.mul_apply, e x hx, ← AlgEquiv.mul_apply, cc_sq hc, AlgEquiv.one_apply]

theorem moves_cc (k : Fld) (h : ComplexConjugationProductsFix k) {c : AbsGaloisRat} (hc : IsComplexConjugationElement c) : Moves c k k := by
  intro g
  rw [cc_inv_eq hc]
  constructor
  · intro hg
    refine mem_gal.2 fun x hx => ?_
    simp only [AlgEquiv.mul_apply]
    rw [mem_gal.1 hg _ (gc_stab h hc hx), ← AlgEquiv.mul_apply, cc_sq hc, AlgEquiv.one_apply]
  · intro hg
    refine mem_gal.2 fun x hx => ?_
    have e := mem_gal.1 hg _ (gc_stab h hc hx)
    simp only [AlgEquiv.mul_apply] at e
    rw [show c (c x) = x by rw [← AlgEquiv.mul_apply, cc_sq hc, AlgEquiv.one_apply]] at e
    exact c.injective e

theorem last_cl {k : Fld} (hk : IsFiniteOverRat k) (hn : Nice k) : (∃ k₀, IsTotallyRealNumberField k₀ ∧ k₀ ≤ k ∧ Gal k₀ = GalP k) ∧
    ∀ c, IsComplexConjugationElement c → Moves c k k ∧ ∀ g ∈ GalP k, g ∈ Gal k ∨ c * g ∈ Gal k := by
  have h := nice_gc hn
  refine ⟨?_, fun c hc => ⟨moves_cc k h hc, fun g hg => mem_gal_or_complexConj_mul_mem_gal k h hc hg⟩⟩
  have ho : IsOpen (GalP k : Set AbsGaloisRat) := Subgroup.isOpen_mono le_sup_left (gal_open k hk)
  obtain ⟨k₀, hk₀, e⟩ := open_gal _ ho
  refine ⟨k₀, real_of hk₀ fun c hc => ?_, (gal_le_iff _ _).1 (e ▸ le_sup_left), e⟩
  rw [e]
  exact Subgroup.mem_sup_right (Subgroup.subset_closure hc)

theorem fCm : FCm := by
  refine ⟨cc_ex, fun c hc => ⟨cc_sq hc, fun g => cc_conj hc g⟩, fun j => ?_,
    fun q _ c hc => eps_cc q hc, fun k hk => ⟨nice_iff hk, ⟨fun h c hc => gal_of_real h hc, real_of hk⟩,
      niceC_iff_complexConj_not_mem hk, last_cl hk⟩⟩
  obtain ⟨c, h⟩ := cc_of j
  exact ⟨c, ⟨j, h⟩, h⟩
end QuadraticExtensionGalois
end RegularReciprocity
end
end
section
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
namespace QuadraticExtensionGalois
open St

theorem grp_step {G : Type*} [Group G] (N : Subgroup G) [N.Normal] [Finite (G ⧸ N)] (hn : N.index ≠ 1) :
    ∃ H : Subgroup G, N ≤ H ∧ (N.relIndex H).Prime := by
  have hc : Nat.card (G ⧸ N) ≠ 1 := by rwa [← Subgroup.index]
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hc
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := G ⧸ N) p hd
  refine ⟨(Subgroup.zpowers x).comap (QuotientGroup.mk' N), ?_, ?_⟩
  · intro g hg
    change (QuotientGroup.mk' N g) ∈ Subgroup.zpowers x
    have h1 : QuotientGroup.mk' N g = 1 := by rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']; exact hg
    rw [h1]; exact one_mem _
  · have hle : N ≤ (Subgroup.zpowers x).comap (QuotientGroup.mk' N) := by
      intro g hg
      change (QuotientGroup.mk' N g) ∈ Subgroup.zpowers x
      have h1 : QuotientGroup.mk' N g = 1 := by rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']; exact hg
      rw [h1]; exact one_mem _
    have e1 := Subgroup.relIndex_mul_index hle
    rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective N)] at e1
    have e2 := (Subgroup.zpowers x).index_mul_card
    rw [Nat.card_zpowers, hx] at e2
    have hpos : 0 < (Subgroup.zpowers x).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have e3 : N.relIndex ((Subgroup.zpowers x).comap (QuotientGroup.mk' N)) * (Subgroup.zpowers x).index =
        (Subgroup.zpowers x).index * p := by rw [e1]; exact e2.symm
    have : N.relIndex ((Subgroup.zpowers x).comap (QuotientGroup.mk' N)) = p := by
      rw [mul_comm] at e3
      exact Nat.eq_of_mul_eq_mul_left hpos e3
    rw [this]; exact hp
end QuadraticExtensionGalois
end RegularReciprocity
end
end
section
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
namespace QuadraticExtensionGalois
open St

theorem norm_K {k K : Fld} (hc : ∀ a ∈ Gal k, ∀ b ∈ Gal k, a * b * a⁻¹ * b⁻¹ ∈ Gal K) (hkK : k ≤ K)
    {s : AbsGaloisRat} (hs : s ∈ Gal k) : Moves s K K := by
  have hle : Gal K ≤ Gal k := (gal_le_iff k K).2 hkK
  intro g
  constructor
  · intro hg
    have h1 := hc s⁻¹ (inv_mem hs) g (hle hg)
    rw [inv_inv] at h1
    have e : s⁻¹ * g * s = (s⁻¹ * g * s * g⁻¹) * g := by group
    rw [e]; exact mul_mem h1 hg
  · intro hg
    have ht : s⁻¹ * g * s ∈ Gal k := hle hg
    have h1 := hc s hs _ ht
    have e : g = (s * (s⁻¹ * g * s) * s⁻¹ * (s⁻¹ * g * s)⁻¹) * (s⁻¹ * g * s) := by group
    rw [e]; exact mul_mem h1 hg

theorem tower (n : ℕ) : ∀ k K : Fld, IsFiniteOverRat K → k ≤ K → (∀ a ∈ Gal k, ∀ b ∈ Gal k, a * b * a⁻¹ * b⁻¹ ∈ Gal K) →
    (Gal K).relIndex (Gal k) = n → Relation.ReflTransGen IsPrimeGaloisStep k K := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro k K hK hkK hc hn
  by_cases h1 : (Gal K).relIndex (Gal k) = 1
  · have : K ≤ k := (gal_le_iff K k).1 (Subgroup.relIndex_eq_one.1 h1)
    rw [le_antisymm hkK this]
  · have hle : Gal K ≤ Gal k := (gal_le_iff k K).2 hkK
    let N := (Gal K).subgroupOf (Gal k)
    haveI : N.Normal := ⟨fun x hx g => by
      rw [Subgroup.mem_subgroupOf] at hx ⊢
      have := (norm_K hc hkK (inv_mem g.2) x).1 hx
      simpa [mul_assoc] using this⟩
    haveI : Finite (↥(Gal k) ⧸ N) := quot_finite k K hK
    obtain ⟨H', hNH, hp⟩ := grp_step N h1
    let H := H'.map (Gal k).subtype
    have hH : H.subgroupOf (Gal k) = H' := by
      ext x; simp [H, Subgroup.mem_subgroupOf]
    have hKH : Gal K ≤ H := fun g hg => ⟨⟨g, hle hg⟩, hNH (by rw [Subgroup.mem_subgroupOf]; exact hg), rfl⟩
    have hHk : H ≤ Gal k := Subgroup.map_subtype_le H'
    obtain ⟨E, hE, hGE⟩ := open_gal H (Subgroup.isOpen_mono hKH (gal_open K hK))
    have hkE : k ≤ E := (gal_le_iff k E).1 (hGE ▸ hHk)
    have hEK : E ≤ K := (gal_le_iff E K).1 (hGE ▸ hKH)
    have hpr : ((Gal K).relIndex (Gal E)).Prime := by
      rw [hGE, ← Subgroup.relIndex_subgroupOf hHk, hH]; exact hp
    have hmul := Subgroup.relIndex_mul_relIndex (Gal K) (Gal E) (Gal k) (hGE ▸ hKH : Gal K ≤ Gal E) (hGE ▸ hHk : Gal E ≤ Gal k)
    have hn0 : (Gal K).relIndex (Gal k) ≠ 0 := Subgroup.index_ne_zero_of_finite
    have hlt : (Gal E).relIndex (Gal k) < n := by
      rw [← hn, ← hmul]
      have h2 := hpr.two_le
      have hm0 : (Gal E).relIndex (Gal k) ≠ 0 := by
        intro h0; rw [← hmul, h0, mul_zero] at hn0; exact hn0 rfl
      have : 0 < (Gal E).relIndex (Gal k) := Nat.pos_of_ne_zero hm0
      nlinarith
    refine Relation.ReflTransGen.tail (ih _ hlt k E (finiteDimensional_of_le_field hK hEK) hkE
      (fun a ha b hb => (gal_le_iff E K).2 hEK (hc a ha b hb)) rfl) ⟨hEK, ?_, hpr⟩
    exact (stable_iff _ _).2 fun s hs => norm_K hc hkK ((gal_le_iff k E).2 hkE hs)

theorem tower' (k K : Fld) (hK : IsFiniteOverRat K) (hkK : k ≤ K) (hc : ∀ a ∈ Gal k, ∀ b ∈ Gal k, a * b * a⁻¹ * b⁻¹ ∈ Gal K) :
    Relation.ReflTransGen IsPrimeGaloisStep k K := tower _ k K hK hkK hc rfl
end QuadraticExtensionGalois
end RegularReciprocity
end
end
section
open DworkFamily.St
noncomputable section
namespace RegularReciprocity
namespace QuadraticExtensionGalois
open St

theorem gal_adjoin {S : Set Qb} {g : AbsGaloisRat} (h : ∀ s ∈ S, g s = s) : g ∈ Gal (IntermediateField.adjoin ℚ S) := by
  have : IntermediateField.adjoin ℚ S ≤ IntermediateField.fixedField (Subgroup.zpowers g) := by
    rw [IntermediateField.adjoin_le_iff]
    intro s hs
    rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
    intro f hf
    exact (Subgroup.zpowers_le_of_mem (H := MulAction.stabilizer AbsGaloisRat s) (h s hs)) hf
  exact (IntermediateField.le_iff_le _ _).1 this (Subgroup.mem_zpowers g)

theorem chi_mul (q : ℕ) [Fact q.Prime] (a b : AbsGaloisRat) :
    cyclotomicCharacter Qb q (a * b).toRingEquiv = cyclotomicCharacter Qb q a.toRingEquiv * cyclotomicCharacter Qb q b.toRingEquiv := by
  rw [← map_mul]; rfl

theorem eps_mul' (q : ℕ) [Fact q.Prime] (a b : AbsGaloisRat) : eps q (a * b) = eps q a * eps q b := by
  unfold eps
  rw [chi_mul, Units.val_mul, PadicInt.coe_mul, map_mul]

theorem eps_ne (q : ℕ) [Fact q.Prime] (a : AbsGaloisRat) : eps q a ≠ 0 := by
  unfold eps
  rw [map_ne_zero, ne_eq, PadicInt.coe_eq_zero]
  exact Units.ne_zero _

theorem chi_one_of (q : ℕ) [Fact q.Prime] {g : AbsGaloisRat} (h : eps q g = 1) :
    ((cyclotomicCharacter Qb q g.toRingEquiv : ℤ_[q]ˣ) : ℤ_[q]) = 1 := by
  unfold eps at h
  rw [← map_one (algebraMap ℚ_[q] (Ql q))] at h
  have h2 := (algebraMap ℚ_[q] (Ql q)).injective h
  exact Subtype.ext h2

theorem fix_pow (q : ℕ) [Fact q.Prime] {g : AbsGaloisRat} (h : eps q g = 1) {n : ℕ} (hn : 0 < n) {t : Qb}
    (ht : t ^ q ^ n = 1) : g t = t := by
  have e := cyclotomicCharacter.spec q (n := n) g.toRingEquiv t ht
  rw [chi_one_of q h, map_one] at e
  haveI : Fact (1 < q ^ n) := ⟨Nat.one_lt_pow hn.ne' (Fact.out : q.Prime).one_lt⟩
  rw [ZMod.val_one, pow_one] at e
  exact e

theorem eps_cont (q : ℕ) [Fact q.Prime] : Continuous (eps q) := by
  have h := cyclotomicCharacter.continuous q ℚ Qb
  have h0 : Continuous (fun x : ℤ_[q] => (x : ℚ_[q])) := continuous_subtype_val
  have h1 : Continuous fun u : ℤ_[q]ˣ => ((u : ℤ_[q]) : ℚ_[q]) := h0.comp Units.continuous_val
  exact (continuous_algebraMap ℚ_[q] (Ql q)).comp (h1.comp h)
end QuadraticExtensionGalois
end RegularReciprocity
end
end
section
open DworkFamily.St NumberField
noncomputable section
namespace RegularReciprocity
namespace QuadraticExtensionGalois
open St

theorem ker_cyc (q : ℕ) [Fact q.Prime] {g : AbsGaloisRat} (h : eps q g = 1) : g ∈ Gal (cyc (2 * q)) := by
  apply gal_adjoin
  intro z hz
  change z ^ (2 * q) = 1 at hz
  by_cases q2 : q = 2
  · subst q2
    exact fix_pow 2 h (n := 2) (by norm_num) (by rw [← hz]; norm_num)
  · have hodd : Odd q := (Fact.out : q.Prime).odd_of_ne_two q2
    have hsq : z ^ q * z ^ q = 1 := by rw [← pow_add, ← two_mul, hz]
    rcases mul_self_eq_one_iff.1 hsq with e | e
    · exact fix_pow q h (n := 1) one_pos (by rw [pow_one, e])
    · have hw : (-z) ^ q ^ 1 = 1 := by rw [pow_one, hodd.neg_pow, e, neg_neg]
      have := fix_pow q h one_pos hw
      rw [map_neg, neg_inj] at this
      exact this

theorem niceC_cyclotomic_two_mul (q : ℕ) [Fact q.Prime] : IsCMNumberField₂ (cyc (2 * q)) := by
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  haveI : NeZero (2 * q) := ⟨by omega⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb (2 * q)
  have e : cyc (2 * q) = IntermediateField.adjoin ℚ {ζ} := by
    apply le_antisymm
    · rw [cyc, IntermediateField.adjoin_le_iff]
      intro z hz
      obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
      exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζ) i
    · rw [IntermediateField.adjoin_simple_le_iff]
      exact IntermediateField.subset_adjoin _ _ hζ.pow_eq_one
  rw [e]
  haveI : IsCyclotomicExtension {2 * q} ℚ (IntermediateField.adjoin ℚ {ζ}) :=
    hζ.intermediateField_adjoin_isCyclotomicExtension ℚ
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ}) :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  haveI : NumberField (IntermediateField.adjoin ℚ {ζ}) := ⟨⟩
  exact ⟨inferInstance, IsCyclotomicExtension.Rat.isCMField _ (S := {2 * q}) ⟨2 * q, rfl, by omega⟩⟩

theorem fAb : FAb := by
  refine ⟨tower', fun q _ => ⟨niceC_cyclotomic_two_mul q, fun z hz => IntermediateField.subset_adjoin _ _ hz,
    fun g h => ker_cyc q h, fun a b => ⟨eps_mul' q a b, eps_ne q a⟩, eps_cont q, fun k hk h => ?_⟩⟩
  refine (nice_iff hk).2 fun c c' hc hc' => h _ ?_
  rw [eps_mul', eps_cc q hc, eps_cc q hc']
  norm_num
end QuadraticExtensionGalois
end RegularReciprocity
end
end
section
open scoped Classical
noncomputable section
namespace RegularReciprocity.PowerSumMultiset

def fs (s : Multiset ℂ) : AddMonoidAlgebra ℤ ℂ := (s.map fun a => AddMonoidAlgebra.single a (1 : ℤ)).sum

lemma fs_add (s t : Multiset ℂ) : fs (s + t) = fs s + fs t := by simp [fs]

lemma fs_coeff (s : Multiset ℂ) (a : ℂ) : (fs s).coeff a = s.count a := by
  induction s using Multiset.induction_on with
  | empty => simp [fs]
  | cons b s ih =>
    rw [show b ::ₘ s = {b} + s from rfl, fs_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih, Multiset.count_add]
    simp only [fs, Multiset.map_singleton, Multiset.sum_singleton, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      Multiset.count_singleton]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, Ne.symm hab]

lemma fs_map (b : ℂ) (t : Multiset ℂ) : fs (t.map (b + ·)) = AddMonoidAlgebra.single b 1 * fs t := by
  induction t using Multiset.induction_on with
  | empty => simp [fs]
  | cons c t ih =>
    rw [Multiset.map_cons, show (b + c) ::ₘ t.map (b + ·) = {b + c} + t.map (b + ·) from rfl,
      show c ::ₘ t = {c} + t from rfl, fs_add, fs_add, ih, mul_add]
    simp [fs, AddMonoidAlgebra.single_mul_single]

lemma fs_sumM (s t : Multiset ℂ) : fs (pairwiseSums s t) = fs s * fs t := by
  induction s using Multiset.induction_on with
  | empty => simp [fs, pairwiseSums]
  | cons b s ih =>
    have e : pairwiseSums (b ::ₘ s) t = t.map (b + ·) + pairwiseSums s t := by simp [pairwiseSums]
    rw [e, fs_add, ih, fs_map, show b ::ₘ s = {b} + s from rfl, fs_add, add_mul]
    simp [fs]

theorem cancel (s s' t : Multiset ℂ) (ht : t ≠ 0) (h : pairwiseSums s t = pairwiseSums s' t) : s = s' := by
  have h1 : fs s * fs t = fs s' * fs t := by rw [← fs_sumM, ← fs_sumM, h]
  have h2 : fs t ≠ 0 := by
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero ht
    intro e
    have := fs_coeff t a
    rw [e] at this; simp at this
    exact (Multiset.count_pos.2 ha).ne' (by exact_mod_cast this.symm)
  have h3 : fs s = fs s' := sub_eq_zero.1 ((mul_eq_zero.1 (by rw [sub_mul, h1, sub_self])).resolve_right h2)
  ext a
  have := congrArg (fun f : AddMonoidAlgebra ℤ ℂ => f.coeff a) h3
  simp only [fs_coeff] at this
  exact_mod_cast this

end RegularReciprocity.PowerSumMultiset
end
end
section
open scoped NumberField Classical
open NumberField DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace RegularReciprocity
namespace DeterminantSign
open St

theorem det_cont {p : ℕ} [Fact p.Prime] {F : Fld} {ρ : Rep p 2} (h : IsRep F ρ) :
    ContinuousOn (fun g => (ρ g).val.det) (Gal F) :=
  continuous_id.matrix_det.comp_continuousOn h.2

theorem det_c (B : Basic) {p : ℕ} [Fact p.Prime] {F : Fld} (hF : IsFiniteOverRat F) (hR : IsTotallyRealNumberField F) {ρ : Rep p 2} (hρ : IsRep F ρ)
    (u : AbsGaloisRat → Ql p) (hu : ContinuousOn u (Gal F))
    (hf : AEv fun P => ∀ f, IsFrob F P f → (ρ f⁻¹).val.det = u f⁻¹) {c : AbsGaloisRat} (hc : IsComplexConjugationElement c) (huc : u c = -1) :
    (ρ c).val.det = -1 :=
  (B.dense p F (fun g => (ρ g).val.det) u hF (det_cont hρ) hu hf c (QuadraticExtensionGalois.gal_of_real hR hc)).trans huc

def AutDet : Prop := ∀ (k : Kind) (p : ℕ) [Fact p.Prime] (F : Fld) [NumberField F] (ι : Ql p ≃+* ℂ)
  (μ : (Qb →+* Ql p) → Multiset ℤ) (ρ : Rep p 2) (φ : RamanujanSelberg.G F 2 → ℂ) (e : ℤ), IsTotallyReal F → RegGeom k F μ ρ →
  RamanujanSelberg.IsCuspForm φ → Wt ι φ e μ → AttachedAlmostEverywhere ι φ e ρ → ∃ u : AbsGaloisRat → Ql p, ContinuousOn u (Gal F) ∧
    (AEv fun P => ∀ f, IsFrob F P f → (ρ f⁻¹).val.det = u f⁻¹) ∧ ∀ c, IsComplexConjugationElement c → u c = -1

theorem twoOf_of (B : Basic) (io : ∀ (l : ℕ) [Fact l.Prime], Nonempty (Ql l ≃+* ℂ)) (hA : AutDet) :
    ∀ k, St.FontaineMazurIrreducible k → St.OddTwo k := by
  intro k hL p _ F _ μ ρ hT hG hI c hc
  obtain ⟨ι⟩ := io p
  obtain ⟨φ, e, h1, h2, h3⟩ := hL p 2 F ι μ ρ (Or.inl hT) two_pos hG hI
  obtain ⟨u, hu, hf, hcu⟩ := hA k p F ι μ ρ φ e hT hG h1 h2 h3
  exact det_c B inferInstance ⟨inferInstance, hT⟩ hG.rep u hu hf hc (hcu c hc)

end DeterminantSign
end RegularReciprocity
end
end
section
open scoped NumberField Matrix
open DworkFamily.St
noncomputable section
namespace RegularReciprocity.PolarisationSign
open RegularReciprocity.St

theorem range_le (f f' : Qb →ₐ[ℚ] ℂ) : f'.fieldRange ≤ f.fieldRange := by
  have h0 : Normal ℚ Qb := IsAlgClosure.normal ℚ Qb
  have hN : Normal ℚ f.fieldRange := Normal.of_algEquiv (h := h0) (AlgHom.equivFieldRange f)
  have h := @AlgHom.fieldRange_of_normal ℚ ℂ _ _ _ f.fieldRange hN (f'.comp (AlgHom.equivFieldRange f).symm.toAlgHom)
  rintro x ⟨z, rfl⟩
  rw [← h]
  exact ⟨AlgHom.equivFieldRange f z, by simp⟩

theorem exists_sigma (φ φ' : Qb →+* ℂ) : ∃ σ : AbsGaloisRat, ∀ z, φ (σ z) = φ' z := by
  let f := φ.toRatAlgHom
  let f' := φ'.toRatAlgHom
  let s : Qb →ₐ[ℚ] Qb := (AlgHom.equivFieldRange f).symm.toAlgHom.comp
    ((IntermediateField.inclusion (range_le f f')).comp (AlgHom.equivFieldRange f').toAlgHom)
  have hs : ∀ z, f (s z) = f' z := by
    intro z
    have h3 : ∀ y, f ((AlgHom.equivFieldRange f).symm y) = (y : ℂ) := fun y => by
      conv_rhs => rw [← AlgEquiv.apply_symm_apply (AlgHom.equivFieldRange f) y]
      rfl
    exact (h3 _).trans rfl
  exact ⟨AlgEquiv.ofBijective s (Algebra.IsAlgebraic.algHom_bijective s), fun z => hs z⟩

theorem cc_sq' {c : AbsGaloisRat} (hc : IsComplexConjugationElement c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  ext z
  exact φ.injective (by simp [AlgEquiv.mul_apply, hφ])

theorem cc_conj' {c c' : AbsGaloisRat} (hc : IsComplexConjugationElement c) (hc' : IsComplexConjugationElement c') : ∃ σ : AbsGaloisRat, c' = σ⁻¹ * c * σ := by
  obtain ⟨φ, hφ⟩ := hc
  obtain ⟨φ', hφ'⟩ := hc'
  obtain ⟨σ, hσ⟩ := exists_sigma φ φ'
  refine ⟨σ, ?_⟩
  have key : ∀ z, σ (c' z) = c (σ z) := fun z => φ.injective (by rw [hσ, hφ', hφ, hσ])
  ext z
  simp only [AlgEquiv.mul_apply]
  rw [← key]
  exact (AlgEquiv.symm_apply_apply σ (c' z)).symm

variable {p n : ℕ} [Fact p.Prime]

theorem smul_cancel {X : GL (Fin n) (Ql p)} (hn : 0 < n) {a b : Ql p} (h : a • X.val = b • X.val) : a = b := by
  have h2 := congrArg (· * (X⁻¹ : GL (Fin n) (Ql p)).val) h
  simp only [Matrix.smul_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one] at h2
  simpa using congrFun (congrFun h2 ⟨0, hn⟩) ⟨0, hn⟩

theorem rho_one {F : Fld} {ρ : Rep p n} (hr : IsRep F ρ) : ρ 1 = 1 := by
  have h := hr.1 1 (one_mem _) 1 (one_mem _)
  rw [mul_one] at h
  exact (mul_eq_left.mp h.symm)

theorem chi_one {F : Fld} {ρ : Rep p n} {χ : AbsGaloisRat → Ql p} {c : AbsGaloisRat} (hn : 0 < n) (hr : IsRep F ρ) (hcc : c * c = 1)
    (X : GL (Fin n) (Ql p))
    (hX : ∀ g ∈ Gal F, (ρ g).valᵀ * X.val * (ρ (c * g * c)).val = χ g • X.val) : χ 1 = 1 := by
  have h := hX 1 (one_mem _)
  rw [mul_one, hcc, rho_one hr] at h
  simp only [Units.val_one, Matrix.transpose_one, one_mul, mul_one] at h
  exact smul_cancel (X := X) hn (by rw [← h, one_smul])

theorem chi_mul {F : Fld} {ρ : Rep p n} {χ : AbsGaloisRat → Ql p} {c : AbsGaloisRat} (hn : 0 < n) (hr : IsRep F ρ) (hcc : c * c = 1)
    (hN : ∀ g ∈ Gal F, c * g * c ∈ Gal F) (X : GL (Fin n) (Ql p))
    (hX : ∀ g ∈ Gal F, (ρ g).valᵀ * X.val * (ρ (c * g * c)).val = χ g • X.val) :
    ∀ g ∈ Gal F, ∀ h ∈ Gal F, χ (g * h) = χ g * χ h := by
  intro g hg h hh
  apply smul_cancel (X := X) hn
  have e1 : c * (g * h) * c = (c * g * c) * (c * h * c) := by
    have : (c * g * c) * (c * h * c) = c * g * (c * c) * h * c := by group
    rw [this, hcc, mul_one, mul_assoc c g h]
  rw [← hX _ (mul_mem hg hh), e1, hr.1 _ hg _ hh, hr.1 _ (hN _ hg) _ (hN _ hh), mul_smul, ← hX _ hh,
    ← Matrix.smul_mul, ← Matrix.mul_smul, ← hX _ hg]
  simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc]

end RegularReciprocity.PolarisationSign
end
end
section
open scoped NumberField Matrix
open DworkFamily.St NumberField
noncomputable section
namespace RegularReciprocity.PolarisationSign
open RegularReciprocity.St

variable {p n : ℕ} [Fact p.Prime]

theorem chi_cc {F : Fld} {ρ : Rep p n} {χ : AbsGaloisRat → Ql p} (hn : 0 < n) (hr : IsRep F ρ)
    (hN : ∀ c, IsComplexConjugationElement c → ∀ g ∈ Gal F, c * g * c ∈ Gal F)
    (hI : ∀ c, IsComplexConjugationElement c → ∀ σ : AbsGaloisRat, σ ∈ Gal F ∨ c * σ ∈ Gal F)
    (hP : ∀ c, IsComplexConjugationElement c → (∀ g ∈ Gal F, χ (c * g * c) = χ g) ∧ ∃ X : GL (Fin n) (Ql p),
      ∀ g ∈ Gal F, (ρ g).valᵀ * X.val * (ρ (c * g * c)).val = χ g • X.val) :
    ∀ c, IsComplexConjugationElement c → ∀ c', IsComplexConjugationElement c' → χ (c * c') = 1 := by
  intro c hc c' hc'
  obtain ⟨hcs, X, hX⟩ := hP c hc
  have hcc := cc_sq' hc
  have hm := chi_mul hn hr hcc (hN c hc) X hX
  have h1 := chi_one hn hr hcc X hX
  have key : ∀ τ ∈ Gal F, χ (c * (τ⁻¹ * c * τ)) = 1 := by
    intro τ hτ
    have hτ' : τ⁻¹ ∈ Gal F := inv_mem hτ
    have e : c * (τ⁻¹ * c * τ) = (c * τ⁻¹ * c) * τ := by group
    rw [e, hm _ (hN c hc _ hτ') _ hτ, hcs _ hτ', ← hm _ hτ' _ hτ, inv_mul_cancel, h1]
  obtain ⟨σ, rfl⟩ := cc_conj' hc hc'
  rcases hI c hc σ with h | h
  · exact key σ h
  · have e : σ⁻¹ * c * σ = (c * σ)⁻¹ * c * (c * σ) := by group
    rw [e]
    exact key _ h

theorem two_J (M : Matrix (Fin 2) (Fin 2) (Ql p)) :
    Mᵀ * (!![0, 1; -1, 0] * M) = M.det • !![0, 1; -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.det_fin_two] <;> simp <;> ring

theorem two_case {F : Fld} {ρ : Rep p 2} (hr : IsRep F ρ) (hR : ∀ c, IsComplexConjugationElement c → c ∈ Gal F)
    (hdet : ∀ c, IsComplexConjugationElement c → (ρ c).val.det = -1) : Pol F ρ := by
  refine ⟨fun g => (ρ g).val.det, fun c hc => ?_⟩
  have hcF := hR c hc
  have hcc := cc_sq' hc
  have hsq : (ρ c).val * (ρ c).val = 1 := by
    rw [← Units.val_mul, ← hr.1 _ hcF _ hcF, hcc, rho_one hr, Units.val_one]
  let J : GL (Fin 2) (Ql p) := ⟨!![0, 1; -1, 0], !![0, -1; 1, 0], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
  refine ⟨J * ρ c, ?_, fun g hg => ?_⟩
  · have hd := hdet c hc
    have e := congrFun (congrFun hsq 0) 0
    have e' := congrFun (congrFun hsq 1) 1
    have e01 := congrFun (congrFun hsq 0) 1
    rw [Matrix.det_fin_two] at hd
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at e e'
    have htr : (ρ c).val 0 0 + (ρ c).val 1 1 = 0 := by
      have : ((ρ c).val 0 0 + (ρ c).val 1 1) ^ 2 = 0 := by linear_combination e + e' + 2 * hd
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [J, Units.val_mul, Units.val_mk, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;> simp <;>
      (first | ring1 | linear_combination htr | linear_combination -htr)
  · have hcg : (ρ (c * g * c)).val = (ρ c).val * (ρ g).val * (ρ c).val := by
      rw [hr.1 _ (mul_mem hcF hg) _ hcF, hr.1 _ hcF _ hg, Units.val_mul, Units.val_mul]
    rw [hcg, Units.val_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (ρ c).val (ρ c).val, hsq, Matrix.one_mul, ← Matrix.mul_assoc J.val,
      ← Matrix.mul_assoc, two_J, Matrix.smul_mul]

end RegularReciprocity.PolarisationSign
end
end
section
open scoped NumberField Matrix
open DworkFamily.St NumberField
noncomputable section
namespace RegularReciprocity.PolarisationSign
open RegularReciprocity.St

variable {p n : ℕ} [Fact p.Prime]

theorem gal_bot (σ : AbsGaloisRat) : σ ∈ Gal (⊥ : Fld) := by
  show σ ∈ (⊥ : Fld).fixingSubgroup
  rw [IntermediateField.fixingSubgroup_bot]
  trivial

theorem conj_mem (B : Basic) {F : Fld} [NumberField F] (hF : IsTotallyRealOrCM F) :
    ∀ c, IsComplexConjugationElement c → ∀ g ∈ Gal F, c * g * c ∈ Gal F := by
  intro c hc g hg
  obtain ⟨_, hcc, _, _, hall⟩ := B.cm
  have hN := (hall F inferInstance).1.mp ⟨inferInstance, hF⟩
  have h1 := hN c (g * c * g⁻¹) hc ((hcc c hc).2 g)
  have e : c * g * c = c * (g * c * g⁻¹) * g := by group
  rw [e]
  exact mul_mem h1 hg

theorem index_two (B : Basic) {F : Fld} [NumberField F] (hC : IsCMField F) (h2 : Module.finrank ℚ F = 2) :
    ∀ c, IsComplexConjugationElement c → ∀ σ : AbsGaloisRat, σ ∈ Gal F ∨ c * σ ∈ Gal F := by
  intro c hc σ
  obtain ⟨_, _, _, _, hall⟩ := B.cm
  obtain ⟨_, _, hNC, hsub⟩ := hall F inferInstance
  have hNF : Nice F := ⟨inferInstance, Or.inr hC⟩
  obtain ⟨⟨k₀, ⟨hNF0, hTR0⟩, hle, hG⟩, hcl⟩ := hsub hNF
  have hcF : c ∉ Gal F := (hNC.mp ⟨inferInstance, hC⟩).2 c hc
  have hc0 : c ∈ Gal k₀ := ((hall k₀ inferInstance).2.1.mp ⟨hNF0, hTR0⟩) c hc
  have hne : k₀ ≠ F := fun h => hcF (h ▸ hc0)
  have hle2 : Module.finrank ℚ k₀ ≤ 2 := h2 ▸ IntermediateField.finrank_le_of_le_right hle
  have hne2 : Module.finrank ℚ k₀ ≠ 2 := fun h =>
    hne (IntermediateField.eq_of_le_of_finrank_le hle (by rw [h2, h]))
  have hpos : 0 < Module.finrank ℚ k₀ := Module.finrank_pos
  have hbot : k₀ = ⊥ := IntermediateField.finrank_eq_one_iff.mp (by omega)
  have hmem : σ ∈ GalP F := by
    rw [← hG, hbot]
    exact gal_bot σ
  exact (hcl c hc).2 σ hmem

theorem via_sign {k : Kind} (s : OddSign k) {F : Fld} [NumberField F] {μ : (Qb →+* Ql p) → Multiset ℤ} {ρ : Rep p n}
    (hF : IsTotallyRealOrCM F) (hg : RegGeom k F μ ρ) (hi : Irr F ρ) (hpa : PolAny F ρ)
    (hN : ∀ c, IsComplexConjugationElement c → ∀ g ∈ Gal F, c * g * c ∈ Gal F)
    (hI : ∀ c, IsComplexConjugationElement c → ∀ σ : AbsGaloisRat, σ ∈ Gal F ∨ c * σ ∈ Gal F) : Pol F ρ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨fun _ => 1, fun c _ => ⟨1, Subsingleton.elim _ _, fun g _ => Subsingleton.elim _ _⟩⟩
  obtain ⟨χ, hχ⟩ := hpa
  refine ⟨χ, fun c hc => ?_⟩
  obtain ⟨_, X, hX⟩ := hχ c hc
  exact ⟨X, s p n F μ ρ χ hF hg hi (fun c hc => ⟨(hχ c hc).1, chi_cc hn hg.rep hN hI hχ c hc⟩) c hc X hX, hX⟩

theorem odd_cases (B : Basic) (k : Kind) (s : OddSign k) (t : OddTwo k) (p n : ℕ) [Fact p.Prime] (F : Fld)
    [NumberField F] (μ : (Qb →+* Ql p) → Multiset ℤ) (ρ : Rep p n) (hF : IsTotallyRealOrCM F) (hg : RegGeom k F μ ρ)
    (hi : Irr F ρ) (hpa : PolAny F ρ)
    (hc : Odd n ∨ (n = 2 ∧ IsTotallyReal F) ∨ Module.finrank ℚ F = 1 ∨ (IsCMField F ∧ Module.finrank ℚ F = 2)) :
    Pol F ρ := by
  rcases hc with ho | ⟨rfl, hTR⟩ | h1 | ⟨hC, h2⟩
  · exact (B.pol p n F ρ ⟨inferInstance, hF⟩ ho.pos hg.rep hi).2.1 ho hpa
  · obtain ⟨_, _, _, _, hall⟩ := B.cm
    exact two_case hg.rep ((hall F inferInstance).2.1.mp ⟨inferInstance, hTR⟩)
      (fun c hc => t p F μ ρ hTR hg hi c hc)
  · have hb : F = ⊥ := IntermediateField.finrank_eq_one_iff.mp h1
    exact via_sign s hF hg hi hpa (fun c _ g _ => hb ▸ gal_bot _) (fun c _ σ => Or.inl (hb ▸ gal_bot σ))
  · exact via_sign s hF hg hi hpa (conj_mem B hF) (index_two B hC h2)

end RegularReciprocity.PolarisationSign
end
end
section
open scoped Matrix
open DworkFamily.St
noncomputable section
namespace RegularReciprocity.PolarisationSign
open RegularReciprocity.St

variable {p n : ℕ} [Fact p.Prime]

theorem comm_pair {ρ : Rep p n} {a : Ql p} {g h : AbsGaloisRat} (X X' : GL (Fin n) (Ql p))
    (e1 : (ρ g).valᵀ * X.val * (ρ h).val = a • X.val) (e2 : (ρ g).valᵀ * X'.val * (ρ h).val = a • X'.val) :
    (ρ h).val * ((X⁻¹ : GL (Fin n) (Ql p)).val * X'.val) = ((X⁻¹ : GL (Fin n) (Ql p)).val * X'.val) * (ρ h).val := by
  set Q := ((ρ g).val)ᵀ
  set Qi := (((ρ g)⁻¹ : GL (Fin n) (Ql p)).val)ᵀ
  have hQ : Qi * Q = 1 := by
    simp only [Qi, Q, ← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one]
  have hXi : X.val * (X⁻¹ : GL (Fin n) (Ql p)).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hiX : (X⁻¹ : GL (Fin n) (Ql p)).val * X.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have f1 : X.val * (ρ h).val = a • (Qi * X.val) := by
    rw [← Matrix.mul_smul, ← e1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
  have f2 : X'.val * (ρ h).val = a • (Qi * X'.val) := by
    rw [← Matrix.mul_smul, ← e2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
  have f3 : (ρ h).val * (X⁻¹ : GL (Fin n) (Ql p)).val = a • ((X⁻¹ : GL (Fin n) (Ql p)).val * Qi) := by
    calc (ρ h).val * (X⁻¹ : GL (Fin n) (Ql p)).val
        = (X⁻¹ : GL (Fin n) (Ql p)).val * (X.val * (ρ h).val) * (X⁻¹ : GL (Fin n) (Ql p)).val := by
          rw [← Matrix.mul_assoc, hiX, Matrix.one_mul]
      _ = a • ((X⁻¹ : GL (Fin n) (Ql p)).val * Qi) := by
          rw [f1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc, hXi, Matrix.mul_one]
  rw [← Matrix.mul_assoc, f3, Matrix.mul_assoc, f2, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]

theorem sym_of_pair {F1 : Fld} {ρ : Rep p n} {χ : AbsGaloisRat → Ql p} {c : AbsGaloisRat} (hn : 0 < n) (hi : Irr F1 ρ)
    (hc : ∀ g ∈ Gal F1, c * g * c ∈ Gal F1) (hcc : c * c = 1) (X X' : GL (Fin n) (Ql p))
    (hX : ∀ g ∈ Gal F1, (ρ g).valᵀ * X.val * (ρ (c * g * c)).val = χ g • X.val)
    (hX' : ∀ g ∈ Gal F1, (ρ g).valᵀ * X'.val * (ρ (c * g * c)).val = χ g • X'.val)
    (hs : X'.valᵀ = X'.val) : X.valᵀ = X.val := by
  have hcomm : ∀ h ∈ Gal F1, (ρ h).val * ((X⁻¹ : GL (Fin n) (Ql p)).val * X'.val) =
      ((X⁻¹ : GL (Fin n) (Ql p)).val * X'.val) * (ρ h).val := by
    intro h hh
    have hg := hc h hh
    have e : c * (c * h * c) * c = h := by
      have : c * (c * h * c) * c = (c * c) * h * (c * c) := by group
      rw [this, hcc, one_mul, mul_one]
    have e1 := hX _ hg
    have e2 := hX' _ hg
    rw [e] at e1 e2
    exact comm_pair X X' e1 e2
  obtain ⟨t, ht⟩ := SchurPolarization.schur hn hi _ hcomm
  have hX't : X'.val = t • X.val := by
    have : X.val * ((X⁻¹ : GL (Fin n) (Ql p)).val * X'.val) = X'.val := by
      rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
    rw [← this, ht, Matrix.mul_smul, Matrix.mul_one]
  have ht0 : t ≠ 0 := by
    rintro rfl
    have h1 : X'.val * (X'⁻¹ : GL (Fin n) (Ql p)).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hX't, zero_smul, Matrix.zero_mul] at h1
    have := congrFun (congrFun h1 ⟨0, hn⟩) ⟨0, hn⟩
    simp at this
  rw [hX't, Matrix.transpose_smul] at hs
  exact smul_right_injective _ ht0 hs

end RegularReciprocity.PolarisationSign
end
end
