import Gln.Reciprocity.LocalLanglands.CharacterFamily.Evaluation

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise Topology
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace LocalLanglandsTheory
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory BaseChangeAndInduction LocalLanglandsCorrespondence SymmetricPowerDeduction.Loc
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob satI SphI twI dualI cf oneI)
namespace CharacterFamily

variable {k : Fld} [NumberField k]
theorem sat_ne (b : St_bridge) (I : AutomorphicTensorProduct.In) {A : Isob k} {v : AutomorphicTensorProduct.Pl k} (s : SphI A v) : 0 ∉ satI A v := fun h => by
  obtain ⟨ρ, m, hα⟩ := Multiset.mem_bind.1 h
  obtain ⟨-, -, -, -, -, -, -, -, -, hs, -, -, -⟩ := I.glob k ρ.rk ρ.f v ρ.2
  obtain ⟨-, Z, hZ, -⟩ := hs (s ρ m)
  rw [hZ] at hα
  obtain ⟨z, -, e⟩ := Multiset.mem_map.1 hα
  obtain ⟨-, e1, e2⟩ := (b k).1 v
  have q0 : ((SymplecticTransfer.qv v : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  exact q0 ((Complex.cpow_eq_zero_iff _ _).1 e).1

variable {D : Datum} (B : Base D) {A A' Z : Isob k} {n n' m : ℕ} {ρ : D.Z → Mat n} {ρ' : D.Z → Mat n'} {r : D.Z → Mat m}
theorem isChar (h : D.IsRep (inc k) ρ) : D.IsChar (inc k) n fun g => (ρ g).trace := ⟨ρ, h, fun _ _ => rfl⟩
include B
theorem th_off (i) (h : IsAttachedParameter A D ρ) {σ} (s : σ ∉ ((fam D B.weil).pt k i).W) : (fam D B.weil).Θ k A i σ = 0 := (ev_theta B i h).1 σ s
theorem th_on (i) (h : IsAttachedParameter A D ρ) {σ} (s : σ ∈ ((fam D B.weil).pt k i).W) :
    LaurentEvaluation (rt ((fam D B.weil).pt k i) σ) (fun c => (ρ (D.loc i.1 i.2 σ c)).trace) ((fam D B.weil).Θ k A i σ) := (ev_iff.1 (ev_theta B i h)).2 σ s
theorem theta_eq_thW (i) (h : IsAttachedParameter A D ρ) {M} (hM : IsWt ((fam D B.weil).pt k i) (fun σ c => (ρ (D.loc i.1 i.2 σ c)).trace) M) :
    (fam D B.weil).Θ k A i = thW _ M := ev_uniq B.circle (ev_theta B i h) (ev_thW_of_isWt hM)
theorem loc_inv {p x} (hP : (D.prime p x).IsMaximal) {σ : GQ} (s : σ ∈ (PolarisedDeformation.pt k _ hP).W) (c) : D.loc p x σ⁻¹ c⁻¹ = (D.loc p x σ c)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← B.weil.mul p x _ _ _ _ (inW B hP (inv_mem s)) (inW B hP s), inv_mul_cancel, inv_mul_cancel, B.weil.one]

theorem ic_theta (i) (u : AutomorphicTensorProduct.Unit A) : IC ((fam D B.weil).pt k i) (AutomorphicTensorProduct.rank A) ((fam D B.weil).Θ k A i) := by
  obtain ⟨ρ, h⟩ := (B.lawsA k).par A u
  obtain ⟨M, hM, ic⟩ := B.wt B.circle B.bridge D B.weil k _ ρ i.1 i.2 (B.weil.max i.1 i.2).1 h.2.1
  rw [theta_eq_thW B i h hM]; exact ic
theorem l_add (i) (u : AutomorphicTensorProduct.Unit A) (u' : AutomorphicTensorProduct.Unit A') : (fam D B.weil).Θ k (A + A') i = (fam D B.weil).Θ k A i + (fam D B.weil).Θ k A' i := by
  obtain ⟨ρ, h⟩ := (B.lawsA k).par A u
  obtain ⟨ρ', h'⟩ := (B.lawsA k).par A' u'
  obtain ⟨r, hr, e⟩ := (B.reps k).add _ _ _ _ (isChar h.2.1) (isChar h'.2.1)
  have a := (B.lawsA k).add _ _ _ ρ ρ' r A A' h h' hr e
  funext σ
  rw [Pi.add_apply]
  by_cases s : σ ∈ ((fam D B.weil).pt k i).W
  · exact (th_on B i a s).uniq B.circle (((th_on B i h s).add (th_on B i h' s)).congr fun c => e _ (loc_mem_of_mem_weilGroup B _ s c))
  · rw [th_off B i a s, th_off B i h s, th_off B i h' s, add_zero]
theorem exists_wTen_and_theta_eq_mul (u : AutomorphicTensorProduct.Unit A) (u' : AutomorphicTensorProduct.Unit A') : (∃ Z, AutomorphicTensorProduct.Unit Z ∧ AutomorphicTensorProduct.IsWeakTensorProduct₂ A A' Z) ∧
    ∀ Z i, AutomorphicTensorProduct.Unit Z → AutomorphicTensorProduct.IsWeakTensorProduct₂ A A' Z → (fam D B.weil).Θ k Z i = (fam D B.weil).Θ k A i * (fam D B.weil).Θ k A' i := by
  obtain ⟨ρ, h⟩ := (B.lawsA k).par A u
  obtain ⟨ρ', h'⟩ := (B.lawsA k).par A' u'
  obtain ⟨r, hr, e⟩ := (B.reps k).mul _ _ _ _ (isChar h.2.1) (isChar h'.2.1)
  have t := fun Z => (B.lawsA k).ten _ _ _ ρ ρ' r A A' Z h h' hr e
  refine ⟨?_, fun Z i uZ w => ?_⟩
  · obtain ⟨Z, hZ⟩ := (B.lawsA k).aut _ r hr
    exact ⟨Z, hZ.1, (t Z hZ.1).1 hZ⟩
  have a := (t Z uZ).2 w
  funext σ
  rw [Pi.mul_apply]
  by_cases s : σ ∈ ((fam D B.weil).pt k i).W
  · exact (th_on B i a s).uniq B.circle (((th_on B i h s).mul B.circle (rt_ne_zero₄ _ _) (th_on B i h' s)).congr fun c => e _ (loc_mem_of_mem_weilGroup B _ s c))
  · rw [th_off B i a s, th_off B i h s, zero_mul]
theorem l_dual (i) (u : AutomorphicTensorProduct.Unit A) : (fam D B.weil).Θ k (dualI A) i = dv ((fam D B.weil).Θ k A i) := by
  obtain ⟨ρ, h⟩ := (B.lawsA k).par A u
  obtain ⟨⟨r, hr, e⟩, e', -⟩ := (B.reps k).inv _ _ (isChar h.2.1)
  have a := (B.lawsA k).dual _ ρ r A h hr fun g hg => (e g hg).trans (e' g hg)
  funext σ
  show _ = (fam D B.weil).Θ k A i σ⁻¹
  by_cases s : σ ∈ ((fam D B.weil).pt k i).W
  · have j := (th_on B i h (inv_mem s)).inv B.circle
    rw [inv_rt_inv _ s] at j
    refine (th_on B i a s).uniq B.circle (j.congr fun c => (e _ (loc_mem_of_mem_weilGroup B _ s c)).trans ?_)
    exact congrArg (fun g => (ρ g).trace) (loc_inv B _ s c).symm
  · rw [th_off B i a s, th_off B i h fun q => s (inv_mem_iff.1 q)]
theorem l_eqn (u : AutomorphicTensorProduct.Unit A) : ∃ b μ T C η Λ, Eqn A b μ T C η Λ ∧ ∀ i (v : AutomorphicTensorProduct.Pl k) s, v = ((fam D B.weil).pt k i).v →
    m1 ((fam D B.weil).pt k i) ((fam D B.weil).Θ k A i * chQ ((fam D B.weil).pt k i) (nu _ s)) = segmentPointCount (RamanujanSelberg.q v) (b v) s := by
  obtain ⟨ρ, h⟩ := (B.lawsA k).par A u
  obtain ⟨b, μ, T, C, η, Λ, f, -, c, z⟩ := (B.laws k (inc k)).equation _ ρ h.2.1
  have F := fun v => B.factor B.repsAll B.circle B.seg B.bridge B.chars B.prerequisites₃ D B.weil k _ ρ v (b v) h.2.1 (f v)
  refine ⟨b, μ, T, C, η, Λ, ⟨c, fun e => ?_, fun v => (f v).1, fun v s =>
    (F v).1 _ (sat_ne B.bridge B.prerequisites₃.inn s) ((B.lawsA k).good _ ρ A h v s)⟩, fun i v s hv => ?_⟩
  · have := z 0 (by rw [e]; rfl)
    norm_num at this
  · obtain ⟨M, hM, -⟩ := B.wt B.circle B.bridge D B.weil k _ ρ i.1 i.2 (B.weil.max i.1 i.2).1 h.2.1
    rw [theta_eq_thW B i h hM]
    exact (F v).2 i.1 i.2 _ M hv hM s
theorem norm_sat (u : AutomorphicTensorProduct.Unit A) {v} (s : SphI A v) {a} (ha : a ∈ satI A v) : ‖a‖ = 1 := by
  obtain ⟨b, _, _, _, _, _, ⟨-, -, h1, h2⟩, -⟩ := l_eqn B u
  exact h1 v (a, 0) (by rw [h2 v s]; exact Multiset.mem_map_of_mem _ ha)
theorem l_sph (i) (u : AutomorphicTensorProduct.Unit A) (sp : SphI A ((fam D B.weil).pt k i).v) (σ) (s : σ ∈ ((fam D B.weil).pt k i).W) :
    (fam D B.weil).Θ k A i σ = ((satI A ((fam D B.weil).pt k i).v).map (· ^ (-deg k ((fam D B.weil).P i) σ))).sum := by
  obtain ⟨ρ, h⟩ := (B.lawsA k).par A u
  have U := (B.lawsA k).good _ ρ A h _ sp
  refine (th_on B i h s).uniq B.circle ((LaurentEvaluation.const _ _).congr fun c => ?_)
  have w := weil_of B (B.weil.max i.1 i.2).1 s
  have w' := weil_of B (B.weil.max i.1 i.2).1 (inv_mem s)
  have di : deg k (D.prime i.1 i.2) σ⁻¹ = -deg k (D.prime i.1 i.2) σ := deg_inv' _ s
  show _ = ((satI A ((fam D B.weil).pt k i).v).map (· ^ (-deg k (D.prime i.1 i.2) σ))).sum
  obtain ⟨d, e | e⟩ := Int.eq_nat_or_neg (deg k (D.prime i.1 i.2) σ)
  · rw [di, e] at w'
    have t := U i.1 i.2 σ⁻¹ d c⁻¹ w'
    rw [loc_inv B _ s c] at t
    have t' := (((B.reps k).inv _ _ (isChar h.2.1)).2.1 _ (loc_mem_of_mem_weilGroup B _ s c)).symm.trans t
    have t'' := congrArg conj t'
    rw [conj_conj, map_multiset_sum, Multiset.map_map] at t''
    rw [e]
    refine t''.trans (congrArg _ (Multiset.map_congr rfl fun a ha => ?_))
    show conj (a ^ d) = a ^ (-(d : ℤ))
    rw [map_pow, ← Complex.inv_eq_conj (norm_sat B u sp ha), _root_.zpow_neg, zpow_natCast, inv_pow]
  · rw [e] at w ⊢
    simp only [neg_neg, zpow_natCast]
    exact U i.1 i.2 σ d c w
end CharacterFamily
end LocalLanglandsTheory
