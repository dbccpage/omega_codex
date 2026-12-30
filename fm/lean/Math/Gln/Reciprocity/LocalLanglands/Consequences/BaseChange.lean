import Gln.Reciprocity.LocalLanglands.Induction.InducedRepresentation

set_option backward.isDefEq.respectTransparency false
open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace LocalLanglandsTheory.Tr
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (CF Isob)

variable {D : Datum} {k K : Fld} [NumberField k] [NumberField K]

theorem along_one (x : D.Z) : along (D.e.comp (D.gal x : Qb →+* Qb)) 1 K = D.emb (inc K) x := RingHom.ext fun _ => rfl

theorem along_mul (x y : D.Z) : along (D.e.comp (D.gal x : Qb →+* Qb)) (D.gal y) K = D.emb (inc K) (x * y) := by
  unfold Datum.emb
  rw [map_mul]
  exact RingHom.ext fun _ => rfl

theorem finiteParameterCharacter_of_not_isMaximal (A : Isob k) {P : Ideal (𝓞 Qb)} (hP : ¬ P.IsMaximal) (σ : GQ) (c : SU2) : finiteParameterCharacter A P σ c = 0 := dif_neg hP

theorem finiteParameterCharacter_eq_zero_of_notMem (A : Isob k) {P : Ideal (𝓞 Qb)} {σ : GQ} (hσ : σ ∉ WW k P) (c : SU2) : finiteParameterCharacter A P σ c = 0 := by
  by_cases hP : P.IsMaximal
  · unfold finiteParameterCharacter boundedParameterCharacter
    rw [dif_pos hP]
    refine Multiset.sum_eq_zero fun z hz => ?_
    obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hz
    obtain ⟨n, ρ, -, -, -, e⟩ := a.1.1.2
    exact mul_eq_zero_of_left ((congrFun e σ).trans (dif_neg hσ)) _
  · exact finiteParameterCharacter_of_not_isMaximal A hP σ c

theorem characterOnNontrivialCoset_of_not_isReal (A : Isob k) {τ : k →+* ℂ} (h : ¬ ComplexEmbedding.IsReal τ) (u : ℂˣ) : characterOnNontrivialCoset A τ u = 0 :=
  dif_neg fun h' => h (InfinitePlace.isReal_mk_iff.1 h')

theorem H_sub (B : Base D) (hk : k ≤ K) {g : D.Z} (hg : D.H (inc K) g) : D.H (inc k) g :=
  (((B.bridge k).2 D).1 g).2 (CharactersWithLocalConditions.Gal_anti hk ((((B.bridge K).2 D).1 g).1 hg))

theorem gal_iota (x : D.Z) (u : ℂˣ) : D.gal (x⁻¹ * D.ι u * x) = 1 := by
  rw [map_mul, map_mul, D.ι_gal, map_inv, mul_one, inv_mul_cancel]

theorem gal_j (x : D.Z) (u : ℂˣ) : D.gal (x⁻¹ * (D.j * D.ι u) * x) = D.gal (x⁻¹ * D.j * x) := by
  simp only [map_mul, D.ι_gal, mul_one]

theorem H_iota (B : Base D) (x : D.Z) (u : ℂˣ) : D.H (inc k) (x⁻¹ * D.ι u * x) := by
  rw [((B.bridge k).2 D).1, gal_iota]; exact one_mem _

theorem H_j (B : Base D) (x : D.Z) (u : ℂˣ) : D.H (inc k) (x⁻¹ * (D.j * D.ι u) * x) ↔ D.H (inc k) (x⁻¹ * D.j * x) := by
  rw [((B.bridge k).2 D).1, ((B.bridge k).2 D).1, gal_j]

theorem baseChange (B : Base D) (C : Correspondence D) : BaseChange := by
  intro k K _ _ hk A hA
  obtain ⟨ρ, hρ, cA⟩ := (C k).1 A hA
  have hρ' : D.IsRep (inc K) ρ := ⟨hρ.one, fun g h a b => hρ.mul g h (H_sub B hk a) (H_sub B hk b), fun g a => hρ.unitary g (H_sub B hk a),
    hρ.cont.mono fun g a => H_sub B hk a⟩
  obtain ⟨A', ⟨hA', cA'⟩, -⟩ := ((C K).2 _ ρ hρ').1
  refine ⟨A', hA', fun P c σ hσ => ?_, fun e u => ?_⟩
  · by_cases hP : P.IsMaximal
    · obtain ⟨p, x, rfl⟩ := B.weil.onto P hP
      rw [← cA'.fin p x c σ hσ, cA.fin p x c σ ((Ind.mem_sub hk hP σ).1 hσ).1]
    · rw [finiteParameterCharacter_of_not_isMaximal _ hP, finiteParameterCharacter_of_not_isMaximal _ hP]
  · obtain ⟨x, rfl⟩ := B.weil.embOnto e
    rw [along_one, along_one]
    refine ⟨by rw [← cA'.complex, cA.complex], fun h => ?_⟩
    have h' := (B.weil.real K (inc K) x).2 h
    rw [← cA'.real x u h', cA.real x u (H_sub B hk h')]

theorem autInd (ir : St_indRep) (B : Base D) (C : Correspondence D) : Induction := by
  intro k K _ _ hk A' hA'
  obtain ⟨-, y, hy, hr⟩ := ir D B k K hk
  obtain ⟨ρ, hρ, cA'⟩ := (C K).1 A' hA'
  obtain ⟨m, r, hr, e⟩ := hr _ ρ hρ
  obtain ⟨A, ⟨hA, cA⟩, -⟩ := ((C k).2 _ r hr).1
  have cj : ∀ (x g : D.Z) t, (y t)⁻¹ * (x⁻¹ * g * x) * y t = (x * y t)⁻¹ * g * (x * y t) := fun x g t => by group
  refine ⟨A, hA, fun P c σ hσ => ?_, fun e' u => ?_⟩
  · by_cases hP : P.IsMaximal
    · obtain ⟨p, x, rfl⟩ := B.weil.onto P hP
      rw [← cA.fin p x c σ hσ, e _ (Ind.loc_gal B hσ c).2]
      refine finsum_congr fun t => ?_
      have mk := (Ind.mackey hk hP (Ind.max_smul B.weil _ hP) t.out.2 σ).1
      have hH : D.H (inc K) ((y t)⁻¹ * D.loc p x σ c * y t) ↔ (t.out : GQ)⁻¹ * σ * t.out ∈ Gal K := by
        rw [((B.bridge K).2 D).1, map_mul, map_mul, map_inv, hy, (Ind.loc_gal B hσ c).1]
      have hP' : D.prime p (x * y t) = (t.out : GQ)⁻¹ • D.prime p x := by rw [B.weil.move, hy]
      by_cases h : (t.out : GQ)⁻¹ * σ * t.out ∈ Gal K
      · rw [if_pos (hH.2 h), ← B.weil.conjugation₂, hy, ← hP']
        exact cA'.fin p _ c _ (by rw [hP']; exact mk.2 ⟨hσ, h⟩)
      · rw [if_neg fun h' => h (hH.1 h'), finiteParameterCharacter_eq_zero_of_notMem _ fun h' => h (mk.1 h').2]
    · rw [finiteParameterCharacter_of_not_isMaximal _ hP]
      refine (finsum_eq_zero_of_forall_eq_zero fun t => finiteParameterCharacter_of_not_isMaximal _ (fun h => hP ?_) _ _).symm
      have := Ind.max_smul B.weil (t.out : GQ) h
      rwa [smul_inv_smul] at this
  · obtain ⟨x, rfl⟩ := B.weil.embOnto e'
    have al : ∀ t : Emb k K, along (D.e.comp (D.gal x : Qb →+* Qb)) t.out K = D.emb (inc K) (x * y t) := fun t => by rw [← hy, along_mul]
    rw [along_one]
    constructor
    · rw [← cA.complex, e _ (H_iota B x u)]
      refine finsum_congr fun t => ?_
      rw [cj, if_pos (H_iota B _ u), al, cA'.complex]
    · by_cases hx : D.H (inc k) (x⁻¹ * D.j * x)
      · rw [← cA.real x u hx, e _ ((H_j B x u).2 hx)]
        refine finsum_congr fun t => ?_
        rw [cj, al]
        by_cases h : D.H (inc K) ((x * y t)⁻¹ * D.j * (x * y t))
        · rw [if_pos ((H_j B _ u).2 h), cA'.real _ u h]
        · rw [if_neg fun h' => h ((H_j B _ u).1 h'), characterOnNontrivialCoset_of_not_isReal _ fun h' => h ((B.weil.real K (inc K) _).2 h')]
      · rw [characterOnNontrivialCoset_of_not_isReal _ fun h' => hx ((B.weil.real k (inc k) _).2 h')]
        refine (finsum_eq_zero_of_forall_eq_zero fun t => ?_).symm
        rw [al]
        refine characterOnNontrivialCoset_of_not_isReal _ (fun h' => hx ?_) u
        have h1 := H_sub B hk ((B.weil.real K (inc K) _).2 h')
        rw [← cj, ((B.bridge k).2 D).1, map_mul, map_mul, map_inv, hy] at h1
        rw [((B.bridge k).2 D).1]
        exact (mul_mem_cancel_left (inv_mem t.out.2)).1 ((mul_mem_cancel_right t.out.2).1 h1)

end LocalLanglandsTheory.Tr
