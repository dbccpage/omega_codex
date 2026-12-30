import Mathlib
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.SpectralLocalisation
import Gln.Functoriality.SmallRank.TraceFormula.TwistedSpectralSide.DeterminantTwists
import Gln.Functoriality.SmallRank.LFunctions.TensorProduct.ArchimedeanFactor
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.AutomorphicFunctions
import Gln.Functoriality.SmallRank.LieTheory.PerelomovPopov.GelfandWords
section
set_option linter.unusedVariables false
namespace AutomorphicCohomology.FiniteMultisetPigeonhole
theorem pick {X Y : Type*} {C : Set X} {A : Set Y} (G : Y → X → Prop) (hC : C.Finite)
    (h : ∀ V : Finset Y, (∀ y ∈ V, y ∈ A) → ∃ B ∈ C, ∀ y ∈ V, G y B) : ∃ B ∈ C, ∀ y ∈ A, G y B := by
  classical
  by_contra q
  push Not at q
  choose w hwA hwG using q
  let u : {x // x ∈ hC.toFinset} → Y := fun b => w b.1 (hC.mem_toFinset.1 b.2)
  have hv : ∀ y ∈ hC.toFinset.attach.image u, y ∈ A := fun y hy => by
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hy
    exact hwA _ _
  obtain ⟨B, hB, hG⟩ := h _ hv
  exact hwG B hB (hG _ (Finset.mem_image.2 ⟨⟨B, hC.mem_toFinset.2 hB⟩, Finset.mem_attach _ _, rfl⟩))
theorem finite_multiset_card_le_of_finite {X : Type*} {G : Set X} (hG : G.Finite) (m : ℕ) :
    {B : Multiset X | (∀ x ∈ B, x ∈ G) ∧ Multiset.card B ≤ m}.Finite := by
  classical
  refine Set.Finite.subset (Multiset.powerset (m • hG.toFinset.val)).toFinset.finite_toSet fun B hB => ?_
  obtain ⟨h1, h2⟩ := hB
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_powerset]
  refine Multiset.le_iff_count.2 fun x => ?_
  by_cases hx : x ∈ B
  · have : Multiset.count x hG.toFinset.val = 1 :=
      Multiset.count_eq_one_of_mem hG.toFinset.nodup (by simpa using h1 x hx)
    rw [Multiset.count_nsmul, this, mul_one]
    exact (Multiset.count_le_card x B).trans h2
  · rw [Multiset.count_eq_zero_of_notMem hx]
    exact Nat.zero_le _
theorem card_le_sum {X : Type*} (r : X → ℕ) (B : Multiset X) (h : ∀ x ∈ B, 0 < r x) :
    Multiset.card B ≤ (B.map r).sum := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have h1 := h a (Multiset.mem_cons_self a s)
    have h2 := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    omega
theorem esymm_mul (s : Multiset ℂ) (t : ℂ) (k : ℕ) : (s.map (· * t)).esymm k = t ^ k * s.esymm k := by
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map]
  rw [← Multiset.sum_map_mul_left]
  refine congrArg _ (Multiset.map_congr rfl fun x hx => ?_)
  have hc : Multiset.card x = k := (Multiset.mem_powersetCard.1 hx).2
  simp only [Function.comp, Multiset.prod_map_mul, Multiset.map_id', Multiset.map_const', Multiset.prod_replicate, hc]
  ring
theorem gap {r N : ℕ} (φ : Fin r → Fin N) (h : StrictMono φ) (j : ℕ) (hj : j < r) (i : ℕ) (hi : i ≤ j) (hr : i < r) :
    ((φ ⟨i, hr⟩ : ℕ) : ℤ) - i ≤ (φ ⟨j, hj⟩ : ℕ) - j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact le_refl _
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with h1 | h1
    · have a := ih (by omega) (by omega)
      have b : (φ ⟨j, by omega⟩ : ℕ) < φ ⟨j + 1, hj⟩ := h (by simp [Fin.lt_def])
      push_cast
      omega
    · obtain rfl : i = j + 1 := by omega
      exact le_refl _
theorem sub_wt {N r : ℕ} (a : Fin N → ℤ) (ha : Antitone a) (s : ℂ) (M : Multiset ℂ)
    (hM : M ≤ Finset.univ.val.map fun j : Fin N => -((a j : ℂ) + (((N : ℂ) - 1) / 2 - (j : ℕ))) + s) (hc : Multiset.card M = r) :
    ∃ b : Fin r → ℤ, Antitone b ∧ M.map (· + (-s + ((N : ℂ) - r) / 2)) =
      Finset.univ.val.map fun i : Fin r => -((b i : ℂ) + (((r : ℂ) - 1) / 2 - (i : ℕ))) := by
  classical
  set f : Fin N → ℂ := fun j => -((a j : ℂ) + (((N : ℂ) - 1) / 2 - (j : ℕ))) + s with hf
  have inj : Function.Injective f := by
    intro i j hij
    have e : (a i : ℂ) - (i : ℕ) = (a j : ℂ) - (j : ℕ) := by
      have := hij
      simp only [hf] at this
      linear_combination -this
    have e2 : a i - ((i : ℕ) : ℤ) = a j - ((j : ℕ) : ℤ) := by exact_mod_cast e
    rcases lt_trichotomy i j with h | h | h
    · have := ha h.le
      have h' : (i : ℕ) < j := h
      omega
    · exact h
    · have := ha h.le
      have h' : (j : ℕ) < i := h
      omega
  have nd : (Finset.univ.val.map f).Nodup := Multiset.Nodup.map inj Finset.univ.nodup
  set T : Finset (Fin N) := Finset.univ.filter fun j => f j ∈ M with hT
  have eM : M = T.val.map f := by
    refine Multiset.Nodup.ext (Multiset.nodup_of_le hM nd) (Multiset.Nodup.map inj T.nodup) |>.2 fun x => ?_
    constructor
    · intro hx
      obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le hM hx)
      exact Multiset.mem_map.2 ⟨j, by simpa [hT] using hx, rfl⟩
    · intro hx
      obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hx
      simpa [hT] using hj
  have cT : T.card = r := by
    have := congrArg Multiset.card eM
    rw [Multiset.card_map, hc] at this
    exact this.symm
  let φ := T.orderEmbOfFin cT
  have eT : T.val = Finset.univ.val.map φ := by
    have := Finset.map_orderEmbOfFin_univ T cT
    conv_lhs => rw [← this]
    rfl
  refine ⟨fun i => a (φ i) - ((φ i : ℕ) : ℤ) + ((i : ℕ) : ℤ), ?_, ?_⟩
  · intro i j hij
    have h1 := ha (φ.monotone hij)
    have h2 := gap φ φ.strictMono j j.2 i hij i.2
    simp only [Fin.eta] at h2
    simp only
    omega
  · rw [eM, eT, Multiset.map_map, Multiset.map_map]
    refine Multiset.map_congr rfl fun i _ => ?_
    simp only [Function.comp, hf]
    push_cast
    ring
end AutomorphicCohomology.FiniteMultisetPigeonhole
end
section
open NumberField
open AdelicSymplecticBasics (Pl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology.SphericalSatakeTwist
variable {K : CharactersWithLocalConditions.Fld} [NumberField K]
theorem finite_setOf_bind_inf_eq (hD : TwistedTraceFormula.S.DataComp') (N : ℕ) (e : Pl K → ℕ) (d : ℕ) (lam : (K →+* ℂ) → Multiset ℂ)
    (he : Set.Finite {v | e v ≠ 0}) :
    {B : AutomorphicTensorProduct.Isob K | AutomorphicTensorProduct.rank B = N ∧ (∀ π ∈ B, TwistedTraceFormula.S.HasLevelAndKTypeDegree e d π.f) ∧ ∀ τ, (B.bind fun π => π.f.inf τ) = lam τ}.Finite := by
  classical
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, ∀ τ, ∀ x ∈ lam τ, ‖x‖ ≤ C₀ := by
    let s : Finset ℂ := Finset.univ.biUnion fun τ => (lam τ).toFinset
    refine ⟨∑ x ∈ s, ‖x‖, fun τ x hx => ?_⟩
    exact Finset.single_le_sum (f := fun x : ℂ => ‖x‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_biUnion.2 ⟨τ, Finset.mem_univ _, Multiset.mem_toFinset.2 hx⟩)
  obtain ⟨F, C, hF, hF2, hB⟩ := hD K N e d C₀ he
  obtain ⟨τ₀⟩ : Nonempty (K →+* ℂ) := inferInstance
  let G : Set (AutomorphicTensorProduct.CF K) := ⋃ π₀ ∈ F, ⋃ y ∈ {y | y ∈ π₀.f.inf τ₀}, ⋃ x ∈ {x | x ∈ lam τ₀},
    {AutomorphicTensorProduct.cf (π₀.f.twAbs (x - y)) π₀.2}
  have hG : G.Finite := hF.biUnion fun π₀ _ => (Multiset.finite_toSet _).biUnion fun y _ =>
    (Multiset.finite_toSet _).biUnion fun x _ => Set.finite_singleton _
  refine (FiniteMultisetPigeonhole.finite_multiset_card_le_of_finite hG N).subset fun B hB' => ?_
  obtain ⟨h1, h2, h3⟩ := hB'
  refine ⟨fun π hπ => ?_, ?_⟩
  · obtain ⟨π₀, h0, z, -, rfl⟩ := hB B h1 h2 (fun τ x hx => hC₀ τ x (h3 τ ▸ hx)) π hπ
    have hc := TwistedTraceFormula.S.IsobaricInfinityTypes.card_inf TwistedTraceFormula.S.twInf π₀.2 π₀.f τ₀
    obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.1 (hc.symm ▸ π₀.2)
    have hx : y + z ∈ lam τ₀ := by
      rw [← h3 τ₀]
      refine Multiset.mem_bind.2 ⟨_, hπ, ?_⟩
      show y + z ∈ (π₀.f.twAbs z).inf τ₀
      rw [TwistedTraceFormula.S.twInf K _ π₀.f z τ₀ π₀.2]
      exact Multiset.mem_map_of_mem _ hy
    refine Set.mem_biUnion h0 (Set.mem_biUnion (show y ∈ {y | y ∈ π₀.f.inf τ₀} from hy)
      (Set.mem_biUnion (show y + z ∈ {x | x ∈ lam τ₀} from hx) ?_))
    simp
  · rw [← h1]
    exact FiniteMultisetPigeonhole.card_le_sum (fun π : AutomorphicTensorProduct.CF K => π.rk) B fun π _ => π.2
def tz (z : ℂ) (B : AutomorphicTensorProduct.Isob K) : AutomorphicTensorProduct.Isob K := B.map fun π => AutomorphicTensorProduct.cf (π.f.twAbs z) π.2
theorem isobaric_rank_twist (z : ℂ) (B : AutomorphicTensorProduct.Isob K) : AutomorphicTensorProduct.rank (tz z B) = AutomorphicTensorProduct.rank B := by
  simp only [AutomorphicTensorProduct.rank, tz, Multiset.map_map]
  rfl
theorem isobaric_card_twist (z : ℂ) (B : AutomorphicTensorProduct.Isob K) : Multiset.card (tz z B) = Multiset.card B := by
  simp [tz]
theorem isobaric_spherical_twist (z : ℂ) {B : AutomorphicTensorProduct.Isob K} {v : Pl K} (h : AutomorphicTensorProduct.SphI B v) : AutomorphicTensorProduct.SphI (tz z B) v := by
  intro π hπ
  obtain ⟨π₀, h0, rfl⟩ := Multiset.mem_map.1 hπ
  exact AutomorphicTensorProduct.Sl.sph_abs z (h π₀ h0)
theorem isobaric_satake_twist (z : ℂ) {B : AutomorphicTensorProduct.Isob K} {v : Pl K} (h : AutomorphicTensorProduct.SphI B v) :
    AutomorphicTensorProduct.satI (tz z B) v = (AutomorphicTensorProduct.satI B v).map (· * (SymplecticTransfer.qv v : ℂ) ^ (-z)) := by
  unfold AutomorphicTensorProduct.satI tz
  rw [Multiset.map_bind]
  simp only [Multiset.bind, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun π hπ => TwistedTraceFormula.S.twSat K _ π.f z v π.2 (h π hπ)
end AutomorphicCohomology.SphericalSatakeTwist
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace AutomorphicCohomology
namespace RegularAlgebraicTwist
open SphericalSatakeTwist
theorem regularAlgebraic_twAbs_of_mem_tz {E : CharactersWithLocalConditions.Fld} [NumberField E] {n : ℕ} (a : (E →+* ℂ) → Fin (n + 1) → ℤ) (ha : ∀ τ, Antitone (a τ)) (s : ℂ)
    {B : AutomorphicTensorProduct.Isob E} (h : ∀ τ, (B.bind fun π => π.f.inf τ) =
      Finset.univ.val.map fun j => -((a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + s) :
    ∀ π ∈ tz (-s) B, (π.f.twAbs ((((n + 1 : ℕ) : ℂ) - π.rk) / 2)).IsRegularAlgebraic := by
  intro π' hπ'
  obtain ⟨π, hπ, rfl⟩ := Multiset.mem_map.1 hπ'
  have key : ∀ τ, ∃ b : Fin π.rk → ℤ, Antitone b ∧ (π.f.inf τ).map (· + (-s + (((n + 1 : ℕ) : ℂ) - π.rk) / 2)) =
      Finset.univ.val.map fun i : Fin π.rk => -((b i : ℂ) + (((π.rk : ℂ) - 1) / 2 - (i : ℕ))) := fun τ => by
    refine FiniteMultisetPigeonhole.sub_wt (a τ) (ha τ) s _ ?_ (TwistedTraceFormula.S.IsobaricInfinityTypes.card_inf TwistedTraceFormula.S.twInf π.2 π.f τ)
    have := Multiset.le_bind B (f := fun π : AutomorphicTensorProduct.CF E => π.f.inf τ) hπ
    rw [h τ] at this
    exact this
  choose b hb1 hb2 using key
  refine ⟨b, fun τ => ⟨hb1 τ, ?_⟩⟩
  show ((π.f.twAbs (-s)).twAbs _).inf τ = _
  rw [TwistedTraceFormula.S.twInf E _ _ _ τ π.2, TwistedTraceFormula.S.twInf E _ _ _ τ π.2, Multiset.map_map]
  refine Eq.trans ?_ (hb2 τ)
  refine Multiset.map_congr rfl fun x _ => ?_
  simp only [Function.comp]
  ring
end RegularAlgebraicTwist
open RegularAlgebraicTwist SphericalSatakeTwist
theorem zData_holds : IsobaricSumFromEigendata := by
  intro hT hD E _ _ n l J S F c dg hJ hS hH hU hK hA hC
  obtain ⟨e, he, hPC⟩ := TwistedTraceFormula.S.levelE E n J hJ
  let lam : (E →+* ℂ) → Multiset ℂ := fun τ =>
    Finset.univ.val.map fun j => -((l.a τ j : ℂ) + AutomorphicRepresentationsGL.rhoB (n + 1) j) + l.ex / 2
  have fin := finite_setOf_bind_inf_eq hD (n + 1) e dg lam he
  let C : Set (AutomorphicTensorProduct.Isob E) := {B | 2 ≤ Multiset.card B ∧ AutomorphicTensorProduct.rank B = n + 1 ∧ (∀ π ∈ B, TwistedTraceFormula.S.HasLevelAndKTypeDegree e dg π.f) ∧
    ∀ τ, (B.bind fun π => π.f.inf τ) = lam τ}
  have hfC : C.Finite := fin.subset fun B hB => hB.2
  let G : Pl E → AutomorphicTensorProduct.Isob E → Prop := fun v B => AutomorphicTensorProduct.SphI B v ∧
    ∀ k ∈ Finset.Icc 1 (n + 1), c v k = UnitaryTraceFormula.ev v (n + 1) k (AutomorphicTensorProduct.satI B v)
  obtain ⟨B, ⟨b1, b2, b3, b4⟩, hB⟩ := FiniteMultisetPigeonhole.pick (A := {v | v ∉ S}) G hfC fun V hV => by
    obtain ⟨B, c1, c2, c3, c4, c5, c6⟩ := hT E (n + 1) J V F lam c dg (by omega) hJ (fun v hv => hS v (hV v hv)) hH hU hK hA
      fun v hv k hk a => hC v (hV v hv) k hk a
    exact ⟨B, ⟨c1, c2, c6 e hPC, c3⟩, c4⟩
  refine ⟨tz (-((l.ex : ℂ) / 2)) B, ?_, ?_, regularAlgebraic_twAbs_of_mem_tz l.a l.anti _ b4, fun v hv => ?_⟩
  · rwa [isobaric_card_twist]
  · rwa [isobaric_rank_twist]
  · obtain ⟨s1, s2⟩ := hB v hv
    refine ⟨isobaric_spherical_twist _ s1, fun k hk => ?_⟩
    show c v k * (SymplecticTransfer.qv v : ℂ) ^ ((k : ℂ) * l.ex / 2) = _
    rw [isobaric_satake_twist _ s1, s2 k hk]
    unfold UnitaryTraceFormula.ev
    rw [FiniteMultisetPigeonhole.esymm_mul, neg_neg, ← Complex.cpow_nat_mul, mul_div_assoc]
    ring
end AutomorphicCohomology
end
end
