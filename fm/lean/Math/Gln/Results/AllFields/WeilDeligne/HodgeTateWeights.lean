import Gln.Results.AllFields.WeilDeligne.Steps
import Gln.Results.AllFields.WeilDeligne.HodgeTypes
import Gln.Results.Clauses.AutomorphicForms.AbstractNumberField.BaseChangeInduction
import Gln.Results.Clauses.AutomorphicForms.Transfer.InfinitePlaces
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.SerreFactors
import Gln.Functoriality.Statements.ArchimedeanParameters.Restriction
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.NilpotentExpLog
import Gln.Reciprocity.AllWeights.GaloisRepresentations.IwahoriSemistable.UnipotentMatrices

set_option autoImplicit false

open NumberField Filter Topology

namespace MainClauses.ArithmeticGeometry.Place
open AdmissibleField.In (atEm)
open LocalCorrespondence.LF (deg)

namespace Hodge

noncomputable def character (c : ℤ × ℤ) : ℤ × ℂ := (c.2 - c.1, -((c.1 : ℂ) + c.2) / 2)

theorem character_injective : Function.Injective character := fun c d e => by
  have a : c.2 - c.1 = d.2 - d.1 := congrArg Prod.fst e
  have b : -((c.1 : ℂ) + c.2) / 2 = -((d.1 : ℂ) + d.2) / 2 := congrArg Prod.snd e
  have b : c.1 + c.2 = d.1 + d.2 := by exact_mod_cast neg_injective ((div_left_inj' two_ne_zero).1 b)
  exact Prod.ext (by omega) (by omega)

variable {x : LocalCorrespondence.LF} {E : Type} [Field E] [CharZero E] {n : ℕ}

theorem deg_pow {s : x.W} (d : deg s = 0) (m : ℕ) : deg (s ^ m) = 0 := (toAdd_pow _ m).trans ((congrArg (m • ·) d).trans (smul_zero m))

theorem finite_order {M : Type} [Monoid M] {ρ : x.W →* M} (o : IsOpen {w | ρ w = 1}) {s : x.W} (d : deg s = 0) : ∃ m, 0 < m ∧ ρ s ^ m = 1 := by
  have : CharZero x.K := charZero_of_injective_algebraMap (algebraMap x.F x.K).injective
  obtain ⟨O, o, e⟩ := isOpen_induced_iff.1 o
  have e (w : x.W) : w.1 ∈ O ↔ ρ w = 1 := Set.ext_iff.1 e w
  obtain ⟨m, c, pos⟩ := (((mapClusterPt_one_atTop_pow s.1.1).frequently (p := fun g => (g, 1) ∈ O)
    ((o.preimage (Continuous.prodMk_left 1)).mem_nhds ((e 1).2 ρ.map_one))).and_eventually (eventually_gt_atTop 0)).exists
  have i : (s ^ m).1 = (s.1.1 ^ m, 1) := Prod.ext rfl (deg_pow d m)
  exact ⟨m, pos, (map_pow ρ s m).symm.trans ((e _).1 (i ▸ c))⟩

theorem eq_one_of_trace {A : Matrix (Fin n) (Fin n) E} {m : ℕ} (pos : 0 < m) (h : A ^ m = 1) (t : ∀ i, (A ^ i).trace = n) : A = 1 := by
  have z : (m : E) ≠ 0 := Nat.cast_ne_zero.2 pos.ne'
  set P := (m : E)⁻¹ • ∑ i ∈ Finset.range m, A ^ i with hP
  have a : A * P = P := by rw [← sub_eq_zero, ← sub_one_mul, hP, mul_smul_comm, mul_geom_sum, h, sub_self, smul_zero]
  have b (i : ℕ) : A ^ i * P = P := by
    induction i with
    | zero => exact one_mul P
    | succ i ih => rw [pow_succ, mul_assoc, a, ih]
  have c : IsIdempotentElem P := by
    rw [IsIdempotentElem]
    nth_rw 1 [hP]
    simp [Finset.sum_mul, b, ← Nat.cast_smul_eq_nsmul E, z]
  have d : IsIdempotentElem (Matrix.toLin' (1 - P)) := (Matrix.toLin'_mul _ _).symm.trans (congrArg _ c.one_sub)
  have e := (LinearEquiv.map_eq_zero_iff _).1 ((LinearMap.IsIdempotentElem.trace_eq_zero_iff d).1 (by
    rw [Matrix.trace_toLin'_eq, Matrix.trace_sub, hP, Matrix.trace_smul, Matrix.trace_sum, Finset.sum_congr rfl fun i _ => t i]
    simp [z]))
  rwa [← sub_eq_zero.1 e, mul_one] at a

theorem trivial_of_trace {ρ : x.W →* Matrix (Fin n) (Fin n) E} (o : IsOpen {w | ρ w = 1}) (t : ∀ s, deg s = 0 → (ρ s).trace = n) (s) (d : deg s = 0) : ρ s = 1 :=
  have ⟨_, pos, h⟩ := finite_order o d
  eq_one_of_trace pos h fun i => map_pow ρ s i ▸ t _ (deg_pow d i)

end Hodge
open MainClauses.ArithmeticGeometry.Place.Hodge

theorem st_hodge : St_hodge := by
  intro F _ _ k _ σ θ ⟨J, ext, conj⟩ ℓ r _ ι ρ ψ A wt has exa τ
  have key (e : AlgebraicClosure F →+* PadicAlgCl ℓ) : ∃ m : Multiset (ℤ × ℤ), (∀ h, Field.HasWeights ρ e h ↔ h = m.map Prod.fst) ∧
      (∀ c ∈ m, c.1 + c.2 ∈ wt '' {π | π ∈ A}) ∧ atEm (Model.family A) ((under ι e).comp σ.toRingHom) = m.map character := by
    obtain ⟨⟨h, w, u⟩, all⟩ := exa.weights (e.comp J.toRingHom)
    obtain ⟨a, rfl, par⟩ := all h w
    refine ⟨A.bind fun π => (a π).map fun b => (b, wt π - b), fun h => ?_, fun c mem => ?_, ?_⟩
    · rw [Field.Galois.hasWeights_comp conj, Multiset.map_bind]
      simp only [Multiset.map_map, Function.comp_def, Multiset.map_id']
      exact ⟨u h, fun o => o ▸ w⟩
    · obtain ⟨π, hπ, hc⟩ := Multiset.mem_bind.1 mem
      obtain ⟨b, -, rfl⟩ := Multiset.mem_map.1 hc
      exact ⟨π, hπ, (add_sub_cancel _ _).symm⟩
    · rw [Model.atEm_family Transfer.s_inf.1, Multiset.map_bind]
      refine Multiset.bind_congr fun π mem => ((congrArg _ (RingHom.ext fun y => congrArg (fun z => ι (e z)) (ext y).symm)).trans (par π mem)).trans ?_
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun b _ => Prod.ext (by simp [character]; ring) (by simp [character])
  have types {b p q} (d : IsHodgeBasis (ψ.inf τ) b p q) :
      atEm (Model.family A) (τ.comp σ.toRingHom) = (Finset.univ.val.map fun i => (p i, q i)).map character := (atEm_hodge has d).trans (Multiset.map_map character (fun i => (p i, q i)) _).symm
  have inj := Multiset.map_injective character_injective
  obtain ⟨e₀, he⟩ := exists_under ι τ
  obtain ⟨m₀, -, wts, par⟩ := key e₀
  rw [he] at par
  refine ⟨?_, fun b p q d => ⟨fun i => wts (p i, q i) ?_, fun e h => ?_⟩⟩
  · obtain ⟨j, _, b, l, u, d⟩ := ((ArchimedeanWeilGroup.ArchTensorSymmetricDictionary.inf_iff _ _).1 (has.2 τ)).1
    let i := b.indexEquiv (Pi.basisFun ℂ (Fin r))
    have d (x : ArchimedeanLanglandsParameter.W τ) (z : ℂ) (a) (o : x.1.val = z) : ψ.inf τ x (b.reindex i a) = ArchimedeanLanglandsParameter.complexQuasiCharacter (l (i.symm a)) (u (i.symm a)) z • b.reindex i a := by rw [b.reindex_apply]; exact d x z _ o
    have mem (a) : (l (i.symm a), u (i.symm a)) ∈ m₀.map character := (par.symm.trans (atEm_eq (has.2 τ) d)) ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ a)
    choose c _ hc using fun a => Multiset.mem_map.1 (mem a)
    exact ⟨b.reindex i, fun a => (c a).1, fun a => (c a).2, isHodgeBasis_iff.2 fun x z a o => (d x z a o).trans (congrArg (fun y => ArchimedeanLanglandsParameter.complexQuasiCharacter y.1 y.2 z • _) (hc a).symm)⟩
  · exact inj (par.symm.trans (types d)) ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  obtain ⟨m, iff, -, par⟩ := key e
  refine ⟨fun o => ?_, fun o => ?_⟩ <;> rw [o] at par
  · rw [iff, inj (par.symm.trans (types d)), Multiset.map_map]
    rfl
  · have : m = Finset.univ.val.map fun i => (q i, p i) := inj (par.symm.trans ((ArchimedeanWeilGroup.ArchRestrictionDictionary.atEm_conj ArchimedeanWeilGroup.w5 _ (τ.comp σ.toRingHom)).trans (by
      rw [types d, ArchimedeanWeilGroup.cjC, Multiset.map_map, Multiset.map_map, Multiset.map_map]
      exact Multiset.map_congr rfl fun i _ => Prod.ext (neg_sub _ _) (congrArg (-· / 2) (add_comm _ _)))))
    rw [iff, this, Multiset.map_map]
    rfl

theorem st_inertia : St_inertia := by
  refine fun _ x => ⟨fun E _ i n V => ?_, fun n U => ?_, fun ℓ r _ R V ⟨Φ, t, _, _, _, ⟨a, ha, ne⟩, h⟩ => ?_⟩
  · have := i.charZero
    exact trivial_of_trace V.smooth
  · have i : U.inv = ⊤ ↔ ∀ s, deg s = 0 → U.ρ s = 1 := by
      simp only [LocalCorrespondence.WD.inv, iInf_eq_top, LinearMap.ker_eq_top, ← Matrix.toLin'_apply', LinearEquiv.map_eq_zero_iff, sub_eq_zero]
    exact ⟨i, fun t => i.2 (trivial_of_trace U.smooth t)⟩
  have h (s) (d : deg s = 0) : (R s.1.1).val = V.ρ s * IsNilpotent.exp (t s • V.N) := by simpa only [zpow_zero, one_mul] using h 0 s d
  have i : (∀ s : x.W, deg s = 0 → IsNilpotent ((R s.1.1).val - 1)) ↔ ∀ s, deg s = 0 → V.ρ s = 1 := forall₂_congr fun s d => by
    have c : Commute (V.ρ s) V.N := (V.rel s).trans (by rw [d, zpow_zero, one_smul])
    obtain ⟨m, pos, f⟩ := finite_order V.smooth d
    rw [h s d]
    exact ⟨fun u => ReciprocityAllWeights.LocalGlobalCompatibility.Away.eq_one_of_pow pos f (ReciprocityAllWeights.LocalGlobalCompatibility.Away.unipotent_of_mul_exp (c.smul_right _) (V.nil.smul _) u),
      fun u => by rw [u, one_mul]; exact (V.nil.smul _).isNilpotent_exp_sub_one⟩
  refine ⟨i, fun u => ?_, fun ⟨u, z⟩ s d => Units.ext (by rw [h s d, u s d, z, smul_zero, IsNilpotent.exp_zero, one_mul, Units.val_one])⟩
  have o := i.1 fun s d => by rw [u s d, Units.val_one, sub_self]; exact .zero
  refine ⟨o, (smul_eq_zero_iff_right ne).1 (WeilDeligneTheory.exp_inj (V.nil.smul _) .zero ?_)⟩
  rw [IsNilpotent.exp_zero, ← one_mul (IsNilpotent.exp _), ← o a ha, ← h a ha, u a ha, o a ha, Units.val_one]

end MainClauses.ArithmeticGeometry.Place
