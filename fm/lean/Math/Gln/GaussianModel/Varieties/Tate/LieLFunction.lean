import Gln.GaussianModel.Varieties.Pascal.Field
import Gln.GaussianModel.Foundations.Integers.Main

noncomputable section

namespace GaussianVarieties.Tate
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Filter Topology Setting

variable [Setting]

theorem exists_cover {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [TopologicalSpace.MetrizableSpace H] (q : G →* H)
    (c : Continuous q) (s : Function.Surjective q) : ∃ N : Integers.Cover Θ (.prod H),
      ∀ v, ∀ u ∈ N.act.periods v, ∃ g, q g⁻¹ = Flow.snd H u ∧ Fixes (.ofAdd (Flow.pos _ u), g) v := by
  obtain ⟨N, E, mem, eq⟩ := (facts galExt Θ.constants_le).quotient q c s
  have le : N ≤ Kbar := fun _ _ _ m => (mem.1 m).1
  have h {ι : Type} [Finite ι] {X : L.Sub ι} (m : N X) := flow_spec (le m)
  have stable {ι : Type} [Finite ι] {X : L.Sub ι} (t) (m : N X) : N (flow t X) :=
    mem.2 ⟨((h m).2.2 t).1, fun g k => by rw [← ((h m).2.2 t).2.2.2, (mem.1 m).2 g k]⟩
  have comm {ι : Type} [Finite ι] {X : L.Sub ι} (m : N X) (t) : ∀ g, E g (flow t X) = flow t (E g X) :=
    s.forall.2 fun g => by rw [eq _ m, eq _ (stable t m), ((h m).2.2 t).2.2.2]
  let ρ (u : Flow.prod H) := (flow (Flow.pos _ u)).comp (E (Flow.snd H u)) fun _ _ _ m => le (E.mem _ m)
  have base {ι : Type} [Finite ι] u {X : L.Sub ι} (m : Θ.field X) : ρ u X = flow (Flow.pos _ u) X := by simp [ρ, (E.fixed_iff.1 m).2]
  have inr {ι : Type} [Finite ι] g {X : L.Sub ι} (m : N X) : ρ (Flow.inr H g) X = E g X := (h (E.mem g m)).1
  refine ⟨⟨⟨N, ⟨ρ, Θ.constants_le.trans E.le, fun _ _ m => stable _ (E.mem _ m), fun m => (inr 1 m).trans (E.one_apply m), fun u u' X m => ?_,
    fun {_ _ X} m => ?_, fun u X n => (base u (Θ.constants_le n)).trans (((flow_spec (Setting.constants_le n)).2.2 _).2.1 n)⟩, E.le, by simp [base, flow_theta]⟩,
    fun g p k => ?_, fun m k => E.fixed_iff.2 ⟨m, fun g => inr g m ▸ k _ rfl⟩⟩, fun v u k => ?_⟩
  · simp [ρ, E.mul_apply _ _ m, ((h (E.mem _ (E.mem _ m))).2.2 _).2.2.1, comm (E.mem _ m)]
  · refine continuous_iff_continuousAt.2 fun z => (((h (E.mem (Flow.snd H z) m)).2.1.comp (Flow.continuous_pos _)).tendsto z).congr_dist ?_
    simpa [ρ, le (E.mem _ m)] using (tendsto_const_nhds (x := E (Flow.snd H z) X)).dist (((E.continuous m).comp (map_continuous (Flow.snd H))).tendsto z)
  · have e : Flow.inr H (Flow.snd H g) = g := Flow.prod_ext p.symm rfl
    rw [← e, E.faithful (Flow.snd H g) fun ι _ X m => by rw [← inr _ m, e]; exact k ι X m, _root_.map_one]
  obtain ⟨g, e⟩ := s (Flow.snd H u)
  have : CompactSpace q.ker := isCompact_iff_compactSpace.1 (isClosed_singleton.preimage c).isCompact
  obtain ⟨a, f⟩ := (subExt galExt q.ker).conjugate_point (act (.ofAdd (Flow.pos _ u), g⁻¹)) ((SitedFieldEmbedding.id L).toPartialFieldEmb _) (point v) (point v) fun ι _ X m =>
    have m := mem.2 ((fixedBy_apply ..).1 m)
    (k ι X m).symm.trans (congrArg (val v ·) (show ρ u X = _ by simp [ρ, act, ← e, eq _ m]))
  exact ⟨(a * g)⁻¹, by simp [e, q.mem_ker.1 a.2], fun ι _ X m => .trans (congrArg (val v ·) (by simp [act, galExt.mul_apply _ _ m])) (f m).symm⟩

theorem exists_classes {A : Type} [NormedRing A] [NormedAlgebra ℝ A] (ρ : G →* A) (c : Continuous ρ) {Q : PrimePlace L → Prop} (h : ∀ᶠ x in likely Θ.primes, Q x) :
    ∃ (N : ℕ) (g : ℕ → G), (∀ᶠ p : ℕ in atTop, ∀ i : p.Prime, ∃ v, Q (⟨p, i⟩, v) ∧ Fixes (.ofAdd (Real.log p), g p) v) ∧
      ∀ n (π : G →ₜ* Matrix (Fin n) (Fin n) ℂ), (∀ k ∈ ρ.ker, π k = 1) →
        ∃ F, GaussianFoundations.Statement.IsLFunction (fun p => π (g p)⁻¹) N (Module.finrank ℂ ↥(⨅ x, LinearMap.ker (π x - 1).toLin')) F := by
  let q := QuotientGroup.mk' ρ.ker
  have s := QuotientGroup.mk'_surjective ρ.ker
  have inj : Function.Injective (QuotientGroup.lift ρ.ker ρ le_rfl) := (injective_iff_map_eq_one _).2 (s.forall.2 fun g => (QuotientGroup.eq_one_iff (N := ρ.ker) g).2)
  replace c : Continuous (QuotientGroup.lift ρ.ker ρ le_rfl) := (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 c
  have := (c.isClosedEmbedding inj).metrizableSpace
  obtain ⟨M, lift⟩ := exists_cover q QuotientGroup.continuous_mk s
  let f : (Flow.prod (G ⧸ ρ.ker)).ker →ₜ* G ⧸ ρ.ker := (Flow.snd _).comp ⟨Subgroup.subtype _, continuous_subtype_val⟩
  obtain ⟨N, Fr, pos, per, E, -⟩ := HasFrobenius.out M (lie_iff.2 (Integers.noSmallSubgroups_of_injective f
    (fun a b e => Subtype.ext (Flow.prod_ext (Eq.trans a.2 (Eq.symm b.2)) e)) (Galois.noSmallSubgroups_of_injective _ c inj)))
  let P (p : ℕ) (g : G) := ∀ i : p.Prime, ∃ v, Q (⟨p, i⟩, v) ∧ Fixes (.ofAdd (Real.log p), g) v
  have (p : ℕ) : ∃ g, IsConj (Flow.snd _ (Fr p)) (q g⁻¹) ∧ ∀ a, IsConj (Flow.snd _ (Fr p)) (q a⁻¹) → P p a → P p g := by
    obtain ⟨g, e⟩ := s (Flow.snd _ (Fr p))
    by_contra! n
    obtain ⟨a, k, l, -⟩ := n g⁻¹ (by rw [inv_inv, e])
    exact (n a k).elim fun _ h => h.2.2 l
  choose g conj best using this
  refine ⟨N, g, (eventually_prime (exists_of_likely (h.and per))).mono fun p H i => ?_, fun n π k => ?_⟩
  · obtain ⟨v, h, u, m, k⟩ := H i
    obtain ⟨a, e, x⟩ := lift v u m
    refine best p a (e ▸ (Flow.snd _).toMonoidHom.map_isConj k) (fun _ => ⟨v, h, ?_⟩) i
    obtain ⟨b, rfl⟩ := isConj_iff.1 k
    simpa [pos] using x
  let τ : G ⧸ ρ.ker →ₜ* Matrix (Fin n) (Fin n) ℂ := ⟨QuotientGroup.lift _ π.toMonoidHom k, continuous_quot_lift _ π.continuous⟩
  obtain ⟨F, h⟩ := E n (τ.comp f)
  rw [show ⨅ x, LinearMap.ker (τ.comp f x - 1).toLin' = ⨅ x, LinearMap.ker (π x - 1).toLin' from
    (Function.Surjective.iInf_comp (f := f) (fun a => ⟨⟨Flow.inr _ a, rfl⟩, rfl⟩) fun x => LinearMap.ker (τ x - 1).toLin').trans (s.iInf_comp _).symm] at h
  refine ⟨F, fun s l => (h.1 s l).congr_fun fun p => ?_, h.2, h.3, h.4⟩
  obtain ⟨b, e⟩ := isConj_iff.1 (conj p)
  rw [show π (g p)⁻¹ = τ _ from congrArg τ e.symm, _root_.map_mul, ← smul_mul_assoc, Matrix.det_one_sub_mul_comm, mul_smul_comm, ← _root_.map_mul, inv_mul_cancel_left]
  rw [← show Flow.snd _ (Flow.phase _ (Fr p)) = Flow.snd _ (Fr p) by simp [Flow.phase]]; rfl

end GaussianVarieties.Tate
