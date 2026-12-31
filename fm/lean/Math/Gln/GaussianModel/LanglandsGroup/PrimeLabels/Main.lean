import Gln.GaussianModel.LanglandsGroup.PrimeLabels.Existence
import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.ThetaCodeGraph

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter
open GaussianFoundations.Ideles (Place pnorm primeClass)
open GaussianFoundations.Motives (GalQ TrueFrobenius)
open Maass.Legs (primesAbove eventually_primesAbove Factors Selects covers eventually_le_covers)

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {E : Type} [Field E] [NumberField E]
  {α : Place E → Multiset ℂ} {div : Place E → L.Div}

variable (Θ div) in
structure HasClassFields : Prop where
  factors : Factors Θ.primes div
  fields : RayClassTheory.HasNumberFields Θ
  codes : ∀ n ≠ 0, Nonempty (RayClassTheory.IdeleCode div n)

variable (div) in
def Labels.IsTrue (Λ : Labels N E) : Prop := ∀ᶠ x in likely Θ.primes, ∀ 𝔭, Selects Θ.primes div x.1 x.2 𝔭 →
  ∀ θ ∈ N.act.periods x.2, Z.pos θ = Real.log x.1 → ∃ u : Λ.group, u = θ ^ primeDegree 𝔭 ∧ Λ.IsFrob 𝔭 u

variable [Integers.Large L]

theorem Labels.isTrue_ofArtin {A : SteinbergRankThree.Artin Z E} {M : Cover Θ (.prod GalQ)} (h : A.IsTrue N div) (true : TrueFrobenius M) (le : M.field ≤ N.field) :
    (ofArtin h true le).IsTrue div := by
  filter_upwards [(values_artinClass h).pow, likely_isFrobenius N] with x val frob 𝔭 s θ per pos
  obtain ⟨m, e⟩ := val 𝔭 s θ per pos
  exact ⟨⟨_, m⟩, rfl, e, _, θ, s.mem, frob.2 θ per pos, rfl⟩

theorem Labels.IsTrue.represents {Λ : Labels N E} (h : Λ.IsTrue div) (f : Factors Θ.primes div) {d : ℕ} (ρ : Λ.group →ₜ* Matrix.unitaryGroup (Fin d) ℂ)
    (val : Automorphic.Tower.Values div N (fun u => (ρ u).1.charpoly.roots) α) : Λ.Represents α := by
  refine represents_of_exists ρ (eventually_primesAbove.1 ((f.exists_selects ((Eventually.and h val.pow).and (likely_isFrobenius N))).mono fun p k 𝔭 m => ?_))
  obtain ⟨v, -, s, ⟨h, val⟩, ⟨θ, per, pos⟩, -⟩ := k 𝔭 m ∅ (by simp)
  obtain ⟨⟨u, _⟩, rfl, frob⟩ := h 𝔭 s θ per pos
  exact ⟨_, frob, (val 𝔭 s θ per pos).2⟩

theorem likely_period_unique {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (N : Cover Θ Z) (π : Z →ₜ* H) (lie : NoSmallSubgroups H) :
    ∀ᶠ x in likely Θ.primes, ∀ u ∈ N.act.periods x.2, ∀ w ∈ N.act.periods x.2, Z.pos u = Z.pos w → π u = π w := by
  obtain ⟨Y, M, q, ρ, lie, r, e⟩ := exists_factor N π lie
  filter_upwards [RayClassTheory.period_unique (N := M) lie] with x h u a w b p
  rw [← e, ← e]; exact congrArg ρ (h _ (r.periods a) _ (r.periods b) ((r.pos_eq u).trans (p.trans (r.pos_eq w).symm)))

namespace HasClassFields
variable (h : HasClassFields Θ div)
include h

theorem eventually_codes : ∀ᶠ N in covers Θ, SteinbergRankThree.Weil.HasCodes div N.2 ∧ ∃ M : Cover Θ (.prod GalQ), TrueFrobenius M ∧ M.field ≤ N.2.field := by
  obtain ⟨M, true⟩ := h.fields
  refine .and (eventually_countable_forall.2 fun n => eventually_imp_distrib_left.2 fun ne => ?_) ((eventually_le_covers M).mono fun _ le => ⟨M, true, le⟩)
  obtain ⟨C⟩ := h.codes n ne
  obtain ⟨Y, q, B, l, e⟩ := C.exists_lieCode
  obtain ⟨θ, -, c⟩ := l.exists_isCode h.factors
  exact (Maass.Legs.eventually_fieldOf_le c).mono fun N h => ⟨C, fun d => e d ▸ h (fieldOf_self _ _)⟩

theorem eventually_labels : ∀ᶠ N in covers Θ, ∃ Λ : Labels N.2 E, Λ.IsTrue div :=
  h.eventually_codes.mono fun _ ⟨H, _, t, le⟩ => ⟨_, Labels.isTrue_ofArtin (H.isTrue h.factors h.fields) t le⟩

theorem represents {S : Subgroup Z} (o : IsOpen (S : Set Z)) {d : ℕ} (ρ : S →ₜ* Matrix.unitaryGroup (Fin d) ℂ)
    (k : ∀ᶠ x in likely Θ.primes, ∀ 𝔭, Selects Θ.primes div x.1 x.2 𝔭 →
      ∃ u : S, u.1 ∈ N.act.periods x.2 ∧ Z.pos u = Real.log (pnorm 𝔭) ∧ (ρ u).1.charpoly.roots = α 𝔭) : Represents Θ α := by
  have val : Automorphic.Tower.Values div N (fun u => (ρ u).1.charpoly.roots) α := by
    obtain ⟨Y, π, lie, t, -⟩ := exists_through o ρ ρ Motives.Local.noSmall_unitary Motives.Local.noSmall_unitary
    filter_upwards [k, likely_period_unique N π lie] with x k unique 𝔭 s w per pos
    obtain ⟨u, per', pos', e⟩ := k 𝔭 s
    exact (t u w (unique u per' w per (pos'.trans pos.symm))).imp fun _ c => by rwa [c]
  obtain ⟨⟨Z', N'⟩, ⟨H, M, true, le⟩, above⟩ := (h.eventually_codes.and (eventually_le_covers N)).exists
  obtain ⟨f, r⟩ := Maass.Legs.exists_restricts N' N above
  replace val := val.comap r
  have sub : (H.artin h.factors h.fields).group ≤ S.comap f.1 := by
    obtain ⟨Y, q, A, C, m, -⟩ := H.exists_lie one_ne_zero
    rw [H.group_eq h.factors h.fields C m]
    exact SteinbergRankThree.Weil.group_le C h.factors h.fields m (o.preimage f.continuous) <|
      (Eventually.filter_mono most_le_likely val).mono fun x val 𝔭 s u per pos => (val 𝔭 s.2 u per (s.1 ▸ pos)).1
  refine ⟨Z', N', _, (Labels.isTrue_ofArtin (H.isTrue h.factors h.fields) true le).represents h.factors
    ((ρ.comp (Automorphic.Tower.restrict f S)).comp ⟨Subgroup.inclusion sub, continuous_inclusion sub⟩) ?_⟩
  filter_upwards [val, values_artinClass (H.isTrue h.factors h.fields)] with x val mem 𝔭 s u per pos
  exact ⟨(mem 𝔭 s u per pos).1, (val 𝔭 s u per pos).2⟩

theorem represents_ideles (χ : Ideles.Class E →ₜ* Circle) : Represents Θ fun 𝔭 : Place E => {(χ (primeClass 𝔭) : ℂ)} := by
  obtain ⟨⟨Z, N⟩, H, M, true, le⟩ := h.eventually_codes.exists
  obtain ⟨n, ne, level⟩ := Ideles.exists_U_le_ker χ
  have k := H.isTrue h.factors h.fields
  let σ : Circle →ₜ* Matrix.unitaryGroup (Fin 1) ℂ := ⟨.mk' (fun z => ⟨.diagonal fun _ => z, Matrix.mem_unitaryGroup_iff.2 (by
    simp [Matrix.star_eq_conjTranspose, Complex.mul_conj])⟩) fun _ _ => Subtype.ext (by simp), .subtype_mk (by fun_prop) _⟩
  have roots (z) : (σ z).1.charpoly.roots = {(z : ℂ)} := show (Matrix.diagonal _).charpoly.roots = _ by simp [Matrix.charpoly_diagonal]
  refine ⟨Z, N, _, (Labels.isTrue_ofArtin k true le).represents h.factors (σ.comp (χ.comp (SteinbergRankThree.Decomposition.hom _))) ?_⟩
  simp only [← roots]
  exact values_of_isTrue k ne (χ := fun c => (σ (χ c)).1.charpoly.roots) fun c u m => by rw [map_mul χ, level u m, mul_one]

end HasClassFields

end LanglandsGroupTheory
