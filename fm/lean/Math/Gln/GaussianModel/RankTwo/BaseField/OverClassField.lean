import Gln.GaussianModel.RankTwo.BaseField.OverIntegers
import Gln.GaussianModel.RankTwo.BaseField.RayClass.FrobeniusCycles
import Gln.GaussianModel.RankTwo.BaseField.Existence.Takagi.Main
import Gln.GaussianModel.RankTwo.BaseField.Existence.IdeleClassCode
import Gln.GaussianModel.RankTwo.BaseField.Existence.Characters

noncomputable section
namespace RankTwoForms.Datum.Base
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Maass Filter Topology MeasureTheory RayClassTheory
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {W : AllFields τ L} (G : Ground W) {B : datum.Base (primeDiv W datum.emb)}
  {Θ : RankTwoForms.Integers.Theta L}

variable (B) in
include B in
theorem hasClassField : HasClassField G.Θ (primeDiv W datum.emb) (Fintype.card RayClass) fun 𝔭 => ∀ p : RayPrime, p.ideal = 𝔭 → p.frob.2.2 = 0 := by
  have := B.q.isMulCommutative
  obtain ⟨E, a, b, c, -, deg, splits⟩ := Takagi.exists_classField (S := (RayClassTheory.image B.chart.main).comap B.q.map.toMonoidHom)
    (B.chart.isOpenEmbedding_main.isOpen_range.preimage B.q.map.continuous)
  rw [Subgroup.index_comap_of_surjective _ B.q.surjective] at deg
  obtain ⟨i, comp⟩ : ∃ i : E →+* Motives.Qbar, i.comp (algebraMap Fld E) = datum.emb :=
    let := datum.emb.toAlgebra; ⟨_, (IsAlgClosed.lift (R := Fld)).comp_algebraMap⟩
  refine ⟨G.hasNumberFields, fun φ => (G.map φ).hasNumberFields, ⟨B.idele⟩, E, a, b, c, primeDiv W i,
    (deg.trans ((Nat.card_eq_of_bijective _ B.chart.bijective).symm.trans (Nat.card_eq_fintype_card (α := RayClass)))).le,
    G.factors i, G.ideleCode i one_ne_zero, comp ▸ primeDiv_under_le W i, ?_⟩
  filter_upwards [Subtype.val_injective.tendsto_cofinite.eventually splits] with 𝔓 h p e
  obtain ⟨t, (k : B.chart.main t = B.q.map _)⟩ := h.2 (pnorm_under 𝔓).symm
  rw [← e, ← B.chart.j_frob] at k
  exact congr($(B.chart.isOpenEmbedding.injective (a₂ := (t.1, t.2, 0)) (k.symm.trans (by simp [Chart.j]))).2.2)

theorem Gives.exists_over (h : B.Gives Θ) : ∃ O : Θ.Over, O.old = G.Θ ∧ O.div = primeDiv W datum.emb := by
  have f := G.factors datum.emb
  have C := B.idele.lieCode B.lie B.code.uniformContinuous (fun g _ e => (one_mul g).symm.trans (B.injective (e 1))) B.code_map
  obtain ⟨Z, N, lie, -, m⟩ := C.exists_cover f G.Θ.cover Flow.line.lie
  obtain ⟨P, eq, frob⟩ := C.exists_part f G.hasNumberFields N m lie
  obtain ⟨a, act⟩ := RayClassTheory.exists_hom N m C.uniformContinuous.continuous C.faithful
  have value {u : group N m} {w} (e : ∀ y, N.act u (B.code.A y) = B.code.A (y * w)) : a u = w := mul_left_cancel (B.injective (((act u).2 1).symm.trans (e 1)))
  have sub := eq.le
  choose posn j using fun u : P.S => B.chart.surjective (a (Subgroup.inclusion sub u))
  have inj := B.chart.isOpenEmbedding.injective
  have le : Θ.field ≤ N.field := h.field_eq ▸ fieldOf_le.2 ⟨N.act.constants_le, m⟩
  have old : G.Θ.field ≤ Θ.field := by
    obtain ⟨θ, -, code⟩ := C.exists_isCode f
    obtain ⟨_, _, M, e, -⟩ := code.exists_above ⟨1, fun n => (B.code.ht_pos 1).ne' n.2⟩ (Legs.exists_isClosure G.Θ).choose_spec
    exact h.field_eq ▸ e ▸ M.le
  refine ⟨⟨G.Θ, old, _, fun p => by rw [h.primes_eq]; rfl, Z, N, le, P, posn, B.chart.isOpenEmbedding.continuous_iff.2 ?_, fun t => ?_,
    fun u => by rw [← B.chart.pos_j, j]; exact (act _).1, fun u => (h.translate _ _).2 (j u ▸ (act (Subgroup.inclusion sub u)).2), fun {u} fix => ?_,
    .of_forall fun p => inj ((j _).trans ((value (u := Subgroup.inclusion sub _) (frob p.degOne)).trans (B.chart.j_frob p).symm)), B.chart.exists_char, hasClassField G B⟩, rfl, rfl⟩
  · exact (a.2.comp (continuous_inclusion sub)).congr fun u => (j u).symm
  · obtain ⟨u, k⟩ := C.surjective f N m (B.chart.j t)
    exact ⟨⟨u, eq.ge ⟨_, k⟩⟩, inj ((j _).trans (value k.2))⟩
  · have z : Z.pos u = 0 := N.injective_theta <| by
      simpa [N.act_theta] using fieldOf_ext (N.act u) (N.act 1) le le (fun n => by rw [N.act.const _ n, N.act.const _ n])
        (fun t => (fix t).trans (N.act.one_apply (le (Θ.mem t))).symm) (old (G.Θ.mem 0))
    exact eq.ge ⟨_, (B.chart.pos_j _).trans z.symm, (h.translate (N.act u) 0).1 (by simpa only [add_zero])⟩

end RankTwoForms.Datum.Base
