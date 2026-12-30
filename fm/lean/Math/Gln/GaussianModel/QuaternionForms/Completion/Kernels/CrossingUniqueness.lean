import Gln.GaussianModel.QuaternionForms.Completion.Valuation.Germ
import Gln.GaussianModel.QuaternionForms.Disc.ChangeOfGroup.Theorems

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function
open GaussianFoundations (Flow)

variable {L : Type} [CField L] {Z : Flow} {α : Translations L Z} {o : α.Place}

theorem Translations.Place.Completion.crossing_eq (A B : o.Completion) : A.disc.crossing = B.disc.crossing := by
  let _ := (Global.Orders.isValuation A.toGerm).vField
  let i : L →ᵥ A.F := ⟨A.ι, fun _ => rfl⟩
  have d : i.Dense := A.dense
  obtain ⟨c, p, e⟩ := A.proportional B.toGerm
  obtain ⟨φ, s, e⟩ := d.exists_scales (ψ := B.ι) ⟨p, e⟩
  replace e (a) : φ (A.ι a) = B.ι a := e a
  have S (A : o.Germ) (σ) : Scales (expo σ) (A.S σ) := ⟨by simp, A.S.v_apply σ⟩
  have comm (σ) := d.ext ((S B.toGerm σ).comp s) (s.comp (S A.toGerm σ)) fun a =>
    show B.S σ (φ (A.ι a)) = φ (A.S σ (A.ι a)) by simp only [e, Germ.equivariant]
  refine (A.disc.crossing_covers B.disc (φ := s.int) (π := .id _) ⟨⟨by simpa [s.depth_int], by simp [s.depth_int], fun q => ?_, surjective_id,
    fun σ a => 𝒪.ext (DFunLike.congr_fun (comm σ) (a : A.F))⟩, fun K x m closed _ => ?_⟩).trans ?_
  · obtain ⟨a, m, k⟩ := A.mem_consts.1 q.mem
    exact B.mem_consts.2 ⟨a, m, (e a).symm.trans (congrArg φ k)⟩
  · choose a l using fun n : ℕ => B.dense x n
    refine closed (fun n => B.ι (a n)) x (fun n => e _ ▸ m (.mk _ (A.finite.2 (B.finite.1 ?_)))) (tendstoM_of_v fun s =>
      (tendsto_natCast_atTop_atTop.eventually_ge_atTop s).mono fun n k => (le_v_of_le (l n) k).trans_eq (v_sub_comm ..))
    simpa using le_v_sub x.v_nonneg (le_v_of_le (l n) n.cast_nonneg)
  · simp [show ⇑(ScaledHom.id o.D) = id from rfl, PreDisc.crossing]

end QuaternionForms
