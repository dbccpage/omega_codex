import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.Continuity

namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Global NumberField Filter Topology Grand Grand.𝔸

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N]

omit [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] in
theorem eventually_adelic {U : Set (Matrix (Fin n) (Fin n) ℝ)} (m : U ∈ 𝓝 1) :
    ∀ᶠ a : GL (Fin n) 𝔸 in 𝓝 1, ∃ x : Frame n, adelic x = a ∧ x.1.1 ∈ U ∧ (mark N x).2 = 1 := by
  have fin : Continuous (finiteGL (ι := Fin n)) := Units.continuous_iff.2
    ⟨Units.continuous_val.matrix_map continuous_snd, Units.continuous_coe_inv.matrix_map continuous_snd⟩
  have real : Continuous fun a : GL (Fin n) 𝔸 => (realGL a).1 := Units.continuous_val.matrix_map continuous_fst
  have level (i j) : ∀ᶠ a : GL (Fin n) 𝔸 in 𝓝 1, (finiteGL a).1 i j - (1 : Matrix _ _ _) i j ∈ multiples N :=
    ((((Units.continuous_val.comp fin).matrix_elem i j).sub continuous_const).tendsto' 1 0 (by simp)).eventually
      ((isOpen_multiples (by simp [NeZero.ne N])).eventually_mem (zero_mem _))
  filter_upwards [real.tendsto' 1 1 (by simp) m, fin.tendsto' 1 1 (map_one _) (isOpen_integralGL.mem_nhds (one_mem _)),
    eventually_all.2 fun i => eventually_all.2 (level i)] with a u ⟨k, e⟩ l
  refine ⟨(realGL a, k), (congrArg (joinGL _) e).trans (Units.ext rfl), u, Units.ext (Matrix.ext fun i j => ?_)⟩
  have : residue N (k.1 i j - (1 : Matrix _ _ _) i j) = 0 := (Window.residue_eq_zero _).2 (by simpa [← e, Matrix.one_apply, apply_ite Subtype.val] using l i j)
  simpa [mark, sub_eq_zero, Matrix.one_apply] using this

theorem eventually_slight {Φ : frames n → Prop} (h : ∀ᶠ x in slight n N, Φ x) : ∀ᶠ g : GL (Fin n) 𝔸 in 𝓝 1, g ∈ linearGL n → ∃ x, Φ x ∧ Frame.toGL x.1 = g := by
  obtain ⟨U, m, sub⟩ := eventually_inf_principal.1 h
  obtain ⟨c, eq⟩ : ∃ c : GL (Fin n) 𝔸, ∀ x, Frame.toGL x = MulAut.conj c (adelic x) := ⟨_, fun _ => rfl⟩
  refine ((Continuous.tendsto' (f := (MulAut.conj c).symm) (show Continuous fun g => c⁻¹ * g * c by fun_prop) 1 1 (map_one _)).eventually
    (eventually_adelic (N := N) m)).mono fun g ⟨x, e, u, one⟩ lin => ?_
  replace e : Frame.toGL x = g := (eq x).trans ((MulEquiv.eq_symm_apply _).1 e)
  exact ⟨⟨x, show Frame.toGL x ∈ linearGL n from e ▸ lin⟩, sub u one, e⟩

end FormsAsCovers.Summit.Fibres
