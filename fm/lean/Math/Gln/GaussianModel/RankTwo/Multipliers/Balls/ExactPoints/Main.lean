import Gln.GaussianModel.RankTwo.Multipliers.Balls.Local.Basic
import Gln.GaussianModel.RankTwo.Multipliers.Balls.ExactPoints.FunctionValues

namespace RankTwoForms.Surf
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Exact

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {ξ : S.SystemClass₂} {K : SubsystemClass (Fun k)} {C N A A' : (Fun k).Sub Unit}

theorem FixedSub.length_eq (x : S.FixedSub (subsystemClassMk C N A)) (e : N ⊓ A' = N ⊓ A) : length ξ C N A' = exc N A * dot ξ (S.div (subsystemClassMk C N A)) := by
  obtain ⟨c, l, n, a, p⟩ := SubsystemClass.over_subsystemClassMk.1 x.isOver
  rw [length, e, show C ⊓ A' = C ⊓ A by rw [← inf_eq_left.2 l, inf_assoc, e, inf_assoc], poles_kernel n a, poles_kernel c a]
  simp [div]; field_simp

variable [IsRich k]

theorem Ideal.exists_model (h : S.Ideal (subsystemClassMk C N A)) (nef : Nef ξ) (z : dot ξ (S.div (subsystemClassMk C N A)) ≠ 0) : ∃ T, On T A ∧ Nonempty (Model T ξ C N (N ⊓ A)) := by
  obtain ⟨kc, l, kn, -, p⟩ := SubsystemClass.over_subsystemClassMk.1 h.isOver
  obtain ⟨T, t, c, n, a⟩ := SubsystemClass.exists_sites C N A
  refine ⟨T, a, Meets.nonempty ⟨kc, kn, (fixed_sys.1 (by simpa using h.whole)).2.2.2, c, n, by sites, l, excess_eq_zero₂.1 ?_, ?_⟩ nef t⟩
  · rw [sup_comm, Hulls.exc_sup_eq_sub_of_le l, Hulls.excess_self_inf₃, Hulls.excess_inf_right_of_le₂ l, eq_of_div_eq_one ((SubsystemClass.share_subsys ..).symm.trans h.share), sub_self]
  · rw [h.length_eq (by simp)]
    exact mul_pos p (z.lt_of_le' (by simpa using (div_nonneg h.toFixedSub).dot nef))

theorem Ideal.isExact (h : S.Ideal K) (n : Nef ξ) : S.IsExact ξ K (S.exact ξ K) := by
  suffices ∃ p : S.AnySpot, S.IsExact ξ K p.spot by
    have e : S.anyExact ξ K = Classical.epsilon fun p => S.IsExact ξ K p.spot := by unfold anyExact; rfl
    exact (congrArg (fun p : S.AnySpot => S.IsExact ξ K p.spot) e).mpr (Classical.epsilon_spec this)
  by_cases z : dot ξ (S.div K) = 0
  · refine ⟨Classical.arbitrary _, fun X x => ?_⟩
    have a := (div_add_le h x).dot n
    have b := (div_nonneg (h.toFixedSub.add x)).dot n
    simp only [localShare, dot_sub_right, dot_zero_right, z] at a b ⊢; linarith
  obtain ⟨C, N, A, rfl⟩ := K.exists_rep
  obtain ⟨T, a, ⟨m⟩⟩ := h.exists_model n z
  obtain ⟨ψ, s, base, v⟩ := m.exists_spot
  refine ⟨⟨_, ψ⟩, fun X x => ?_⟩
  have w := h.toFixedSub.add x
  unfold Spot.share
  obtain ⟨U, -, d, oX, oM, oB, e⟩ := (X.exists_off ψ.countable).choose_spec.choose_spec.choose_spec
  generalize (X.exists_off ψ.countable).choose_spec.choose_spec.choose = B at *
  generalize (X.exists_off ψ.countable).choose_spec.choose = M at *
  generalize (X.exists_off ψ.countable).choose = D at *
  subst e
  obtain ⟨kd, l, km, -, p⟩ := SubsystemClass.over_subsystemClassMk.1 x.isOver
  have q := (SubsystemClass.over_subsystemClassMk.1 h.isOver).2.2.2.2
  have b : S.V.Subsheaf (M ⊓ B) := (fixed_sys.1 (by simpa using x.whole)).2.2.2
  have := m.subset; have := m.on_part; have := m.on_source
  rw [s] at d
  have add : subsystemClassMk C N A + subsystemClassMk D M B = _ := subsystemClassMk_add m.on_part m.on_source a (by sites) (by sites) (by sites)
  rw [add] at w
  have e := m.excess_sub_mul_length_eq_length kd km b (by sites) (by sites) (by sites) l inf_le_left
  rw [h.length_eq (by simp), w.length_eq (by rw [kernel_inf_sup (S := T), kernel_inf_sup (S := T)] <;> first | sites | simp),
    excess_inf_sup_of_on_compl₂ m.on_source a (by sites) (by sites), Hulls.excess_self_inf₃] at e
  rw [v D (subsheaf_const kd) (by sites), v _ b (by sites), m.value_const kd (by sites), localShare, add, dot_sub_right, SubsystemClass.whole_subsystemClassMk, Sys.rank_sys]
  field_simp
  exact mul_left_cancel₀ q.ne' (by linarith)

theorem Ideal.exists_images (h : S.Ideal (subsystemClassMk C N A)) (n : Nef ξ) : ∃ (p : S.AnySpot) (im : (Fun k).Sub Unit → p.L.Sub Unit),
    ∀ J, S.V.const J → J ∈ Set.Icc C N → dot ξ (S.div (subsystemClassMk J N A)) = (1 - rk (im J)) * dot ξ (S.div (subsystemClassMk C N A)) ∧
      ∀ J', S.V.const J' → J' ∈ Set.Icc C N → im (J ⊔ J') = im J ⊔ im J' := by
  have x {J} (c : S.V.const J) (l : J ≤ N) : S.FixedSub (subsystemClassMk J N A) := ⟨SubsystemClass.over_subsystemClassMk.2 ⟨c, l, (SubsystemClass.over_subsystemClassMk.1 h.isOver).2.2⟩, by simpa using h.whole⟩
  by_cases z : dot ξ (S.div (subsystemClassMk C N A)) = 0
  · refine ⟨Classical.arbitrary _, ⊥, fun J c i => ⟨?_, by simp⟩⟩
    have a := (div_anti h.toFixedSub (x c i.2) (subsystemClassMk_le i.1)).dot n
    have b := (div_nonneg (x c i.2)).dot n
    simp only [dot_zero_right, z] at a b ⊢; linarith
  obtain ⟨T, a, ⟨m⟩⟩ := h.exists_model n z
  have s := m.subset
  obtain ⟨τ, t⟩ := exists_shift (Ω := Fun k) (ι := Unit) (S := T) (R := m.sites \ T) (m.countable.mono (by sites)) (m.countable.mono (by sites)) (by sites)
  have o (J) : On (T ∪ m.sitesᶜ) (τ J) := by sites [(t J).1]
  have k {J} (c : S.V.const J) (i : J ∈ Set.Icc C N) : S.V.const (τ J) ∧ τ J ∈ Set.Icc C N ∧ subsystemClassMk (τ J) N A = subsystemClassMk J N A := by
    obtain ⟨g, f, e⟩ := (t J).2.2
    have i := And.intro ((perm g).mono i.1) ((perm g).mono i.2)
    rw [On.fixed m.on_part f, On.fixed m.on_source f] at i
    exact e ▸ ⟨by simpa, i, (subsystem_eq_iff.2 ⟨g, rfl, On.fixed m.on_source f, On.fixed a f⟩).symm⟩
  refine ⟨⟨_, m.exists_spot.choose⟩, fun J => m.image (τ J), fun J c i => ⟨?_, fun J' c' i' => ?_⟩⟩
  · obtain ⟨c, i, q⟩ := k c i
    have e := m.corank_eq (Class.bot _) (Class.bot _) (o J) c (by simpa using i.1) (by simpa using i.2)
    simp only [m.value_const (Class.bot _) (Class.bot _), Lax.map_bot, bot_sup_eq, sup_bot_eq, Lin.Sub.pow_unit, Nat.card_unique, Nat.cast_one] at e
    rw [← length, h.length_eq (by simp), (x c i.2).length_eq (by simp), q] at e
    exact mul_left_cancel₀ (SubsystemClass.over_subsystemClassMk.1 h.isOver).2.2.2.2.ne' (by linarith)
  · exact congr(m.image $((t J).2.1 J')).trans (m.image_sup (o J) (o J') (k c i).2.1.2 (k c' i').2.1.2)

end RankTwoForms.Surf
