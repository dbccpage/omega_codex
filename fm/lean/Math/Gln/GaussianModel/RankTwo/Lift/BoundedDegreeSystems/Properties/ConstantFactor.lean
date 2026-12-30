import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Properties.SingleFrame
import Gln.GaussianModel.RankTwo.Foundations.Cuts.RankDecay
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.AuxiliaryLattice

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField
open Set hiding diagonal

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {N V Q : Amb K P} {X : K.Mod Unit} {S U : Set Site} {w γ : Weight P} {κ a b A H ε : ℝ}

namespace Amb

theorem IsConst.nonempty_spectator (q : Q.IsConst) (c : S.Countable) (d : Disjoint S Q.sites) (X Y : K.Mod Unit) :
    ∃ U, S ∪ Q.sites ⊆ U ∧ Lies U X ∧ Lies U Y ∧ Nonempty (Spectator Q.source S U) := by
  obtain ⟨T, t, _⟩ := exists_lies (X.prod Y)
  have v := q.valid
  refine ⟨S ∪ Q.sites ∪ T, by sites, by sites, by sites,
    ValuedField.nonempty_spectator (fun e => ?_) c ((c.union v.countable).union t) (by sites) (by within [v.integral])⟩
  simpa [q.rank, e] using v.rank_pos

structure Stands (N Q : Amb K P) (X Y : K.Mod Unit) : Prop where
  le : Y ≤ N.source
  share (w θ) : N.share w θ Y = (N * Q).share w θ X
  colen : (N * Q).source ≲ X → N.source ≲ Y ∧ ∀ κ, N.colen κ Y = (N * Q).colen κ X

theorem le_sub_span (X Γ : K.Mod Unit) : X * Γ ≤ sub (span Γ) := smul_le_span X Γ

theorem IsConst.stands (q : Q.IsConst) (v : N.Valid) (σ : Spectator Q.source S U) (i : N.sites ⊆ S) (d : Disjoint S Q.sites) (u : S ∪ Q.sites ⊆ U)
    (x : Lies U X) (l : X ≤ (N * Q).source) : Stands N Q X (σ.down X) := by
  have v' := q.valid; have r := v'.rank_pos
  have e : σ.down (N * Q).source = N.source := by rw [mul_source, mul_comm]; exact σ.cancel (by sites)
  have s : (N * Q).source ≤ sub (span Q.source) := le_sub_span ..
  refine ⟨e ▸ σ.mono l, fun w θ => ?_, fun w => ⟨e ▸ σ.within w, fun κ => ?_⟩⟩
  · have this (z) : (N * Q).val θ X z = Q.rank * N.val θ (σ.down X) z := by
      have := v.kernel_on z
      have f : Q.source • (twist θ N.source ⊔ sub (N.kernel z)) = (twist θ (N * Q).source ⊔ sub (N.kernel z)) ⊓ sub (span Q.source) := by
        rw [sup_inf_assoc_of_le _ (by simpa using (twist θ).mono s), ← mul_eq_smul, mul_sup_eq]; simp [mul_comm, inf_comm]
      have k := σ.len_down (Y := Q.source • (twist θ N.source ⊔ sub (N.kernel z))) x (by sites) (by simpa using l.trans s)
        (by rw [f]; within [l.trans s])
      rw [σ.cancel (by sites), f, len_inf_of_le (l.trans s)] at k
      rw [val, val, q.rank, k, mul_kernel, q.kernel, sup_bot_eq]
    simp only [share_eq, this, Weight.const_mul, mul_rank]; field_simp
  · have k := σ.len_down (by sites) x (by simpa using s) w
    rw [Amb.colen, Amb.colen, ← k, e, ← q.rank, mul_rank]; field_simp

theorem IsConst.exists_stands (q : Q.IsConst) (v : N.Valid) (d : Disjoint N.sites Q.sites) (l : X ≤ (N * Q).source) : ∃ Y, Stands N Q X Y :=
  let ⟨_, u, x, _, ⟨σ⟩⟩ := q.nonempty_spectator v.countable d X X; ⟨_, q.stands v σ le_rfl d u x l⟩

theorem IsConst.colen_mul (q : Q.IsConst) (v : N.Valid) (d : Disjoint N.sites Q.sites) (i : N.source ≲ X) (o : Lies Q.sitesᶜ X) :
    (N * Q).colen κ (X * Q.source) = N.colen κ X := by
  have v' := q.valid; have r := v'.rank_pos
  rw [colen, colen, mul_source, len_mul_left _ _ _, fibreRank_eq₂ _ (show Q.source ≲ ball 0 by within [v'.integral]), ← q.rank, mul_rank]; field_simp

theorem Counts.mul_const {𝒰} (h : N.Counts w γ 𝒰 κ a b H ε) (v : N.Valid) (q : Q.IsConst) (d : Disjoint N.sites Q.sites) :
    (N * Q).Counts w γ 𝒰 κ a b H ε where
  generic := by
    have v' := q.valid
    obtain ⟨R, x, y⟩ := h.generic
    obtain ⟨T, cT, e, r⟩ := exists_lies_union N.sites (sub R)
    obtain ⟨g, k, o⟩ := exists_spare Unit v.countable cT v'.countable e
    have := On.copy (lies_sub.1 r) (k.fix ()); have := o ()
    have s (w : Weight P) : w.share (N * Q).kernel (perm (g ()) R ⊓ span Q.source) = Q.rank * w.share N.kernel R := by
      rw [Weight.share, Weight.share, ← w.const_mul]; congr with z
      have := v.kernel_on z
      rw [mul_kernel, q.kernel, sup_bot_eq, excess_inf_indep, q.rank, ← (perm (g ())).excess_hom_eq R, On.fixed this (k.fix ())]
    have : exc (span (N * Q).source) (perm (g ()) R ⊓ span Q.source) = Q.rank * exc (span N.source) R := by
      rw [← (perm (g ())).excess_hom_eq _ R, On.fixed (by sites : On N.sites (span N.source)) (k.fix ()), q.rank, ← excess_inf_indep, mul_source, span_mul]
      have e (X Y : K.Sub Unit) : exc X Y = rk X - rk (X ⊓ Y) := by rw [exc]; linarith [rk_sup_add_inf X Y]
      simp only [e]; congr 2; order
    refine ⟨perm (g ()) R ⊓ span Q.source, ?_, ?_⟩ <;> simp only [this, s, mul_rank] <;> nlinarith [v'.rank_pos]
  lower p m t l i := by
    obtain ⟨Y, y⟩ := q.exists_stands v d l
    simpa only [y.share, (y.colen i).2] using h.lower p m t y.le (y.colen i).1
  upper u p m t := by
    have v' := q.valid
    obtain ⟨I, l, i, x⟩ := h.upper u p m t
    obtain ⟨J, l, i, o, e, f⟩ := v.exists_off v'.countable d.symm l i
    refine ⟨J * Q.source, by amb, i.mul (by within), ?_⟩
    rwa [share_mul_source _ N Q _ J, share_mul_source _ N Q _ J, f, f, q.colen_mul v d i o, Amb.colen, e]

theorem Matches.mul_const (h : N.Matches V γ κ a b A H ε) (v : N.Valid) (b' : V.Valid) (q : Q.IsConst) (e : Disjoint N.sites V.sites)
    (d : Disjoint (N * V).sites Q.sites) : (N * Q).Matches V γ κ a b A H ε := by
  intro k X J p m l i o
  rw [mul_right_comm N]; intro l' i'
  have v' := q.valid; have r := v'.rank_pos; have n := v.mul b' e
  obtain ⟨U, u, x, j, ⟨σ⟩⟩ := q.nonempty_spectator n.countable d X J
  have s := q.stands v σ subset_union_left d u x l
  have t := q.stands n σ le_rfl d u j l'
  have le : X * V.source ≤ (N * V * Q).source := by rw [mul_right_comm N]; amb
  have f := σ.len_down (X := X * V.source) (by sites) j (by simpa using le.trans (le_sub_span ..)) (by within)
  have g : σ.down (X * V.source) = σ.down X * V.source := by simp only [mul_comm _ V.source]; exact σ.down_smul (by sites) (by sites)
  have := h p m s.le (s.colen i).1 (σ.off subset_union_right o) t.le (t.colen i').1
  rw [t.share, (s.colen i).2] at this
  convert this using 4
  rw [← f, g, ← q.rank, mul_rank _ Q]; field_simp

end Amb

namespace Kit.Data
variable {𝒦 : Kit.Data K P}

theorem Pure.prod (n : 𝒦.Pure N) : Amb.Prod 𝒦.Basic N := let ⟨_, _, t, f, _, d, e⟩ := n.late; e ▸ .mul (.of t) f d

theorem Frame.exists_pure (n : 𝒦.Frame N) : ∃ F Q : Amb K P, 𝒦.Pure F ∧ Q.IsConst ∧ Disjoint F.sites Q.sites ∧ F * Q = N := by
  obtain ⟨⟨T, M, t, m, g, d, rfl⟩, s⟩ := n
  obtain ⟨F, Q, f, q, e, rfl⟩ := m.split 𝒦.Basic
  have q : Q.IsConst := by
    clear * - q
    induction q with
    | one => exact .one
    | of h => exact h.1.resolve_left h.2
    | mul _ _ d a b => exact a.mul b d
  refine ⟨T * F, Q, ⟨⟨T, F, t, f.mono fun _ => And.right, (le_max_left ..).trans_lt g, by sites, rfl⟩, ?_⟩, q, by sites, mul_assoc ..⟩
  simpa [q.tot, q.count] using s

end Kit.Data
end RankTwoForms.Lift
