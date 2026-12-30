import Gln.GaussianModel.MaassForms.RichFields.MixtureHeight
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations
import Gln.GaussianModel.MaassForms.RichFields.AmbientField
import Gln.GaussianModel.RankTwo.Arithmetic.Stepanov.AuxiliaryPolynomials

noncomputable section
namespace RankTwoForms.Arithmetic.Stepanov
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Square Lin.Sub Real Finset

theorem on_perm_of_subset {L : Lin} [Sited L] {S T : Set Site} {g : Equiv.Perm Site} {X : L.Sub Unit} (h : ∀ x ∉ S, g x = x) (l : S ⊆ T) (o : On T X) :
    On T (perm g X) := by
  have : T ⊆ g ⁻¹' T := fun x m => by_contra fun n => n (by rwa [Set.mem_preimage, g.injective (h (g x) fun k => n (l k))])
  exact on_perm.2 (by sites)

namespace LayerParameters₂
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Q : Square Θ} (s : LayerParameters₂ Q) {σ : Posn} {S T : Set Site} {U V X Z : L.Sub Unit}

theorem rk_T_sq_eq_share : rk (s.F.T (s.ℓ * s.ℓ)) = s.share :=
  eq_div_of_mul_eq s.F.width_ne_zero ((mul_comm ..).trans (s.F.rk_T (mul_self_nonneg _) (s.ell_mul_self_le_mu.trans s.μ_le_width)))

theorem excess_down_eq_jets (c : Cancel s.F.sites ⊥ (s.F.T (s.ℓ * s.ℓ))) (x : On c.newᶜ X) (z : On (s.F.sites ∪ c.new)ᶜ Z) :
    exc (c.down (X ⊔ s.F.K (s.probe σ))) Z = s.F.jets (s.probe σ) X Z := by
  have k := c.off_new (s.F.on_K (s.probe σ)); have p := s.profile_testElement σ; have w := s.ell_mul_self_le_mu.trans s.μ_le_width; have m := s.share_pos.ne'
  have z' : On c.newᶜ Z := by sites
  have rank {X : L.Sub Unit} (x : On c.newᶜ X) (l : s.F.K (s.probe σ) ≤ X) : rk (c.down X) = (rk X - rk (s.F.K (s.probe σ))) / s.share := by
    simp [c.rk_down x, rk_T_sq_eq_share, rk_inf_T s.F p s.mass_testElement w l]
  have e : Z = c.down (Z ⊔ s.F.K (s.probe σ)) := s.F.eq_of_le ((c.down_off z).ge.trans (c.down_mono le_sup_left)) <| by
    have := s.share_mul_jets σ Z ⊥
    rw [s.F.jets_off_bot p (by simp [s.ℓ_pos.ne']) (by simpa) (by sites), bot_sup_eq, exc] at this
    rw [rank ((On _).sup z' k) le_sup_right, ← this, mul_div_cancel_left₀ _ m]
  conv_lhs => rw [e]
  rw [excess_eq_rank_sub_rank_inf₂, ← c.down_inf (by simp), rank ((On _).sup x k) le_sup_right, rank (by in_class) (by simp), ← sub_div, sub_sub_sub_cancel_right, ← excess_eq_rank_sub_rank_inf₂,
    ← share_mul_jets, mul_div_cancel_left₀ _ m]
  simpa using s.F.sup_K_jets (φ := s.probe σ) (U := X) (A := Z)

structure Frame (S : Set Site) where
  R : Partition L (Fin s.n)
  c : Cancel s.F.sites ⊥ (s.F.T (s.ℓ * s.ℓ))
  sites_le : s.F.sites ⊆ S
  rk_R (i) : rk (R i) = (s.n : ℝ)⁻¹
  neutral_R : R.In Neutral
  neutral_c : c.In Neutral
  on_R : R.In (On (S ∪ c.new)ᶜ)
  disjoint : Disjoint c.new S

theorem nonempty_frame [HasCopies L] (k : S.Countable) (l : s.F.sites ⊆ S) : Nonempty (s.Frame S) := by
  obtain ⟨c, n, d⟩ := (Integers.rich (F := constants L) le_rfl).exists_cancel (old _).bot (s.F.neutral_T (s.ℓ * s.ℓ))
    (bot_lt_iff_ne_bot.2 fun e => s.share_pos.ne (by rw [← rk_T_sq_eq_share, e, rk_bot])) s.F.countable (On _).bot (s.F.on_T _) k
  obtain ⟨R, r, m, o⟩ := exists_neutral_partition (L := L) (p := fun _ : Fin s.n => (s.n : ℝ)⁻¹) (by simp) (by simp [s.n_pos.ne']) (k.union c.countable)
  exact ⟨R, c, l, r, m, n, o, d⟩

namespace Frame
variable {s} (f : s.Frame S)

def stack (U : L.Sub Unit) : L.Sub Unit := f.R.mix (s.chain U ·)
def value (U : L.Sub Unit) (σ : Posn) : L.Sub Unit := f.c.down (f.stack U ⊔ s.F.K (s.probe σ))

theorem value_mono (l : U ≤ V) : f.value U σ ≤ f.value V σ := by unfold value stack chain; gcongr

theorem _root_.RankTwoForms.Arithmetic.Stepanov.LayerParameters₂.on_chain (l : s.F.sites ⊆ T) (u : On T U) (i) : On T (s.chain U i) :=
  s.chain_mem u (fun w => by sites [s.F.on_T w]) (fun ξ i => by sites [s.F.on_K (s.layerStrip ξ i)]) i

theorem off (z : On S Z) : f.R.Off Z := f.on_R.off_compl (On.inl z)

theorem off_stack (u : On S U) : On f.c.newᶜ (f.stack U) :=
  Partition.In.mix (fun i => by sites [f.on_R i]) fun i => by sites [on_chain f.sites_le u i, f.disjoint]

theorem on_value (l : s.F.sites ⊆ T) (k : Sᶜ ⊆ T) (u : On T U) : On T (f.value U σ) :=
  f.c.on_down_of_subset ((On _).sup (Partition.In.mix (fun i => by sites [f.on_R i]) (on_chain l u ·)) (by sites [s.F.on_K (s.probe σ)])) l (by sites [f.disjoint])

theorem perm_value {g : Equiv.Perm Site} (l : s.F.sites ⊆ T) (k : Sᶜ ⊆ T) (h : ∀ x ∈ T, g x = x) : perm g (f.value U σ) = f.value (perm g U) σ := by
  have fixed {X : L.Sub Unit} (o : On s.F.sites X) := On.fixed o fun x m => h x (l m)
  rw [value, f.c.perm_down fun x m => h x (Set.union_subset l (f.disjoint.subset_compl_right.trans k) m)]
  simp [value, stack, f.on_R.perm_mix fun x m => h x (k fun n => m (.inl n)), chain, fixed]

theorem excess_value_eq_mean (u : On S U) (z : On S Z) (o : On s.F.sitesᶜ Z) : exc (f.value U σ) Z = s.mean σ U Z := by
  rw [value, s.excess_down_eq_jets _ (f.off_stack u) (by sites [f.disjoint]), mean, sum_range, sum_div]
  refine mul_left_cancel₀ s.share_pos.ne' ?_
  rw [share_mul_jets, stack, f.R.excess_mix_left (fun i => f.off (on_chain f.sites_le u i)) (f.off ((On _).sup z (by sites [f.sites_le, s.F.on_K (s.probe σ)]))), mul_sum]
  exact sum_congr rfl fun i _ => by rw [f.rk_R, ← share_mul_jets]; ring

theorem rk_value (u : On S U) : rk (f.value U σ) = s.mean σ U ⊥ := by rw [← f.excess_value_eq_mean u (On _).bot (On _).bot, excess_bot₂]

theorem stack_mem {P : SubField L} (k : Θ.field ≤ P) (u : P U) : P (f.stack U) :=
  Partition.In.mix (P := P.toClass) (fun i => k (Θ.constants_le (f.neutral_R i))) fun i => s.chain_mem u (fun _ => k (s.F.T_mem _)) (fun _ _ => k (s.F.K_mem _)) i

theorem isBundle_stack (u : Bdl U) : Bdl (f.stack U) := f.neutral_R.bdl_mixture (s.bdl_chain_of_bdl u ·)

theorem bdl_value_of_bdl (u : Bdl U) : Bdl (f.value U σ) := f.c.down_mem_class f.neutral_c Bdl.bot (Bdl.sup (f.isBundle_stack u) (by simp))

theorem ht_stack_le {H : ℝ} (u : Bdl U) (o : On S U) (h : ∀ ξ ≤ 2, ∀ i ≤ s.n, ht (s.F.K (s.layerStrip ξ i)) ≤ H) : ht (f.stack U) ≤ ht U + 2 * H := by
  rw [stack, f.neutral_R.ht_mix (s.bdl_chain_of_bdl u ·) fun i => f.off (on_chain f.sites_le o i)]
  refine (sum_le_card_nsmul _ _ ((s.n : ℝ)⁻¹ * (ht U + 2 * H)) fun i _ => ?_).trans (by simp [s.n_pos.ne'])
  grw [f.rk_R, s.ht_chain_le u, h _ zero_le_two _ le_rfl, h _ le_rfl _ i.2.le, add_assoc, two_mul]

theorem ht_value_le (u : Bdl U) (o : On S U) : ht (f.value U σ) ≤ (ht (f.stack U) + ht (s.F.K (s.probe σ) ⊓ s.F.T s.μ)) / s.share := by
  have k := Bdl.inf (s.bdl_K_testElement σ) (s.F.bundle_T s.μ)
  have l : f.stack U ≤ s.F.T s.μ := Finset.sup_le fun (i : Fin s.n) _ => inf_le_left.trans (s.chain_le U i)
  have e : f.value U σ = f.c.down (f.stack U ⊔ s.F.K (s.probe σ) ⊓ s.F.T s.μ) := by
    rw [← f.c.down_inf_source, ← sup_inf_assoc_of_le _ l, inf_assoc, (inf_eq_right (a := s.F.T s.μ)).2 (by simpa using s.F.T_mono s.ell_mul_self_le_mu), f.c.down_inf_source, value]
  have := s.share_pos
  grw [e, f.c.ht_down_le f.neutral_c Neutral.bot (Bdl.sup (f.isBundle_stack u) k) ((On _).sup (f.off_stack o) (f.c.off_new ((On _).inf (by simp) (by simp)))),
    rk_T_sq_eq_share, rk_bot, sub_zero, ht_sup_le (f.isBundle_stack u) k]

end Frame
end RankTwoForms.Arithmetic.Stepanov.LayerParameters₂
