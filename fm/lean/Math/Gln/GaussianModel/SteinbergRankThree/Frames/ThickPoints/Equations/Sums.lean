import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.Isotropy
import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.CellDependence
import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.Plateau
import Gln.GaussianModel.SteinbergRankThree.Frames.LeftFractions.Main

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Filter Topology

variable {Ω : Lin} [Tensor Ω] {Y A Y' A' N M B Q : Ω.Sub Unit} {Z : Set Site}

namespace Equations

theorem exists_copy (Y A : Ω.Sub Unit) (c : Z.Countable) : ∃ g, On Zᶜ (perm g Y) ∧ On Zᶜ (perm g A) := by
  obtain ⟨N, B, T, -, d, n, b, e⟩ := (sys Y A).exists_off c
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e.symm
  exact ⟨g, On.mono n d.subset_compl_left, On.mono b d.subset_compl_left⟩

theorem excess_top_sum_eq_mul (a : On Z A) (a' : On Zᶜ A') : exc ⊤ (A ⊔ A') = exc ⊤ A * exc ⊤ A' := by
  rw [← excess_inf_sup_of_on_compl₂ (Class.top _) a (Class.top _) a', inf_idem]

theorem exists_factor {k : SubField Ω} (h : sys N A = sys M B * sys Q ⊥) (c : k Q) :
    ∃ Q' g, k Q' ∧ rk Q' = rk Q ∧ Indep (M ⊓ B) Q' ∧ N ⊓ A = perm g (M ⊓ B ⊓ Q') ∧ N = perm g (M ⊓ Q') := by
  obtain ⟨Z, z, m, b⟩ := Sys.exists_sites M B
  obtain ⟨p, q, o⟩ := exists_copy Q ⊥ z
  rw [← sys_perm p Q, sys_mul m b q o] at h
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 h.symm
  exact ⟨perm p Q, g, k.perm_mem p c, by simp, ⟨Z, Class.inf _ m b, q⟩, by simp [inf_right_comm], rfl⟩

end Equations

namespace Surface.Var
open Equations
variable [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) {E α : Profile G}

section
variable (e : S.IsCell E) (a : v.field A)
include e a

theorem leaves_nonneg (Y) : 0 ≤ v.leaves E Y A := sub_nonneg.2 (v.acts_le_excess e a (Class.top _) le_top)

variable (a' : v.field A') (oY : On Z Y) (oA : On Z A) (oA' : On Zᶜ A')
include a' oY oA oA'

theorem acts_sup_right : v.acts E Y (A ⊔ A') = v.acts E Y A * exc ⊤ A' := by
  simpa only [pow_unit, inf_top_eq] using v.acts_mul e a (N := ⊤) (Class.top _) a' oY oA (Class.top _) oA'

theorem acts_sum_le (oY' : On Zᶜ Y') : v.acts E (Y ⊔ Y') (A ⊔ A') ≤ v.acts E Y A * exc ⊤ A' + v.acts E Y' A' * exc ⊤ A := by
  rw [← v.acts_sup_right e a a' oY oA oA', ← v.acts_sup_right e a' a oY' oA' (by rwa [compl_compl]), sup_comm A']
  exact v.acts_sup_le e (Class.sup _ a a') ..

theorem leaves_sum_le (Y') : v.leaves E (Y ⊔ Y') (A ⊔ A') ≤ v.leaves E Y A * exc ⊤ A' := by
  rw [leaves, leaves, sub_mul, excess_top_sum_eq_mul oA oA', ← v.acts_sup_right e a a' oY oA oA']
  exact sub_le_sub_left (v.acts_mono e (Class.sup _ a a') (Class.sup _ a a') le_sup_left le_rfl) _

end

structure IsVariation (p : Ω.Sub Unit → ℝ) : Prop where
  near {A B : Ω.Sub Unit} : v.field A → v.field B → p A ≤ p B + dist A B
  copy {A : Ω.Sub Unit} (g) : v.field A → p (perm g A) = p A
  preimage {A : Ω.Sub Unit} {f : Ω.Map Unit Unit} : v.field A → v.const f.graph → p (f.preimage A) ≤ p A
  inf {A N : Ω.Sub Unit} : v.field A → v.const N → p (N ⊓ A) ≤ p A
  mul {A Q : Ω.Sub Unit} : v.field A → v.const Q → Indep A Q → p (A ⊓ Q) = p A * rk Q

theorem isVariation_excess (u u' : G) : v.IsVariation fun A => exc (v.act u A) (v.act u' A) where
  near {A B} a b := by
    have := excess_triangle₄ (v.act u A) (v.act u B) (v.act u' A)
    linarith [excess_triangle₄ (v.act u B) (v.act u' B) (v.act u' A), (v.act u).exc_apply_apply a b, (v.act u').exc_apply_apply b a, dist_eq_excess_add_excess A B]
  copy g a := by simp [PartialFieldEmb.map_perm _ g a]
  preimage {A f} a k := by
    have r (X) : f.preimage X = f.graph.relPreimage X := by ext; simp
    have e (u) : v.act u (f.preimage A) = f.preimage (v.act u A) := by rw [r, r, (v.act u).map_relPreimage (v.const_le k) a, v.act_const u k]
    rw [e, e, IsEnergyMinimisingPair.excess_preimage_eq_excess_image₃]
    exact excess_mono₃ (Lin.Map.image_le_iff.2 le_rfl) le_rfl
  inf a n := by
    simp only [PHom.map_inf _ (v.const_le n) a, v.act_const _ n]
    exact (excess_inf_inf ..).trans (by simp)
  mul {A Q} a q := fun ⟨Z, o, o'⟩ => by
    have := excess_inf_sup_of_on_compl₂ ((v.act u).on a o) ((v.act u').on a o) o' (Class.bot _)
    simp only [PHom.map_inf _ a (v.const_le q), v.act_const _ q, sup_bot_eq, excess_bot₂] at this ⊢
    rw [← this, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; congr 2; order

theorem isVariation_acts (e : S.IsCell E) : v.IsVariation fun A => v.acts E A A :=
  have inf {A N : Ω.Sub Unit} (a : v.field A) (n : v.const N) : v.acts E (N ⊓ A) (N ⊓ A) = v.acts E (N ⊓ A) A := by
    have i := v.acts_sup_add_inf e (v.const_le n) a N (N ⊓ A)
    rw [v.acts_const_left e (v.const_le n) n, excess_self₃, inf_left_idem] at i
    linarith [v.acts_nonneg E (N ⊔ N ⊓ A) (N ⊔ A), v.acts_mono e a (v.field.inf (v.const_le n) a) (le_refl (N ⊓ A)) inf_le_right]
  { near {A B} a b := by linarith [v.acts_le_add e a b A B, dist_eq_excess_add_excess A B]
    copy g a := v.acts_perm e a g _
    preimage a k := (v.acts_preimage e a k _).trans_le (v.acts_mono e a a (Lin.Map.image_le_iff.2 le_rfl) le_rfl)
    inf a n := (inf a n).trans_le (v.acts_mono e a a inf_le_right le_rfl)
    mul a q i := by rw [inf_comm, inf a q, ← v.acts_inf_pow e a i i, pow_unit, inf_comm] }

variable {v} {p : Ω.Sub Unit → ℝ} {Φ : Type} [Group Φ] [TopologicalSpace Φ] (R : v.Setting Φ)

theorem Has.varies {w} (i : v.Has (1 / 8) w α (sys ⊤ B)) (b : v.field B) (h : v.IsVariation p)
    (k : ∀ T ∈ v.frames, S.Fits T α → T.unit * α.area / 2 ≤ p (T.K v.pt α)) : 0 < exc ⊤ B ∧ exc ⊤ B / 4 ≤ p B := by
  obtain ⟨T, m, -, f, Q, Q', N, A, N', A', g, q, q', n, n', x, y, c, l, eq, d⟩ := i.into (1 / 4) (by norm_num)
  have pos {Q : Ω.Sub Unit} (n : Q ≠ ⊥) : 0 < rk Q := (rk_nonneg Q).lt_of_ne' (by simpa using n)
  have r : exc N A = T.unit * α.area * rk Q := by simpa [pad, S.exc_K f] using congrArg Sys.rank x
  have r' : exc N A = exc ⊤ B * rk Q' := by simpa [eq] using congrArg Sys.rank y
  obtain ⟨Q₁, g₁, q₁, r₁, i₁, e₁, n₁⟩ := exists_factor x q
  obtain ⟨Q₂, g₂, q₂, r₂, i₂, e₂, -⟩ := exists_factor y q'
  rw [inf_eq_right.2 (T.K_le ..)] at i₁ e₁
  rw [top_inf_eq] at i₂ e₂
  have cN : v.const N := n₁ ▸ v.const.perm_mem _ (Class.inf _ (v.const_space m) q₁)
  have f₁ := v.field.inf (v.field_K m α) (v.const_le q₁)
  have f₂ := v.field.inf b (v.const_le q₂)
  have f₂' : v.field (N' ⊓ A') := e₂ ▸ v.field.perm_mem _ f₂
  have f₃ : v.field (g.preimage (N' ⊓ A')) := Class.HasMap.preimage (v.const_le c) f₂'
  rw [show N ⊓ g.preimage A' = N ⊓ g.preimage (N' ⊓ A') by rw [Lin.Map.preimage_inf, ← inf_assoc, inf_eq_left.2 (Lin.Map.image_le_iff.1 l)]] at d
  have main : p (N ⊓ A) ≤ p (N' ⊓ A') + 1 / 4 * exc N A := by
    grw [h.near (e₁ ▸ v.field.perm_mem _ f₁ : v.field (N ⊓ A)) (v.field.inf (v.const_le cN) f₃), h.inf f₃ cN, h.preimage f₂' c, d]
  rw [e₁, e₂, h.copy _ f₁, h.copy _ f₂, h.mul (v.field_K m α) q₁ i₁, h.mul b q₂ i₂, r₁, r₂] at main
  have : 0 < exc N A := r ▸ mul_pos (mul_pos T.unit_pos (f.isCell i.ne_zero).pos) (pos n)
  have k := mul_le_mul_of_nonneg_right (k T m f) (rk_nonneg Q)
  constructor <;> nlinarith [pos n']

theorem Setting.exists_act_ne {u u' : G} (h : u ∈ interior S.nhd) (h' : u' ∈ interior S.nhd) (n : u ≠ u') :
    ∃ B : Ω.Sub Unit, R.field B ∧ 0 < exc (v.act u B) (v.act u' B) := by
  obtain ⟨U, U', m, m', d⟩ := t2_separation_nhds n
  have near {u : G} {U} (h : u ∈ interior S.nhd) (m : U ∈ 𝓝 u) : ∀ᶠ α : Profile G in plateau G 1, ∀ s : ℝ, tsupport ((s • α).about u) ⊆ U ∩ S.nhd := by
    filter_upwards [plateau_support ((continuous_mul_const u).tendsto' 1 u (one_mul u) (inter_mem m (mem_interior_iff_mem_nhds.1 h)))] with α l s g x
    rw [tsupport_about_eq] at x
    simpa using l (tsupport_smul_subset s α x)
  have := plateau_neBot (G := G) one_pos
  obtain ⟨α, l, l', e⟩ := ((near h m).and ((near h' m').and ((plateau_support S.nhd_mem).and plateau_ne_zero))).exists
  obtain ⟨B, b, i⟩ := R.hasFractions e.2 e.1 le_rfl (1 / 8) (by norm_num)
  have b := R.act.mem (R.Fr 0) b.mem
  obtain ⟨p, h⟩ := (i 0).varies (R.field_le b) (v.isVariation_excess u u') fun T m f => by
    generalize Real.exp 0 = s at f
    have fit {u U} (l : tsupport ((s • α).about u) ⊆ U ∩ S.nhd) : S.Fits T ((s • α).about u) :=
      ⟨f.1, l.trans Set.inter_subset_right, by simpa using f.3⟩
    have z : (s • α).about u ⊓ (s • α).about u' = 0 := by
      ext g
      by_cases x : g ∈ U
      · simp only [inf_apply, image_eq_zero_of_notMem_tsupport fun y => d.notMem_of_mem_left x (l' s y).1]; exact inf_eq_right.2 (Divisor.nonneg ..)
      · simp only [inf_apply, image_eq_zero_of_notMem_tsupport fun y => x (l s y).1]; exact inf_eq_left.2 (Divisor.nonneg ..)
    have a := area_sup_add_inf ((s • α).about u) ((s • α).about u')
    rw [z, area_about, area_about, area_zero, add_zero] at a
    have r := S.rk_sub_rk_K ((fit (l s)).sup (fit (l' s))) v.pt
    have r' := S.rk_sub_rk_K (fit (l s)) v.pt
    rw [T.K_sup, a] at r; rw [area_about] at r'
    rw [v.act_K u m, v.act_K u' m, T.K_smul, T.K_smul, excess_eq_rank_sub_rank_inf₂]; linarith [mul_nonneg T.unit_pos.le (s • α).area_nonneg]
  exact ⟨_, b, by linarith⟩

end Surface.Var
end SteinbergRankThree
