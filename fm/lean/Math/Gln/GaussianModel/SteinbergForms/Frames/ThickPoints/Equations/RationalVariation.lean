import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.Equations.BoxProduct
import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.IsolatingEquations.Main
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Equations.Sums

namespace SteinbergForms.Variety.Var

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell Isolation
open SteinbergRankThree.Equations (exists_factor)

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} (v : S.Var)
  {T : Frame Ω G P} {E α Θ : Cell G} {B : Ω.Sub Unit}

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
    rw [e, e, SteinbergRankThree.IsEnergyMinimisingPair.excess_preimage_eq_excess_image₃]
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

variable {v} {p : Ω.Sub Unit → ℝ}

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

theorem leaves_K (m : T ∈ v.frames) (f : S.Fits T α) (s : α.star.supp ⊆ S.nhd) (t : Θ.supp ⊆ S.nhd) (i : Margin α.star α Θ) (e : S.IsCell E) :
    E.area * (T.unit * α.area - v.acts E (T.K v.pt α) (T.K v.pt α)) ≤ T.unit * α.area * (Θ ⊓ E).area := by
  obtain ⟨L, m', c, g, f', d⟩ := (v.fresh_mem.and <| (v.fresh_fits t).and <| (v.fresh_fits e.1).and <| (v.fresh_fits f.2).and (v.fresh_disjoint T.countable)).exists
  have o {X : Ω.Sub Unit} (h : On L.sites X) : On T.sitesᶜ X := On.mono h d.subset_compl_right
  have k := v.dom_K m d α
  have h₁ := v.excess_jets_eq_acts m' g k k.2
  have h₂ := v.exc_inf_space_pow_jets_eq m' g k (v.const_space m) (On.mono T.on_space d.subset_compl_left)
  rw [pow_unit] at h₁ h₂
  have z := o (L.on_K v.pt (Θ ⊓ E))
  have l : T.space ⊓ L.space ⊓ (T.K v.pt α ⊔ L.K v.pt (Θ ⊓ E)) ≤ T.K v.pt α ⊓ L.space ⊔ v.jets L E (T.K v.pt α) := by
    have mul := S.le_D_sup (f.star s) (f'.star s) d.symm f v.pt (A := 0) (B := Θ) (by simpa)
    rw [T.K_zero, Frame.D_star] at mul
    have o ψ : Indep T.space (L.K v.pt ψ) := ⟨_, T.on_space, o (L.on_K ..)⟩
    rw [kernel_inf_sup T.on_space (T.on_K v.pt α) (On.compl L.on_space d.symm) z, inf_eq_right.2 (L.K_le ..), inf_eq_right.2 (T.K_le ..), S.K_inf_eq c g,
      (o Θ).inf_sup (o E), v.jets_K m' g m d f' f]
    clear * - mul; order
  have h := excess_mono₃ (le_refl (T.space ⊓ L.space)) l
  rw [Jets.excess_sup_eq_sub₄ _ (_ ⊓ _), sup_eq_left.2 (inf_le_inf_right _ (T.K_le ..)), h₁, h₂, excess_eq_rank_sub_rank_inf₂ (_ ⊓ _), inf_left_idem, ← excess_eq_rank_sub_rank_inf₂,
    excess_inf_sup_of_on_compl₂ T.on_space (T.on_K v.pt α) (o L.on_space) z, S.exc_K f, S.exc_K (g.mono inf_le_right)] at h
  exact le_of_mul_le_mul_left (by linarith) L.unit_pos

end SteinbergForms.Variety.Var

namespace SteinbergForms.Functions.Realisation

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell

variable {G : DimGroup} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn]
  {𝓕 : Functions G Φ E Fn} [IsRich E] (ρ : 𝓕.Realisation)

theorem exists_act_ne {u u' : G} (h : u ∈ interior ρ.S.nhd) (h' : u' ∈ interior ρ.S.nhd) (n : u ≠ u') :
    ∃ B : Fn.Sub Unit, 0 < exc (ρ.v.act u (ρ.emb B)) (ρ.v.act u' (ρ.emb B)) := by
  obtain ⟨U, U', m, m', d⟩ := t2_separation_nhds n
  have near {u : G} {U} (h : u ∈ interior ρ.S.nhd) (m : U ∈ 𝓝 u) : ∀ᶠ α : Cell G in G.thin, (α.about u).supp ⊆ U ∩ ρ.S.nhd := by
    filter_upwards [Cell.thin_support ((continuous_mul_const u).tendsto' 1 u (one_mul u) (inter_mem m (mem_interior_iff_mem_nhds.1 h)))] with α l g x
    simpa using l ((supp_about_eq ..).le x)
  obtain ⟨α, l, l', e⟩ := ((near h m).and ((near h' m').and ρ.S.thin_isCell)).exists
  obtain ⟨B, i⟩ := ρ.exists_fraction (ε := 1 / 8) ((peak_pos.2 e.2).smul ρ.S.bound_pos) e.2 e.1 le_rfl (by norm_num)
  obtain ⟨p, h⟩ := (one_scale α ▸ i 1 Width.pos_one).varies (ρ.mem _) (ρ.v.isVariation_excess u u') fun T m f => by
    have fit {u U} (l : (α.about u).supp ⊆ U ∩ ρ.S.nhd) : ρ.S.Fits T (α.about u) := ⟨f.1, l.trans Set.inter_subset_right, by simpa using f.3⟩
    have r := ρ.S.rk_K ((fit l).sup (fit l')) ρ.v.pt
    rw [T.K_sup, area_sup (disjoint_def.2 fun _ _ x y => d.notMem_of_mem_left (l (mem_supp x)).1 (l' (mem_supp y)).1)] at r
    rw [ρ.v.act_K u m, ρ.v.act_K u' m, T.K_smul, T.K_smul, excess_eq_rank_sub_rank_inf₂, r, ρ.S.rk_K (fit l), area_about, area_about]
    linarith [mul_pos T.unit_pos e.pos]
  exact ⟨_, (div_pos p four_pos).trans_le h⟩

def Varies (c : ℝ) (Y A : Fn.Sub Unit) : Prop := ∀ {t T : Width}, t.Pos → T.Pos → ∀ i, t i ≤ T i →
  ∀ᶠ ψ in G.plateau T, c ≤ ρ.v.acts ψ (ρ.emb (𝓕.act (𝓕.flow t) Y)) (ρ.emb (𝓕.act (𝓕.flow t) A))

theorem exists_varies : ∃ c > 0, ∃ B, ρ.Varies c B B := by
  obtain ⟨Θ, i, e, low⟩ := (frequently_margin.and_eventually (ρ.S.thin_isCell.and (thin_peak_le (w := fun _ => 1 / 4) (by simp)))).exists
  obtain ⟨α, i, a, a'⟩ := (i.and (ρ.S.thin_isCell.and (tendsto_star_thin.eventually ρ.S.thin_isCell))).exists
  obtain ⟨B, h⟩ := ρ.exists_fraction (ε := 1 / 8) ((peak_pos.2 a.2).smul ρ.S.bound_pos) a.2 a.1 le_rfl (by norm_num)
  refine ⟨exc ⊤ B / 4, div_pos (by simpa using (h 1 Width.pos_one).over.pos) four_pos, B, fun {t T} p q j l => eventually_plateau.2 ?_⟩
  filter_upwards [eventually_plateau.1 ((ρ.S.plateau_isCell q).and (plateau_peak q)), plateau_slopes one_pos] with f ⟨c, peak⟩ ⟨_, v⟩
  refine le_trans (by simp) ((h t p).varies (ρ.mem _) (ρ.v.isVariation_acts c) fun L m g => ?_).2
  have k := Variety.Var.leaves_K m g (scale_star t α ▸ (a'.scale p).1) (e.scale p).1 (scale_star t α ▸ i.scale t) c
  have b : G.vol (t • Θ ⊓ T • cube f).peak ≤ G.vol T * (1 / 4) := by
    grw [G.vol_mono (b := T * Pi.mulSingle j (1 / 4)) (peak_nonneg _) fun k => ?_, G.vol_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (G.vol_pos q).le
      rw [DimGroup.vol, Finset.prod_pow, Fintype.prod_pi_mulSingle']; exact pow_le_of_le_one (by norm_num) (by norm_num) G.m_pos.ne'
    obtain rfl | n := eq_or_ne k j
    · exact (peak_mono inf_le_left k).trans (by simpa [peak_scale p] using mul_le_mul l (low k) (peak_nonneg ..) (q k).le)
    · exact (peak_mono inf_le_right k).trans (by simp [peak, n])
  have := G.vol_pos q; have := L.unit_pos; have := (a.scale p).pos
  grw [area_le (_ ⊓ _), b, MeasureTheory.measureReal_mono ((supp_subset inf_le_right).trans ((supp_scale_subset ..).trans (supp_cube_subset f)))
    f.hasCompactSupport.measure_ne_top, v] at k
  refine le_of_mul_le_mul_left ?_ c.pos
  rw [area_scale q] at k ⊢; linarith

end SteinbergForms.Functions.Realisation
