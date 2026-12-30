import Gln.GaussianModel.RationalPoints.Smearing.Remainder
import Gln.GaussianModel.RationalPoints.ProfileCalculus.Kernels
import Gln.GaussianModel.Foundations.Flag.CompleteLattice

noncomputable section
namespace GaussianFoundations.Points.Smear
open Lin.Sub Sheaf Rules Filter Topology MeasureTheory GaussianFoundations.Flow
open scoped Pointwise

structure Bump (Z : Flow) where
  toFun : Z → ℝ
  profile : IsProfile toFun
  mass : ∫ z, toFun z = 1

variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] (c : Curve L Z) (ψ : Bump Z)
  {X Y : L.Sub ι} {w : ℕ}

instance : CoeFun (Bump Z) fun _ => Z → ℝ := ⟨Bump.toFun⟩

theorem exists_disjoint_shift {φ ψ : Z → ℝ} (p : IsProfile φ) (q : IsProfile ψ) : ∃ u, φ ⊔ Z.shift u ψ = φ + Z.shift u ψ := by
  obtain ⟨t, h⟩ := ((IsCompact.inv q.3).mul p.3).bddAbove_image Z.continuous_pos.continuousOn
  refine ⟨Z.real (t + 1), funext fun z => ?_⟩
  by_cases a : φ z = 0
  · simp [a, Flow.shift, q.1]
  by_cases b : ψ (z * (Z.real (t + 1))⁻¹) = 0
  · simp [b, Flow.shift, p.1]
  have := h ⟨_, Set.mul_mem_mul (Set.inv_mem_inv.2 (subset_tsupport _ b)) (subset_tsupport _ a), rfl⟩
  simp at this; linarith

theorem exists_rem (p : 0 < w) : ∃ ρ, IsRem (c.K w ψ) ρ := by
  obtain ⟨w, rfl⟩ := Nat.exists_eq_add_one.2 p
  have l : (1 : ℝ) ≤ (w + 1 : ℕ) := by simp
  have z := c.rk_K_inf_T ψ.profile l
  rw [ψ.mass, sub_self, max_self, inf_comm] at z
  have : IsCompl (c.σ.T (w + 1) 1) (c.K (w + 1) ψ) := .of_eq (rk_eq_zero.1 z) (rk_eq_card.1 (by
    simpa [z, c.σ.rk_T zero_le_one l, c.rk_K ψ.profile, ψ.mass, add_comm] using rk_sup_add_inf (c.σ.T (w + 1) 1) (c.K (w + 1) ψ)))
  rw [← Nat.cast_one (R := ℝ), c.σ.T_nat p] at this
  refine exists_isRem ?_
  convert this using 2; rw [Mat.widen]; congr 1; ext a; simp

theorem rk_le_mul_rem (p : 0 < w) {U : L.Sub (Fin w × ι)} (h : c.C U) : rk U ≤ w * rk (rem (c.K w ψ) U) := by
  have (n : ℕ) : ∃ φ : Z → ℝ, IsProfile φ ∧ ∫ z, φ z = n ∧ exc U ((c.K w φ).left ι) ≤ n * exc U ((c.K w ψ).left ι) := by
    induction n with
    | zero => exact ⟨0, ⟨by simp, integrable_zero .., .zero⟩, by simp, by simp [excess_eq_zero₂.2 le_top]⟩
    | succ n ih =>
      obtain ⟨φ, q, m, l⟩ := ih
      obtain ⟨u, e⟩ := exists_disjoint_shift q ψ.profile
      have s := ψ.profile.shift u
      have t : exc U ((c.K w (Z.shift u ψ)).left ι) = exc U ((c.K w ψ).left ι) := by
        rw [← (c.tr u).exc_apply_apply (c.alg_of_const h) (c.Alg.left (c.alg_K w ψ)), c.tr_const h, PHom.map_left _ (c.alg_K w ψ), c.K_shift ψ.profile]
      refine ⟨_, q.sup s, by rw [e, integral_add' q.2 s.2]; simp [m, ψ.mass], ?_⟩
      rw [c.K_sup q s, show (c.K w φ ⊓ c.K w (Z.shift u ψ)).left ι = (c.K w φ).left ι ⊓ (c.K w (Z.shift u ψ)).left ι by ext; simp [forall_and]]
      grw [excess_inf_le₂, t, l]; simp [add_mul]
  obtain ⟨φ, q, m, l⟩ := this w
  obtain ⟨ρ, r⟩ := exists_rem c ψ p
  have z : c.K w φ = ⊥ := rk_eq_zero.1 (by simp [c.rk_K q, m])
  simpa [z, r.rk_rem] using l

def Dom : Class L := (c.Alg ⊓ On c.σ.sitesᶜ) ⊓ Bdl

def part (w : ℕ) (Y : L.Sub ι) : L.Sub ι := rem (c.K w ψ) (c.σ.Γ w (sheaf Y))

variable {c}

theorem dom_sheaf (h : Dom c Y) : c.σ.Dom (sheaf Y) := c.σ.dom_sheaf (c.reg_of_alg h.1.1) h.1.2

abbrev axis (f : Frame c) : Axis c := ⟨f, 1⟩

@[simp] theorem axis_sites (f : Frame c) : (axis f).sites = c.σ.sites ∪ f.S := by simp [Axis.sites_eq, Axis.σ, Axis.S, axis]
@[simp] theorem axis_S (f : Frame c) : (axis f).S = f.S := by simp [Axis.S, axis]
@[simp] theorem axis_Φ (f : Frame c) : (axis f).Φ = f.Φ := perm_one _
@[simp] theorem axis_width (f : Frame c) : (axis f).width = f.k := rfl
theorem axis_K (f : Frame c) : (axis f).K ψ = pack f.Φ (c.K f.k ψ) := ((axis f).K_eq ψ.profile).trans (perm_one _)

theorem axis_Γ {f : Frame c} (h : (axis f).Off Y) (b : Bdl Y) : (axis f).Γ Y = (axis f).put (c.σ.Γ f.k (sheaf Y)) := by
  rw [(axis f).sections_eq_factorSubspace h b]; congr 1
  exact (c.σ.copy_Γ_of_fixed (lies_sheaf (on_univ Y)) fun _ _ => rfl).trans (perm_one _)

theorem rk_part (h : Dom c Y) (p : 0 < w) : rk (part c ψ w Y) = h0 ⊥ Y w - h0 ⊥ Y (w - 1) := by
  obtain ⟨ρ, r⟩ := exists_rem c ψ p
  obtain ⟨S, s, o⟩ := exists_on Y
  obtain ⟨f, rfl, d⟩ := Rules.exists_frame c p s
  have off : (axis f).Off Y := ⟨h.1.1, by simpa using On.inter h.1.2 (On.compl o d)⟩
  have a := Axis.rk_Γ_K _ off ψ.profile.profile le_rfl
  rw [Axis.T_width, inf_top_eq, axis_K, axis_Γ off h.2, mass, ψ.mass, ← axis_Φ, ← Axis.place_left_eq_pack, ← Axis.place_inf₂, Axis.rank_place] at a
  · rw [part, r.rk_rem, excess_eq_rank_sub_rank_inf₂, c.σ.rk_Γ (dom_sheaf h), H0_bot_sheaf h.2, a, axis_width]
  · rw [axis_S]
    exact (On f.Sᶜ).inf (On.compl (c.σ.on_Γ (lies_sheaf o)) (f.disjoint.union_right d)) ((On f.Sᶜ).left (f.off (c.on_K f.k ψ)))

theorem rk_part_le (h : Dom c Y) (p : 0 < w) : rk (part c ψ w Y) ≤ rk Y := by
  simpa [rk_part ψ h p, add_comm] using h0_le_add (isSubbundlePair_bot h.2) (sub_le_self (w : ℝ) zero_le_one)

theorem le_rk_part_map (h : Dom c Y) (p : 0 < w) (f : Mat ι κ) : rk (Y.map f) - ht Y / w ≤ rk ((part c ψ w Y).map f) := by
  obtain ⟨ρ, r⟩ := exists_rem c ψ p
  have a := (c.σ.le_rk_map_Γ f (dom_sheaf h) le_rfl w.cast_nonneg).trans (rk_le_mul_rem c ψ p (Class.map _ (c.σ.const_Γ ..)))
  rw [r.rem_map, H1_bot_sheaf h.2, show sat (sheaf Y) = Y by simp [h.2]] at a
  rw [sub_le_comm, le_div_iff₀ (by positivity), part]; linarith [h1_le_ht (isSubbundlePair_bot h.2) le_rfl]

theorem le_rk_part (h : Dom c Y) (p : 0 < w) : rk Y - ht Y / w ≤ rk (part c ψ w Y) := by simpa using le_rk_part_map ψ h p (1 : Mat ι ι)

theorem part_mono {w' : ℕ} (p : 0 < w) (l : w ≤ w') : part c ψ w Y ≤ part c ψ w' Y := fun y m => by
  obtain ⟨a, ha, b, hb, e⟩ := mem_sup.1 m
  rw [← c.σ.comap_widen l] at ha; rw [← c.comap_widen_K l] at hb
  refine mem_sup.2 ⟨_, ha, ((Mat.widen l).left ι).app b, by simpa using hb, ?_⟩
  rw [← map_add, e]; ext q; by_cases z : q.1.1 = 0 <;> simp [z, p]

variable (c) in
def whole (Y : L.Sub ι) : L.Sub ι := limUnder atTop (part c ψ · Y)

theorem tendsto_part (Y : L.Sub ι) : Tendsto (part c ψ · Y) atTop (𝓝 (whole c ψ Y)) := tendsto_nhds_limUnder <|
  (Flag.exists_tendsto (Y := fun w => part c ψ (w + 1) Y) (.inl fun _ _ l => part_mono ψ (by simp) (by simpa))).imp fun _ =>
    (tendsto_add_atTop_iff_nat (f := (part c ψ · Y)) 1).1

theorem part_le (p : 0 < w) : part c ψ w Y ≤ whole c ψ Y := ge_of_tendsto (tendsto_part ψ Y) ((eventually_ge_atTop w).mono fun _ => part_mono ψ p)

theorem le_rk_whole_map (h : Dom c Y) (f : Mat ι κ) : rk (Y.map f) ≤ rk ((whole c ψ Y).map f) := by
  simpa using le_of_tendsto_of_tendsto ((tendsto_const_div_atTop_nhds_zero_nat (ht Y)).const_sub _)
    ((continuous_rk.tendsto _).comp (tendsto_mapSub f (tendsto_part ψ Y))) ((eventually_gt_atTop 0).mono fun _ p => le_rk_part_map ψ h p f)

theorem rk_whole (h : Dom c Y) : rk (whole c ψ Y) = rk Y :=
  (le_of_tendsto ((continuous_rk.tendsto _).comp (tendsto_part ψ Y)) ((eventually_gt_atTop 0).mono fun _ => rk_part_le ψ h)).antisymm
    (by simpa using le_rk_whole_map ψ h (1 : Mat ι ι))

theorem whole_map_le {X : L.Sub κ} {f : Mat ι κ} (h : Dom c Y) (x : Dom c X) (l : Y.map f ≤ X) : (whole c ψ Y).map f ≤ whole c ψ X := by
  refine le_of_tendsto_of_tendsto (tendsto_mapSub f (tendsto_part ψ Y)) (tendsto_part ψ X) ((eventually_gt_atTop 0).mono fun w p => ?_)
  obtain ⟨ρ, r⟩ := exists_rem c ψ p
  refine (r.rem_map ..).ge.trans (rem_mono (map_le_iff.2 ?_))
  rw [← c.σ.Γ_comap _ _ (dom_sheaf x), ← sheaf_comap f x.2]
  exact c.σ.Γ_mono (dom_sheaf h) (dom_sheaf (Class.comap _ x)) (sheaf_mono (Bdl.comap x.2) (map_le_iff.1 l))

variable (c) in
def emb : PartialRankEmbedding (Dom c) L := embOfMap _ (whole c ψ) (fun h x l => by simpa using whole_map_le (f := 1) ψ h x (by simpa)) (rk_whole ψ)
  fun f _ h => (eq_of_le_of_rk_le (whole_map_le ψ h (Class.map _ h) le_rfl) ((rk_whole ψ (Class.map _ h)).trans_le (le_rk_whole_map ψ h f))).symm

theorem part_le_emb (p : 0 < w) : part c ψ w Y ≤ emb c ψ Y := part_le ψ p

theorem dist_part (h : Dom c Y) (p : 0 < w) : dist (part c ψ w Y) (emb c ψ Y) ≤ ht Y / w := by
  rw [dist_of_le (part_le_emb ψ p), (emb c ψ).rk_eq h]; linarith [le_rk_part ψ h p]

theorem emb_const (h : c.C X) (o : On c.σ.sitesᶜ X) : emb c ψ X = X := by
  refine (eq_of_le_of_rk_le (le_trans (fun x m => ?_) (part_le_emb ψ one_pos)) ((emb c ψ).rk_eq ⟨⟨c.alg_of_const h, o⟩, c.finiteHeight_of_const h⟩).le).symm
  exact mem_sup.2 ⟨_, by simpa [c.σ.Γ_const _ h o] using m, 0, zero_mem _, add_zero ((low 1 ι).app x)⟩

theorem on_emb {S : Set Site} (o : On S Y) : On (c.σ.sites ∪ S) (emb c ψ Y) :=
  On.of_tendsto (tendsto_part ψ Y) (.of_forall fun _ => rem_mem _ (On.inl (c.on_K ..)) (c.σ.on_Γ (lies_sheaf o)))

end GaussianFoundations.Points.Smear
