import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.NearlyConstantJets.CellIdeals

noncomputable section
namespace SteinbergRankThree.Descent.Tower.Steady
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor
open RankTwoForms (SubsystemClass subsystemClassMk Spot)
open RankTwoForms.SubsystemClass

variable {Ω Ω' L : Lin} [Tensor Ω] [Tensor Ω'] [Tensor L] {k F : SubField Ω'} (ψ : Spot k F L) {U : Set Site} {A A' C C' N D : Ω'.Sub Unit}

def stray (A C : Ω'.Sub Unit) : ℝ := exc ⊤ A * ψ.share (subsystemClassMk C ⊤ A) + rk A - rk C

theorem stray_perm (g) : stray ψ (perm g A) (perm g C) = stray ψ A C := by
  have := RankTwoForms.subsystemClassMk_perm g C ⊤ A
  simp_all [stray, excess_eq_rank_sub_rank_inf₂]

theorem mul_share (c : k C) (n : k N) (a : F A) (l : C ≤ N) (oc : On ψ.sitesᶜ C) (on : On ψ.sitesᶜ N) (oa : On ψ.sitesᶜ A) :
    exc N A * ψ.share (subsystemClassMk C N A) = exc (ψ C) (ψ (N ⊓ A)) := by
  obtain p | p := (exc_nonneg N A).eq_or_lt
  · rw [← p, zero_mul]
    exact (exc_nonneg ..).antisymm ((excess_mono₃ (ψ.value_mono (ψ.le c) (ψ.le n) oc on l) le_rfl).trans (by rw [ψ.excess_value_inf_eq_excess n a on oa, p]))
  · exact ψ.mul_share (over_subsystemClassMk.2 ⟨c, l, n, a, p⟩) oc on oa

structure IsCopy (φ : Spot k F L) (U : Set Site) : Prop where
  off : Disjoint φ.sites U
  mul_share {C N A : Ω'.Sub Unit} : k C → k N → F A → C ≤ N → On U C → On U N → On U A → exc N A * ψ.share (subsystemClassMk C N A) = exc (φ C) (φ (N ⊓ A))

variable {ψ} in
theorem IsCopy.stray_eq {φ} (h : IsCopy ψ φ U) (a : F A) (c : k C) (oa : On U A) (oc : On U C) : stray ψ A C = exc (φ A) (φ C) := by
  have := h.off
  rw [stray, h.mul_share c (Class.top _) a le_top oc (Class.top _) oa, top_inf_eq, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, φ.rk_spec a (by sites), φ.rk_spec (ψ.le c) (by sites), inf_comm]
  ring

theorem exists_off (u : U.Countable) : ∃ φ : Spot k F L, Disjoint φ.sites U ∧ IsCopy ψ φ U := by
  obtain ⟨φ, d, -, h⟩ := ψ.exists_copy u
  refine ⟨φ, d, d, fun {C N A} c n a l oc on oa => ?_⟩
  rw [← mul_share φ c n a l (by sites) (by sites) (by sites)]
  obtain p | p := (exc_nonneg N A).eq_or_lt
  · simp [← p]
  · rw [h _ (over_subsystemClassMk.2 ⟨c, l, n, a, p⟩)]

theorem stray_nonneg (a : F A) (c : k C) : 0 ≤ stray ψ A C := by
  obtain ⟨U, u, oa, oc, -⟩ := exists_sites A C C
  obtain ⟨φ, -, h⟩ := exists_off ψ u
  exact h.stray_eq a c oa oc ▸ exc_nonneg ..

theorem stray_anti (a : F A) (c : k C) (c' : k C') (l : C ≤ C') : stray ψ A C' ≤ stray ψ A C := by
  obtain ⟨U, u, oa, oc, oc'⟩ := exists_sites A C C'
  obtain ⟨φ, d, h⟩ := exists_off ψ u
  rw [h.stray_eq a c oa oc, h.stray_eq a c' oa oc']
  exact excess_mono₃ le_rfl (φ.value_mono (ψ.le c) (ψ.le c') (by sites) (by sites) l)

theorem stray_bot : stray ψ ⊥ ⊥ = 0 := by
  obtain ⟨φ, -, h⟩ := exists_off ψ Set.countable_empty
  exact (h.stray_eq (Class.bot _) (Class.bot _) (Class.bot _) (Class.bot _)).trans (excess_eq_zero₂.2 le_rfl)

theorem stray_sup (a : F A) (a' : F A') (c : k C) (c' : k C') (i : Indep A A') : stray ψ (A ⊔ A') (C ⊔ C') ≤ stray ψ A C + stray ψ A' C' := by
  obtain ⟨U, u, oa, oc, -⟩ := exists_sites A C C
  obtain ⟨V, v, oa', oc', -⟩ := exists_sites A' C' C'
  obtain ⟨φ, d, h⟩ := exists_off ψ (u.union v)
  have s := Class.sup _ c c'
  rw [h.stray_eq a c (by sites) (by sites), h.stray_eq a' c' (by sites) (by sites),
    h.stray_eq (Class.sup _ a a') s (by sites) (by sites), φ.map_sup_of_indep a a' (by sites) (by sites) i]
  exact (excess_sup_le₂ ..).trans (add_le_add (excess_mono₃ le_rfl (φ.value_mono (ψ.le c) (ψ.le s) (by sites) (by sites) le_sup_left))
    (excess_mono₃ le_rfl (φ.value_mono (ψ.le c') (ψ.le s) (by sites) (by sites) le_sup_right)))

theorem mul_share_le (a : F A) (c : k C) (n : k N) :
    exc N A * ψ.share (subsystemClassMk (N ⊓ C) N A) ≤ rk (N ⊓ C) - rk (N ⊓ A) + min (rk N) (stray ψ A C) := by
  obtain ⟨U, u, oa, oc, on⟩ := exists_sites A C N
  obtain ⟨φ, d, h⟩ := exists_off ψ u
  have fn := ψ.le n; have x := Class.inf _ fn a; have y := Class.inf _ n c
  have sub := φ.value_mono x fn (by sites) (by sites) inf_le_left
  have q : φ (N ⊓ C) ⊓ φ (N ⊓ A) = φ (N ⊓ A) ⊓ φ C := by
    rw [show φ (N ⊓ C) = φ N ⊓ φ C by rw [φ.const y (by sites), φ.const n (by sites), φ.const c (by sites), φ.base.map_inf n c]]
    exact le_antisymm (by order) (by order)
  have le := excess_mono₃ (φ.value_mono x a (by sites) (by sites) inf_le_right) (le_refl (φ C))
  rw [excess_eq_rank_sub_rank_inf₂, φ.rk_spec x (by sites)] at le
  rw [h.mul_share y n a inf_le_left (by sites) on oa, h.stray_eq a c oa oc, excess_eq_rank_sub_rank_inf₂, q, φ.rk_spec (ψ.le y) (by sites), ← sub_le_iff_le_add']
  exact le_min (by linarith [rk_nonneg (φ (N ⊓ A) ⊓ φ C), rk_mono (inf_le_left : N ⊓ A ≤ N)]) (by linarith)

theorem stray_le {V} (u : (U ∪ V).Countable) (d : Disjoint U V) (a : F A) (a' : F A') (c : k C) (oa : On V A) (oc : On V C) (oa' : On U A') (oc' : On U C')
    (on : On U N) (od : On (U ∪ V) D) (x : (subsystemClassMk C' N A').Over k F) (kd : k D) (dn : D ≤ N) (an : A' ≤ N) (box : D ≤ C' ⊔ C) (le : A ⊓ N ≤ D ⊔ A') :
    stray ψ A C ≤ (subsystemClassMk D N A').share - ψ.share (subsystemClassMk D N A') + ψ.share (subsystemClassMk C' N A') := by
  obtain ⟨φ, off, h⟩ := exists_off ψ u
  obtain ⟨c', cn, n, -, p⟩ := over_subsystemClassMk.1 x
  have fd := ψ.le kd; have fc := ψ.le c; have fc' := ψ.le c'
  have e₁ := h.mul_share kd n a' dn od (by sites) (by sites)
  have e₂ := h.mul_share c' n a' cn (by sites) (by sites) (by sites)
  have e₃ := φ.excess_value_inf_sup_eq_mul ⟨a, fc, ψ.le n, a'⟩ ⟨by sites, by sites⟩ oa oc (by sites) (by sites) an
  have sup {X} (x : F X) (o : On (U ∪ V) X) : φ X ⊔ φ A' ≤ φ (X ⊔ A') := sup_le (φ.value_mono x (Class.sup _ x a') (by sites) (by sites) le_sup_left)
    (φ.value_mono a' (Class.sup _ x a') (by sites) (by sites) le_sup_right)
  replace le := φ.value_mono (Class.inf _ a (ψ.le n)) (Class.sup _ fd a') (by sites) (by sites) le
  replace box := φ.value_mono fd (Class.sup _ fc' fc) (by sites) (by sites) box
  rw [φ.map_sup_of_indep fc' fc (by sites) (by sites) (by sites)] at box
  have s := sup fc (by sites)
  have l₁ : exc (φ (A ⊓ N)) (φ D ⊔ φ A') ≤ exc D A' - exc (φ D) (φ A') := (excess_mono₃ le le_rfl).trans <| by
    rw [excess_eq_rank_sub_rank_inf₂, inf_eq_right.2 (sup fd od), φ.rk_spec (Class.sup _ fd a') (by sites), exc, exc, φ.rk_spec a' (by sites)]; simp
  have l₂ : exc (φ D ⊔ φ A') (φ (C ⊔ A')) ≤ exc (φ C') (φ A') :=
    (excess_mono₃ (c := φ C' ⊔ φ (C ⊔ A')) (by order) (by order)).trans (excess_sup_right_le _ (φ A') _)
  rw [inf_eq_right.2 an] at e₁ e₂
  rw [h.stray_eq a c (by sites) (by sites), share_subsys]
  refine le_of_mul_le_mul_right ?_ p
  linarith [excess_triangle₄ (φ (A ⊓ N)) (φ D ⊔ φ A') (φ (C ⊔ A')), div_mul_cancel₀ (exc D A') p.ne']

variable [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {T T' : Frame Ω G P} {α γ δ φ : Profile G}

theorem Frozen.stray_le (z : Frozen k F v) (m : T ∈ v.frames) (m' : T' ∈ v.frames) (d : Disjoint T'.sites T.sites) (f : S.Fits T' γ) (n : γ ≠ 0) {Δ}
    (c : v.const Δ) (o : On (T'.sites ∪ T.sites) Δ) (box : Δ ≤ T'.box T v.pt δ α) (le : T'.space ⊓ T.K v.pt φ ≤ Δ ⊔ T'.K v.pt γ ⊓ T.space) :
    letI X := subsystemClassMk (z.lift Δ) (z.lift T'.space) (z.lift (T'.K v.pt γ))
    stray ψ (z.lift (T.K v.pt φ)) (z.value (T.K v.pt α)) ≤ X.share - ψ.share X + ψ.share (z.cell T' δ γ) := by
  have a := v.field_K m; have a' := v.field_K m'; have fd := v.const_le c; have s := v.const_space m'; have fs := v.const_le s
  rw [← z.agree c, ← z.agree s]
  refine Steady.stray_le ψ (T'.countable.union T.countable) d (z.field (a _)) (z.field (a' _)) (z.const (a _)) (z.on_lift m _) (z.on_value m _) (z.on_lift m' _)
    (z.on_value m' _) (z.on_space m') (z.value.toPPoint.on fd o) (z.over_cell m' f n δ) (z.const fd)
    (z.value.mono fd fs (box.trans (sup_le (inf_le_of_left_le (T'.K_le ..)) inf_le_left))) (z.agree s ▸ z.lift.mono (a' _) fs (T'.K_le ..)) ?_ ?_
  · rw [← z.value.map_sup (a' _) (a _)]
    exact z.value.mono fd (Class.sup _ (a' _) (a _)) (box.trans (sup_le_sup inf_le_left inf_le_right))
  · rw [z.agree c, z.agree s, ← z.lift.map_inf (a _) fs, ← z.lift.map_sup fd (a' _)]
    exact z.lift.mono (Class.inf _ (a _) fs) (Class.sup _ fd (a' _)) (by grw [inf_comm, le, inf_le_left])

end SteinbergRankThree.Descent.Tower.Steady
