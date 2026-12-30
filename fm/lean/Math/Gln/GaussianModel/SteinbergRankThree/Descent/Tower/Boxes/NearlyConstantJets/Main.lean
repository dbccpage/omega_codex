import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Boxes.NearlyConstantJets.KernelInclusion

noncomputable section
namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Tower.Steady
open RankTwoForms (Fun subsystemClassMk)
variable {G : HaarGroup} {B : Base G} (R : B.Ruling) {s : Set (B.Ω.Sub Unit)} {C D K : B.Ω.Sub Unit} {T : Frame B.Ω G B.P} {α φ : Profile G}

theorem _root_.SteinbergRankThree.Descent.Tower.Steady.exists_powers (Ω : Lin) [Tensor Ω] {p : B.Ω.Sub Unit → B.Ω.Sub Unit → Prop} (c : B.v.const C)
    (k : B.v.field K) (d : B.v.field D) (le : K ≤ D) (bot : p ⊥ ⊥)
    (sup : ∀ g A E, B.v.field A → B.v.field E → p A E → Indep (perm g A) K → p (perm g A ⊔ K) (perm g E ⊔ D)) (m : ℕ) :
    ∃ N A E, (B.v.const N ∧ B.v.field A ∧ B.v.field E) ∧ 
      (∀ j : PartialFieldEmb B.v.field Ω, sys (j N) (j A) = sys (j C) (j K) ^ m ∧ sys (j N) (j E) = sys (j C) (j D) ^ m) ∧ A ≤ E ∧ p A E := by
  induction m with
  | zero => exact ⟨⊤, ⊥, ⊥, ⟨Class.top _, Class.bot _, Class.bot _⟩, by simp [Sys.one_def], le_rfl, bot⟩
  | succ m ih =>
    obtain ⟨N, A, E, ⟨n, a, e⟩, x, l, h⟩ := ih
    obtain ⟨U, u, oc, ok, od⟩ := RankTwoForms.SubsystemClass.exists_sites C K D
    obtain ⟨_, _, _, V, -, apart, on, oa, oe, eq⟩ := (subsystemClassMk N A E).exists_off u
    obtain ⟨g, rfl, rfl, rfl⟩ := RankTwoForms.subsystem_eq_iff.1 eq.symm
    replace h := sup g A E a e h (by sites)
    replace n := SubField.perm_mem _ g n; replace a := SubField.perm_mem _ g a; replace e := SubField.perm_mem _ g e
    refine ⟨_, _, _, ⟨Class.inf _ n c, Class.sup _ a k, Class.sup _ e d⟩, fun j => ?_, sup_le_sup (by simpa) le, h⟩
    have fn := B.v.const_le n; have fc := B.v.const_le c
    have mul {A K} (a : B.v.field (perm g A)) (k : B.v.field K) (oa : On V (perm g A)) (ok : On U K) :
        sys (j (perm g N ⊓ C)) (j (perm g A ⊔ K)) = sys (j N) (j A) * sys (j C) (j K) := by
      rw [j.map_inf fn fc, j.map_sup a k, ← sys_perm g (j N), ← j.map_perm g (by simpa using SubField.perm_mem _ g⁻¹ fn),
        ← j.map_perm g (by simpa using SubField.perm_mem _ g⁻¹ a)]
      exact (Maass.sys_mul (j.toPPoint.on fn on) (j.toPPoint.on a oa) (j.toPPoint.on fc (by sites)) (j.toPPoint.on k (by sites))).symm
    simp only [mul a k oa ok, mul e d oe od, x j, pow_succ, and_self]

theorem Ruling.exists_steady (h : B.v.Ample s) (mem : T ∈ B.v.frames) (fits : B.S.Fits T φ) (inside : α.Inside φ) (c : B.v.const C) (_ : C ≤ T.space)
    (d : B.v.field D) (ge : T.K B.v.pt α ≤ D) (m : ℕ) : ∃ Y ∈ s, ∀ (L : RankTwoForms.Ground) (f : R.ground.Hom L) u, Tendsto u (hyperfilter ℕ) atTop →
      ∃ N A A' : ℕ → (Fun L.k).Sub Unit, (fun n => sys (N n) (A n)) = R.lift f u (sys C (T.K B.v.pt φ)) ^ m ∧
        (fun n => sys (N n) (A' n)) = R.lift f u (sys C D) ^ m ∧ A ≤ A' ∧ Tower.Steady L u (Fun.map f.emb (R.emb Y)) N A A' := by
  obtain ⟨Y, y, lim⟩ := tendsto_stray R h mem fits inside
  refine ⟨Y, y, fun L f u top => ?_⟩
  have k := B.v.field_K mem
  obtain ⟨N, A, E, ⟨n, a, e⟩, x, le, small⟩ := exists_powers (Fun L.k) (p := fun A E => ∀ ξ I, Tower.Closes L u (Fun.map f.emb (R.emb Y)) ξ I →
      Tendsto (fun n => stray ((L.upow _).S.exact ξ (I n)) ((flowed R f (u n)).lift A) ((flowed R f (u n)).value E)) (hyperfilter ℕ) (𝓝 0))
    c (k φ) d ((T.K_anti _ inside.le).trans ge) (fun _ _ _ => by simp [stray_bot]) (fun g A E a e ih i ξ I h => by
      have a' := SubField.perm_mem _ g a; have e' := SubField.perm_mem _ g e
      refine squeeze_zero (fun n => stray_nonneg _ (Frozen.field _ (Class.sup _ a' (k _))) (Frozen.const _ (Class.sup _ e' d))) (fun n => ?_)
        (by simpa using (ih ξ I h).add (lim L f u top ξ I h))
      generalize flowed R f (u n) = z
      grw [z.lift.map_sup a' (k _), z.value.map_sup e' d, stray_sup _ (z.field a') (z.field (k _)) (z.const e') (z.const d) (z.lift.toPPoint.indep a' (k _) i),
        z.lift.map_perm g a, z.value.map_perm g e, stray_perm, stray_anti _ (z.field (k φ)) (z.const (k α)) (z.const d) (z.value.mono (k _) d ge)]) m
  have fn := B.v.const_le n; have fc := B.v.const_le c; have ne := Class.inf _ fn e
  rw [lift_sys R f fc (k _), lift_sys R f fc d]
  refine ⟨fun i => scaled R f (u i) N, fun i => scaled R f (u i) A, fun i => scaled R f (u i) E, funext fun _ => (x _).1, funext fun _ => (x _).2,
    fun _ => (scaled R f _).mono a e le, fun ξ I h ε p => ?_⟩
  have : ∀ᶠ t in 𝓝 (0 : ℝ), min (rk N) t ≤ rk N * ε := (rk_nonneg N).eq_or_lt.elim (fun z => by simp [← z])
    fun z => (eventually_le_nhds (mul_pos z p)).mono fun _ => min_le_of_right_le
  filter_upwards [(small ξ I h).eventually this] with i l
  rw [← (scaled R f _).map_inf fn e, L.centre.freeze_subsystemClassMk (field_scaled R f _ ne), ← flowed_lift, ← flowed_lift, ← flowed_value,
    (scaled R f _).exc_apply_apply fn a, (scaled R f _).exc_apply_apply ne a, (scaled R f _).rk_eq fn]
  generalize flowed R f (u i) = z at l ⊢
  have := mul_share_le ((L.upow _).S.exact ξ (I i)) (z.field a) (z.const e) (z.const fn)
  rw [← z.value.map_inf fn e, z.value.rk_eq ne, z.value.rk_eq fn, z.agree n, z.lift.exc_apply_apply fn a, ← z.lift.map_inf fn a,
    z.lift.rk_eq (Class.inf _ fn a)] at this
  grw [this, l, excess_eq_rank_sub_rank_inf₂, inf_assoc, inf_eq_right.2 le]

end SteinbergRankThree.Descent.Base
