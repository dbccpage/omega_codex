import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Minimisers.RationalQuotients.KernelPullback
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Minimisers.RationalQuotients.FlagPullback
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Minimisers.ConstantSubspace
import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.Basic

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass _root_.SteinbergRankThree.Count Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {ε δ η K : ℝ}
  {A B C Q Q' N Y : Ω.Sub Unit} {U W X : Set Site} {σ D : ℝ → Ω.Sub Unit} {f : Ω.Map Unit Unit} {T : Frame Ω G P} {ψ β : Profile G}

theorem IsNarrow.count (h : v.IsNarrow (η ^ 2) T ψ β U C N D) (i : Includes B Q Q' X f δ v T β) (cell : S.IsCell ψ) (b : β ≠ 0) (k : 1 ≤ K)
    (p : 0 < η) (one : η ≤ 1) (sq : δ ≤ η ^ 2 / 4) (wide : ψ.area ≤ T.width ^ 2) (cW : W.Countable) (sub : U ⊆ W) (d : Disjoint X U)
    (fA : v.field A) (fB : v.field B) (fC : v.field C) (oY : On (X ∪ U)ᶜ Y) (oA : On (X ∪ U)ᶜ A) (wA : On W A) (wB : On W B) (oC : On U C)
    (oQ : On Wᶜ Q') (pos : 0 < exc ⊤ C) (iso : v.Isolates δ T.width ψ β Y A) (mono : Monotone σ) (oσ : ∀ τ, On W (σ τ))
    (keep : v.KeepsShares δ U (A ⊔ B) C σ)
    (holds : ∀ Y', On (X ∪ U)ᶜ Y' → ∫ τ in 0..1, exc Y' (σ τ) ≤ (δ * exc ⊤ A + exc Y' Y) * exc ⊤ (B ⊔ C))
    (own : ∀ {Q Y : Ω.Sub Unit}, v.const Q → On T.sitesᶜ Q → v.const Y →
      (1 - η) * (T.unit * β.area * rk Q) ≤ β.area / T.width ^ 2 * exc (T.space ⊓ Q) Y + exc Y (T.K v.pt β)) :
    ∫ τ in 0..1, exc ⊤ (v.floor (τ * (ψ.area / T.width ^ 2)) (B ⊔ C) ⊓ v.shade ψ τ (A ⊔ B ⊔ C) ⊔ σ (τ / K)) ≤
      (1 + (5 + 10 * K) * η) * exc ⊤ (A ⊔ B ⊔ C) := by
  have four : 4 * δ ≤ η := by nlinarith
  have less : δ ≤ η := by linarith
  have two : 2 * δ ≤ η := by linarith
  have three : 3 * δ ≤ η ^ 2 := by linarith [sq_nonneg η]
  have c := i.countable.union (cW.mono sub)
  have s : T.sites ⊆ X ∪ U := i.subset.trans Set.subset_union_left
  have xC : On Xᶜ C := by sites
  have xA : On Xᶜ A := by sites
  have wC := On.mono oC sub
  have oJ : On (X ∪ U) (f.preimage (B ⊔ C)) := by sites [i.on_map, i.on_kernel]
  have ab : exc ⊤ (A ⊔ B) = exc ⊤ A * exc ⊤ B := by rw [sup_comm, excess_top_sup_eq_mul₂ i.on_kernel xA, mul_comm]
  rw [excess_top_sup_eq_mul₂ (U := Uᶜ) (A := A ⊔ B) (B := C) (by sites [i.on_kernel]) (by sites), ab]
  have iso := iso T i.mem le_rfl ((X ∪ U) \ T.sites) (c.mono Set.sdiff_subset) Set.disjoint_sdiff_right
  rw [Set.union_sdiff_cancel s] at iso
  obtain ⟨C₀, Δ, Y', c₀, cΔ, -, o₀, oΔ, oY', lΔ, size, gen, close, sec, cut⟩ := iso oY oA
  obtain ⟨q, q', cf⟩ := i.const
  have := exc_nonneg ⊤ A; have := exc_nonneg ⊤ B; have := rk_nonneg Q; have := i.pos; have := T.unit_pos; have := β.area_nonneg; have := cell.pos
  have fN : v.field (B ⊔ C) := Class.sup _ fB fC
  have fM : v.field (A ⊔ B ⊔ C) := Class.sup _ (Class.sup _ fA fB) fC
  have j : v.field (f.preimage (B ⊔ C)) := Class.HasMap.preimage (v.const_le cf) fN
  obtain ⟨B₁, l, Y₁, span, kill, small⟩ := h.exists_spanning (t := exc ⊤ A * exc ⊤ B * exc ⊤ C * rk Q') (σ := fun τ => f.preimage (σ τ))
    cell q oC i.on_source d i.mem fC j wide b p one c i.subset pos oJ
    (by grw [inf_right_comm, excess_mono₃ (le_refl (T.space ⊓ Q ⊓ _)) (inf_le_right (a := T.space ⊓ Q)), excess_le_dist₂ (T.space ⊓ Q ⊓ _), i.apart xC, three]
        apply le_of_eq; ring)
    c₀ o₀ (by linear_combination exc ⊤ A * exc ⊤ C * i.rank) i.fits oA oY' oΔ cΔ lΔ size (by grw [gen, less])
    (by grw [← less, ← sec]; exact excess_mono₃ le_rfl (sup_le_sup_left inf_le_left _)) (by grw [cut, less])
    (own (v.const.inf q c₀) (Class.inf _ (On.mono i.on_source fun _ x => x.2) (On.mono o₀ (Set.compl_subset_compl.2 s))))
    ((adjoint f).monotone_u.comp mono)
    (by grw [i.integral_off_le mono oσ oQ (On.mono oY' (by simp)), holds Y' oY', excess_top_sup_eq_mul₂ i.on_kernel xC, close, ← two]
        apply le_of_eq; ring)
    fun Z l c o => by grw [i.keeps keep cW sub (Class.sup _ wA wB) oσ oQ d xA l c o, four]
  have total := (abs_le.1 (Count.scale keep cW sub (Class.sup _ wA wB) oσ q' oQ q' le_rfl (On.mono oQ (Set.compl_subset_compl.2 sub)))).2
  have main := integral_image_le k mono (rises_inf (rises_floor v ψ T.width (B ⊔ C)) (v.monotone_shade cell fM))
    (rises_inf (rises_floor v ψ T.width _) (v.monotone_shade cell j))
    (fun τ => (inf_le_inf (v.floor_preimage_le cf ..) ((v.shade_preimage_le cell fN cf τ).trans <| (adjoint f).monotone_u <|
      v.shade_mono cell fN fM (sup_le_sup_right le_sup_right _) le_rfl)).trans (adjoint f).u_inf.ge) (i.image_le l) Y₁
  have on (τ) : On W (v.floor (τ * (ψ.area / T.width ^ 2)) (B ⊔ C) ⊓ v.shade ψ τ (A ⊔ B ⊔ C) ⊔ σ (τ / K)) :=
    Class.sup _ (Class.inf _ (v.on_floor (Class.sup _ wB wC) _) (v.on_shade cell fM (Class.sup _ (Class.sup _ wA wB) wC) τ)) (oσ _)
  simp only [exc_eq_exc_top_mul_rk (on _) oQ, intervalIntegral.integral_mul_const] at main
  grw [exc_eq_exc_top_mul_rk (Class.sup _ wA wB) oQ, ab, less] at total
  refine le_of_mul_le_mul_right ?_ i.pos
  linear_combination main + small + K * (kill + total + span)

variable (v) [v.Pointed]

theorem exists_count (k : 1 ≤ K) (e : 0 < ε) : ∃ δ > 0,
    ∀ {ψ : Profile G}, S.nhd ∈ 𝓝ˢ (tsupport ψ) → S.nhd ∈ 𝓝ˢ (tsupport ψ.star) → ψ ≠ 0 → ∀ᶠ β in thin G, ∀ᶠ w : ℝ in atTop,
      ∀ {Y A B C : Ω.Sub Unit} {U V V' : Set Site} {σ}, U.Countable → V.Countable → V'.Countable → Disjoint U V → Disjoint (U ∪ V) V' →
        v.field A → v.field B → v.field C → On U Y → On U A → On V B → On V' C → 0 < exc ⊤ (A ⊔ B ⊔ C) →
          v.Isolates δ w ψ β Y A → v.Has δ w β (sys ⊤ B) → v.DegLe (sys ⊤ C) (δ * w) →
            Monotone σ → (∀ τ, On (U ∪ V ∪ V') (σ τ)) → v.KeepsShares δ V' (A ⊔ B) C σ →
              (∀ Y', On (V ∪ V')ᶜ Y' → ∫ τ in 0..1, exc Y' (σ τ) ≤ (δ * exc ⊤ A + exc Y' Y) * exc ⊤ (B ⊔ C)) →
                δ ≤ 1 ∧ ∫ τ in 0..1, exc ⊤ (v.floor (τ * (ψ.area / w ^ 2)) (B ⊔ C) ⊓ v.shade ψ τ (A ⊔ B ⊔ C) ⊔ σ (τ / K)) ≤
                  (1 + ε) * exc ⊤ (A ⊔ B ⊔ C) := by
  obtain ⟨η, p, one, le⟩ : ∃ η > 0, η ≤ 1 ∧ (5 + 10 * K) * η ≤ ε :=
    ⟨min 1 (ε / (5 + 10 * K)), by positivity, inf_le_left, (le_div_iff₀' (by positivity)).1 inf_le_right⟩
  obtain ⟨δ₀, p₀, narrow⟩ := v.exists_isNarrow (pow_pos p 2)
  obtain ⟨δ, z, l₀, sq⟩ : ∃ δ > 0, δ ≤ δ₀ ∧ δ ≤ η ^ 2 / 4 := ⟨min δ₀ (η ^ 2 / 4), by positivity, inf_le_left, inf_le_right⟩
  have less : δ ≤ 1 := by nlinarith
  have star : Tendsto Divisor.star (thin G) (thin G) := Level.thin_bot (G := G) ▸ Level.tendsto_star ⊥
  refine ⟨δ, z, fun {ψ} u u' n => ?_⟩
  filter_upwards [narrow u u' n, S.thin_isCell, star.eventually S.thin_isCell] with β nar b b'
  filter_upwards [nar, v.eventually_le_mul_exc_space_inf_add b b'.small p, (tendsto_pow_atTop two_ne_zero).eventually_ge_atTop ψ.area]
  intro w nar own wide Y A B C U V V' σ cU cV cV' d d' fA fB fC oY oA oB oC _ iso has deg mono oσ keep holds
  obtain ⟨T, Q, Q', f, X, rfl, i, sub, dX, oQ⟩ := exists_includes has z (cU.union cV') cV (by sites) oB
  have dV := dX.mono_right Set.subset_union_right
  obtain ⟨N, D, h⟩ := nar T i.mem rfl cV' (dV.mono_left i.subset) fC oC (deg.mono (mul_le_mul_of_nonneg_right l₀ T.width_pos.le))
  exact ⟨less, (h.count i ⟨subset_of_mem_nhdsSet u, n⟩ b.ne_zero k p one sq wide ((cU.union cV).union cV') Set.subset_union_right dV fA fB fC
    (by sites) (by sites) (by sites) (by sites) oC (by sites) (Sys.over_sys.1 deg.over).2.2 iso mono oσ keep (fun Y o => holds Y (by sites))
    (own T i.mem rfl)).trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl le) (exc_nonneg ..))⟩

end SteinbergRankThree.Surface.Var
