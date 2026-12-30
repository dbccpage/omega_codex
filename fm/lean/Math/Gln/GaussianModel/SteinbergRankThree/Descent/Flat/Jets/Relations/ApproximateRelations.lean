import Gln.GaussianModel.SteinbergRankThree.Surface.FatPointVanishing
import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation.Multiplicities

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)
  {T T' : Frame Ω G P} {ψ χ γ : Profile G} {N B : Ω.Sub Unit} {ε δ w Λ : ℝ}

omit [IsRich Ω] in
variable (S) in
private theorem _root_.SteinbergRankThree.Surface.nhd_bot : S.nhd ∈ 𝓝ˢ ((⊥ : Level G) : Set G) := show S.nhd ∈ 𝓝ˢ {1} from nhdsSet_singleton (X := G) ▸ S.nhd_mem

theorem thin_excess_jets_sup_le (m : T ∈ v.frames) (m' : T' ∈ v.frames) (d : Disjoint T.sites T'.sites) (e : S.Fits T ψ) (f : S.Fits T χ)
    (f' : S.Fits T' χ) (i : InGraphs χ ψ γ) (b : v.dom T B) (p : 0 < ε) : ∀ᶠ α : Profile G in thin G, ∀ R, v.const R → R ≤ T.space →
      exc R (v.jets T ψ B ⊔ T'.K v.pt γ) ≤ ψ.area * (exc R (T.K v.pt α ⊔ (B ⊔ T'.K v.pt χ)) / α.area) + ε := by
  have k := v.dom_K m' d χ
  have a := Class.sup _ b k
  refine Level.thin_bot.ge ((v.excess_jets_le_excess_mark m e (U := ⊥) S.nhd_bot (by simp) (v.fieldAt_bot.ge a.1) a.2 p).mono fun α h R c l => ?_)
  replace h := h v (.refl _) rfl R c (by simpa)
  rw [T.excess_mark_right _ _ (by simpa), Lin.Sub.pow_unit, sup_comm (B ⊔ _), v.jets_sup m e b k, v.jets_K m e m' d f f'] at h
  have j : T.K v.pt ψ ≤ v.jets T ψ B := by simpa using v.K_le_jets T ψ B
  refine (excess_mono₃ le_rfl ?_).trans h
  grw [T.D_le_box T' v.pt i, Frame.box]; order

variable (m : T ∈ v.frames) (m' : T' ∈ v.frames) (e : S.Fits T ψ) (f : S.Fits T χ) (f' : S.Fits T' χ) (i : InGraphs χ ψ γ) (n : v.const N)
  (o : On T.sitesᶜ N) (b : v.dom T B) (l : 0 ≤ Λ)
include m m' e f f' i n o b l

theorem thin_rawHull_jets_le (p : 0 < ε) : ∀ᶠ α : Profile G in thin G, (v.pad T' γ * sys (N ⊓ T.space) (v.jets T ψ B)).raw v.const Λ ≤
    (v.pad T α * (v.pad T' χ * sys N B)).raw v.const (Λ * ψ.area / α.area) + Λ * ε := by
  obtain ⟨R, c, oN, oB⟩ := Sys.exists_sites N B
  wlog d : Disjoint T'.sites (T.sites ∪ R) generalizing T'
  · obtain ⟨g, d⟩ := Site.exists_disjoint T'.countable (T.countable.union c)
    simpa using this (v.move_mem m' g) (f'.move g) d.symm
  have ⟨d₁, d₂⟩ := Set.disjoint_union_right.1 d
  filter_upwards [v.thin_excess_jets_sup_le m m' d₁.symm e f f' i b p] with α h
  have := ψ.area_nonneg; have := α.area_nonneg
  rw [pad, pad, pad, sys_mul T'.on_space (T'.on_K ..) (On.compl (Class.inf _ (On.inr oN) (On.inl T.on_space)) d) (On.compl (v.on_jets m e b oB) d),
    sys_mul T'.on_space (T'.on_K ..) (On.compl oN d₂) (On.compl oB d₂),
    sys_mul T.on_space (T.on_K ..) (Class.inf _ (On.compl T'.on_space d₁.symm) o) (Class.sup _ (On.compl (T'.on_K ..) d₁.symm) b.2),
    Sys.raw_sys_eq_unnormalisedHull, Sys.raw_sys_eq_unnormalisedHull, ← sub_le_iff_le_add]
  refine le_unnormalisedHull_of_le (Class.inf _ (v.const_space m) (Class.inf _ (v.const_space m') n)) (by positivity) fun K k u => ?_
  grw [rawHull_le l k, sup_comm, h K k (u.trans inf_le_left), sup_comm B, inf_comm N, inf_left_comm]
  exact le_of_eq (by ring)

theorem hull_jets_le {W : Sys Ω} (x : v.Width ⊥ W w) (c : Sys.Covers v.const δ W (sys N B)) (pos : 0 < exc N B) (g : S.Fits T' γ) (z : χ ≠ 0) :
    γ.area * ψ.area * (v.pad T' γ * sys (N ⊓ T.space) (v.jets T ψ B)).hull v.const Λ ≤
      χ.area * ((T.width + (T'.width + 2 * S.bound * χ.peak + w)) ^ 2 + δ * (Λ * ψ.area)) := by
  refine (Stars.le_of_forall_near (f := fun ε => χ.area * ((T.width + (T'.width + 2 * S.bound * χ.peak + w)) ^ 2 + ε + (ε + δ) * (Λ * ψ.area)) +
    Λ / (T.unit * T'.unit * exc N B) * ε) (fun ε p => ?_) (by fun_prop)).trans_eq (by ring)
  obtain ⟨α, a, fit, h, k⟩ := (thin_ne_zero.and <| (S.thin_fits e.mem).and <| (v.thin_rawHull_jets_le m m' e f f' i n o b l p).and <|
    Level.thin_bot.ge (((width_pad m' f' z (by simp)).mul x).hull_le S.nhd_bot T.width_pos p)).exists
  have := Divisor.area_pos.2 a; have := ψ.area_nonneg; have := χ.area_nonneg; have := T.unit_pos; have := T'.unit_pos
  have r := v.excess_inf_space_jets₂ m e b n o
  rw [Lin.Sub.pow_unit] at r
  rw [← Sys.rank_mul_hull (Sys.source_mem_mul (v.source_pad m' _) (Sys.source_mem_sys.2 (Class.inf _ n (v.const_space m)))) l,
    ← Sys.rank_mul_hull (Sys.source_mem_mul (v.source_pad m _) (Sys.source_mem_mul (v.source_pad m' _) (Sys.source_mem_sys.2 n))) (by positivity)] at h
  simp only [Sys.rank_mul, v.rank_pad, fit, g, f', Sys.rank_sys, r] at h
  replace c := c _ ((v.over_pad m fit a).mul (v.over_pad m' f' z)).top (Λ * ψ.area / α.area) (by positivity)
  rw [mul_comm W, mul_comm (sys N B), mul_assoc, mul_assoc] at c
  linear_combination (norm := (apply le_of_eq; field)) h / (T.unit * T'.unit * exc N B) + χ.area * (α.area * c + k T m rfl (Λ * ψ.area) (by positivity))

end SteinbergRankThree.Surface.Var
