import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Jets.Relations.ApproximateRelations
import Gln.GaussianModel.MaassForms.Variety.StableHull.CorankInOneField

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Sys Hulls Petridis Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω]

namespace Descent.Relations

variable {k : SubField Ω} {X Y Z V W : Sys Ω} {U : Set Site} {P K K' N B A : Ω.Sub Unit} {x Λ c a t ε : ℝ}

def Gap (k : SubField Ω) (X Y : Sys Ω) (x Λ c : ℝ) : Prop := ∃ E : Sys Ω, E.IsSub k X ∧ ∀ M : Sys Ω, k M.source → ∀ t ≥ 0,
  (E * M).raw k (t * Λ) + t * M.rank * (X.size - E.size) ≤ (Y * M).raw k (t * Λ) * x + t * M.rank * c

theorem gap_of_le (r : k.Rich) (u : U.Countable) (p : k P) (n : k N) (b : old k B) (oP : On U P) (oK : On U K) (oK' : On U K') (oN : On Uᶜ N)
    (oB : On Uᶜ B) (le : K' ≤ A) (l : 0 ≤ Λ) (a0 : 0 ≤ a) (h : ∀ R, k R → R ≤ P → exc R A ≤ a * exc R (K ⊔ B) + ε) :
    Gap k (sys (P ⊓ N) A) (sys P K') (exc N B) Λ ((sys P K * sys N B).raw k (2 * Λ * a) - (sys P K).raw k (Λ * a) * exc N B + Λ * ε) := by
  obtain ⟨C, c, i, o, e, e'⟩ : ∃ C, k C ∧ C ≤ N ∧ On Uᶜ C ∧ rk C = exc N B ∧ exc C B = exc N B := by
    obtain ⟨C, c, i, z, -, e⟩ := r.exists_compl_in b n
    obtain ⟨D, d, j, o, f⟩ := exists_sub_off (isSub_sys c i B) u oN oB
    exact ⟨D, d, j, o, by simpa [e] using congrArg size f, by simpa [← e, excess_eq_rank_sub_rank_inf₂ C, inf_comm C, z, rk_bot] using congrArg Sys.rank f⟩
  obtain ⟨R, m⟩ : ∃ R, IsMinimiser k (2 * Λ * a) (P ⊓ N) (K ⊔ B) R := ⟨_, isMinimiser (k.inf p n) (by positivity) _⟩
  have sub := sup_le m.le (inf_le_inf_left P i)
  refine ⟨_, isSub_sys (k.sup m.mem (k.inf p c)) sub A, fun M s t t0 => ?_⟩
  have tl := mul_nonneg t0 l
  have h₁ := unnormalizedHull_le_mul (X := sys P K) (Y := sys C B) r (by simpa) (by simpa) (mul_nonneg l a0)
  rw [sys_mul oP oK o oB, rank_sys, e', raw_sys_eq_unnormalisedHull (P ⊓ C)] at h₁
  have h₂ : (sys (R ⊔ P ⊓ C) A * M).raw k (t * Λ) ≤ (sys R A * M).raw k (t * Λ) + (sys (P ⊓ C) A * M).raw k (t * Λ) := by
    obtain ⟨Q, D, S, x, y, z, -, q, d, rfl⟩ := M.exists_apart₄ R (P ⊓ C) A A
    simp only [sys_mul (Class.sup _ x y) z q d, sys_mul x z q d, sys_mul y z q d, raw_sys_eq_unnormalisedHull, (On.indep_compl x q).sup_inf (On.indep_compl y q)]
    exact unnormalisedHull_sup_le tl ..
  have h₃ := raw_le_mul_rank (source_mem_mul (X := sys R A) (source_mem_sys.2 m.mem) s) tl
  have h₄ := unnormalizedHull_mul_mono (k := k) tl (le_refl (P ⊓ C)) (sup_le le bot_le) M
  rw [← sys_mul oP oK' o (Class.bot _), mul_right_comm, unnormalizedHull_mul_const r (source_mem_mul (source_mem_sys.2 p) s) (source_mem_sys.2 c)
    (kernel_mem_sys.2 (Class.bot _)) tl, rank_sys, excess_bot₂, e] at h₄
  have h₅ := exc_sup_eq_sub_of_le (inf_le_inf_left P i) R
  rw [excess_of_ge₂ sub] at h₅
  rw [rank_mul, rank_sys] at h₃
  rw [sys_mul oP oK oN oB, raw_sys_eq_unnormalisedHull (P ⊓ N), m.eq, size_sys, size_sys]
  have := M.rank_nonneg
  linear_combination h₂ + h₃ + h₄ + t * M.rank * (h₅ + h₁ + rawHull_le (N := P ⊓ C) (A := K ⊔ B) (mul_nonneg l a0) m.mem + Λ * h R m.mem (m.le.trans inf_le_left))

omit [Complete Ω] in
theorem Gap.rawHull_mul_le_of_tame (h : Gap k (Z * X) Y x Λ c) (w : W.IsSub k Z) (tame : Tame k V 0 (t * V.rank) W) (o : X.Over k ⊤) (v : k V.source) (t0 : 0 ≤ t)
    (l : 0 ≤ Λ) : (V * (W * X)).raw k (t * Λ) ≤ (V * Y).raw k (t * Λ) * x + t * V.rank * c := by
  obtain ⟨E, e, h⟩ := h
  obtain ⟨F, f, f', gap⟩ := exists_inf (w.mul_right o.source) e
  have tl := mul_nonneg t0 l
  have i := tame X F o f _ tl
  rw [Sys.rank_mul_hull (source_mem_mul (source_mem_mul w.source o.source) v) tl, Sys.rank_mul_hull (source_mem_mul f.source v) tl] at i
  have := V.rank_nonneg
  rw [mul_comm V, mul_comm V]
  linear_combination i + (f'.mul_right v).raw_le_raw tl + h V v t t0 + t * V.rank * gap

end Descent.Relations

namespace Surface.Var
open Descent.Relations

variable [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) {T T' : Frame Ω G P} {ψ χ γ φ : Profile G}
  {N B : Ω.Sub Unit} {ε Λ : ℝ} (m : T ∈ v.frames) (m' : T' ∈ v.frames)
include m m'

theorem thin_gap_jets (e : S.Fits T ψ) (f : S.Fits T χ) (f' : S.Fits T' χ) (i : InGraphs χ ψ γ) (n : v.const N) (o : On T.sitesᶜ N) (b : v.dom T B)
    (l : 0 ≤ Λ) (p : 0 < ε) : ∀ᶠ α : Profile G in thin G,
    Gap v.const (v.pad T' γ * sys (N ⊓ T.space) (v.jets T ψ B)) (v.pad T ψ * v.pad T' γ) (exc N B) Λ
      ((v.pad T α * v.pad T' χ * sys N B).raw v.const (2 * Λ * (ψ.area / α.area)) -
        (v.pad T α * v.pad T' χ).raw v.const (Λ * (ψ.area / α.area)) * exc N B + Λ * ε) := by
  obtain ⟨R, c, oN, oB⟩ := Sys.exists_sites N B
  wlog d : Disjoint T'.sites (T.sites ∪ R) generalizing T'
  · obtain ⟨g, d⟩ := Site.exists_disjoint T'.countable (T.countable.union c)
    simpa using this (v.move_mem m' g) (f'.move g) d.symm
  have ⟨d₁, d₂⟩ := Set.disjoint_union_right.1 d
  filter_upwards [v.thin_excess_jets_sup_le m m' d₁.symm e f f' i b p] with α h
  have mul (α β) : v.pad T α * v.pad T' β = _ := sys_mul_of_disjoint d₁.symm T.on_space (T.on_K ..) T'.on_space (T'.on_K ..)
  have k (α β) : On (T.sites ∪ T'.sites) (T.K v.pt α ⊔ T'.K v.pt β) := Class.sup _ (On.inl (T.on_K ..)) (On.inr (T'.on_K ..))
  rw [mul, mul, pad, sys_mul T'.on_space (T'.on_K ..) (On.compl (Class.inf _ (On.inr oN) (On.inl T.on_space)) d) (On.compl (v.on_jets m e b oB) d),
    inf_comm N, inf_left_comm, ← inf_assoc, sup_comm]
  refine gap_of_le v.rich (T.countable.union T'.countable) (Class.inf _ (v.const_space m) (v.const_space m')) n (v.field_le_overfield_const b.1)
    (Class.inf _ (On.inl T.on_space) (On.inr T'.on_space)) (k ..) (k ..) (Set.compl_union .. ▸ On.inter o (On.compl oN d₂))
    (Set.compl_union .. ▸ On.inter b.2 (On.compl oB d₂)) (sup_le_sup_right (by simpa using v.K_le_jets T ψ B) _) l
    (div_nonneg ψ.area_nonneg α.area_nonneg) fun R r u => (h R r (u.trans inf_le_left)).trans_eq ?_
  rw [sup_comm B, sup_assoc]; ring

theorem exists_tame_pad (f : S.Fits T φ) (f' : S.Fits T' φ) (s : tsupport φ.star ⊆ S.nhd) (i : γ.Inside φ) (z : φ ≠ 0) (θ : ℝ) :
    ∃ W : Sys Ω, W.IsSub v.const (v.pad T' γ) ∧ θ * ((v.pad T' γ).size - W.size) ≤ T'.unit * (4 * T.width * (T'.width + T.width)) ∧
      ∀ᶠ α in thin G, Tame v.const (v.pad T α) 0 ((1 + θ) * φ.area * T.unit) W := by
  wlog d : Disjoint T.sites T'.sites generalizing T'
  · obtain ⟨g, d⟩ := Site.exists_disjoint T'.countable T.countable
    simpa using this (v.move_mem m' g) (f'.move g) d
  have j : On (T'.sites ∪ T.sites) (T.D T' φ) := Set.union_comm .. ▸ T.on_D T' φ
  obtain ⟨W, o, w⟩ := exists_best v.const T'.countable T.countable T'.on_space T.on_space j ((1 + θ) * φ.area * T.unit)
  have box {α β} (i : InGraphs φ α β) (y) : T.D T' φ ≤ T.K y α ⊔ T'.K y β := (T.D_le_box T' y i).trans (sup_le_sup inf_le_left inf_le_right)
  refine ⟨_, isSub_sys w.mem.1 w.mem.2.2 _, ?_, i.inGraphs.mono fun α i => ?_⟩
  · have a := S.bound_pos; have := T.unit_pos; have := T'.unit_pos; have := Divisor.area_pos.2 z; have := T.width_pos; have := T'.width_pos
    have low : T.unit * φ.star.area * (T'.unit * T'.width ^ 2 - exc T'.space W) ≤ exc (T.space ⊓ W) (T.D T' φ) := by
      refine le_of_tendsto (x := 𝓝[>] 0) (((φ.star.tendsto_area_lower.const_mul _).mul_const _).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun δ p => ?_)
      have star : S.IsStar T' Empty.elim Empty.elim := ⟨f'.mem, by simpa using this.le, nofun, nofun, nofun⟩
      simpa [Stars.jets, Stars.spaces] using Stars.le_excess_star_subspace₂ star rfl ((f.star s).lower δ) d nofun w.mem.2.1 (R := T.D T' φ)
        ((φ.star.inside_lower p).inGraphs.mono fun α i y => (box (inGraphs_star.1 i) y).trans (sup_le_sup_left le_sup_left _))
    have high := S.excess_diagonal_le₅ f f' d
    have := φ.peak_nonneg
    grw [f.wide] at high
    have h := w.le (Y := T'.space) ⟨v.const_space m', On.compl T'.on_space d, le_rfl⟩
    rw [scaledRankSubExcess, scaledRankSubExcess, inf_comm, inf_comm W] at h
    rw [excess_of_ge₂ w.mem.2.2, φ.area_star] at low
    rw [pad, size_sys, size_sys]
    linear_combination (norm := (apply le_of_eq; field)) (h + low + high) / (T.unit * φ.area)
  · have h := tame_of_best v.rich T'.countable T.countable d.symm (T'.on_K v.pt γ) T.on_space (T.on_K v.pt α) j (v.const_space m) (v.const_D m m' d f f') o w
    rwa [sup_comm, excess_eq_zero₂.2 (box i _)] at h

end Surface.Var
end SteinbergRankThree
