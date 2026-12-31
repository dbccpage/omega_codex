import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.TwoRootBound.RootRelations
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.RootModule
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.IntersectionNumbers.Statement

namespace SteinbergRankThree.Picard.Modules.Lower

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Family Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var)

structure Fibre (T T' : Frame Ω G P) (β ψ : Profile G) (r : Root Ω G P) (F : Set Site) where
  J : Ω.Sub Unit
  le : T.K v.pt β ⊔ T.D T' ψ ⊔ r.rootRelations T' β ≤ J
  field : v.field J
  off : On Fᶜ J

instance {T T' β ψ r F} : Nonempty (Fibre v T T' β ψ r F) := ⟨⊤, le_top, Class.top _, Class.top _⟩

variable [v.Pointed]

structure Good (β : Profile G) (V : Set G) (ψ : Profile G) : Prop where
  ne_zero : ψ ≠ 0
  const {u T T'} : 0 < u → Sized v u 2 T → Sized v u 2 T' → Disjoint T.sites T'.sites → v.const (T.D T' (u • ψ))
  out {ε : ℝ} : 0 < ε → ∃ δ > 0, ∀ᶠ γ in thin G, ∀ u ≥ 1, ∀ {r : Root Ω G P} {X T T' F}, r.Thick v X u γ δ → r.frame.width = u → v.const r.null →
    On r.sites r.null → Sized v u 2 T → Sized v u 2 T' → Four T T' F r.sites → ∀ᶠ q in v.variety.pads u, ∃ f : Fibre v T T' (u • β) (u • ψ) r F,
      (1 - ε) * (β.area ^ 2 * ψ.area) * (T.unit * u ^ 2 * (T'.unit * u ^ 2) * r.unit) ≤ exc (T.space ⊓ T'.space ⊓ r.source) f.J ∧
      ∀ M : Sys Ω, M.Over v.const v.field → ∀ c ≥ 0, (∀ h ∈ V, (1 - δ) * c ≤ (M * moved v h X).hull v.const c) →
        (1 - ε) * c ≤ (M * (q.1 * q.1) * sys (T.space ⊓ T'.space ⊓ r.source) f.J).hull v.const c

theorem ample_good : Ample (Good v) := fun g V m => by
  obtain ⟨cell, pos⟩ := (exists_isCell S).choose_spec
  obtain ⟨W, w, t, p, h⟩ := exists_quotient v cell pos m
  obtain ⟨W', w', t', p', k⟩ := exists_cells S g cell.fitsWideFrames_one pos
  refine ⟨_, inter_mem w w', _, lt_min p p', ?_⟩
  filter_upwards [h, k] with β h k ψ z s l
  rw [Set.subset_inter_iff] at s
  rw [le_min_iff] at l
  refine ⟨z, fun {u T T'} up a b d => ?_, fun e => (h ψ z s.1 l.1 2 _ e).imp fun δ ⟨d, h⟩ => ⟨d, h.mono ?_⟩⟩
  · have s := (k ψ s.2 l.2 u up).step
    have m := v.translate_mem b.mem g
    simpa [Frame.D_translate_right] using v.const_D a.mem m d (s.fits ⟨a.mem, a.lo⟩) (s.fits ⟨m, b.lo⟩)
  intro γ h u o r X T T' F thick width cz oz a b four
  have d := Set.disjoint_union_left.2 ⟨four.right, four.roots⟩
  obtain ⟨p, N, A, based, rfl, source, unit, null⟩ := thick _ ((T.countable.union T'.countable).union four.countable) d
  rw [v.tower.eventually_pads, Level.thin_bot, source, unit]
  intro q m w
  have s : Sized v u 2 q := ⟨m, w.ge, by linarith⟩
  filter_upwards [(h u o based width.ge s s).diag_of_prod] with α h
  obtain ⟨J, l, f, off, rank, hull⟩ := h a b four.frames (disjoint_compl_right.mono_left Set.subset_union_left) cz (On.compl oz d) null
  refine ⟨⟨J, l, f, by sites [four.left]⟩, rank.trans_eq' ?_, hull⟩
  simp only [Divisor.area_smul, max_eq_left (zero_le_one.trans o)]; ring

variable {v} {𝓕 : Family v.variety} {X Y : ℕ → Sys Ω} {K : Set G} {c δ : ℝ}

theorem eventually_le_hull_translates (k : IsCompact K) (y : 𝓕.Over Y) (x : 𝓕.Over X) (p : 0 < c) (d : 0 < δ)
    (h : ∀ g : ℕ → G, (∀ᶠ n in 𝓕.𝒰, g n ∈ K) → c ≤ 𝓕.hull (fun n => Y n * moved v (g n) (X n)) c) : ∀ᶠ i in 𝓕.late, ∀ g ∈ K,
      (1 - δ) * (i.2.2 * 𝓕.unit i.1 ^ 2 * c) ≤ (i.2.1 * Y i.1 * moved v g (X i.1)).hull v.const (i.2.2 * 𝓕.unit i.1 ^ 2 * c) := by
  refine 𝓕.eventually_of_forall_eventually_pads fun η e => ?_
  replace h : ∀ᶠ n in 𝓕.𝒰, ∀ g ∈ K, ∀ᶠ q in v.variety.pads (η * 𝓕.unit n), (1 - δ / 2) * c < 𝓕.term (fun n => Y n * moved v g (X n)) c (n, q) := by
    by_contra f
    simp only [← Ultrafilter.eventually_not, not_forall, exists_prop] at f
    obtain ⟨g, f⟩ := f.choice
    have o : 𝓕.Over fun n => moved v (g n) (X n) := x.mono fun n x => x.map _ v.const_le (fun _ => Surface.Var.Map.const _) fun _ => Surface.Var.Map.field _
    obtain ⟨n, f, l⟩ := (f.and (eventually_lt_term (c := (1 - δ / 2) * c) (y.mul o).sourced e p.le ((h g (f.mono fun _ => And.left)).trans_lt' (by nlinarith)))).exists
    exact f.2 l
  filter_upwards [h, y, x] with n h y x
  obtain ⟨N, A, eq⟩ := (X n).exists_rep
  simp only [Family.term, ← eq] at h x ⊢
  obtain ⟨cn : v.const N, fa : v.field A, pos⟩ := Sys.over_sys.1 x
  simp only [moved_sys v cn fa, ← mul_assoc (G := Sys Ω)] at h ⊢
  refine eventually_forall_mem k fun g i => ?_
  filter_upwards [((h g i).and (𝓕.pad_over e n)).prod_mk (Metric.tendsto_nhds.1 ((v.act.continuous fa).tendsto g) _ (mul_pos (half_pos d) pos))]
    with ⟨q, g'⟩ ⟨⟨h, o, (z : 0 < q.2)⟩, l⟩
  have := 𝓕.unit_pos n
  have k := hull_le_add (k := v.const) (A := v.act g A) (B := v.act g' A) (ε := δ / 2) (Λ := q.2 * 𝓕.unit n ^ 2 * c) cn (o.mul y) (by positivity)
  simp only [excess_act_of_const v cn fa] at k
  linarith [((lt_div_iff₀ (by positivity)).1 h).trans_le (k pos trivial ((excess_le_dist₂ ..).trans l.le))]

end SteinbergRankThree.Picard.Modules.Lower
