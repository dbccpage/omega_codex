import Gln.GaussianModel.SteinbergRankThree.Surface.Uniqueness.ApproximateIsomorphism
import Gln.GaussianModel.SteinbergRankThree.Surface.Sections
import Gln.GaussianModel.SteinbergRankThree.Surface.Polarisation.Defs
noncomputable section
namespace SteinbergRankThree.Uniqueness
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Filter Topology Divisor

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {I : Type}
  {T T' L L' : Frame Ω G P} {ψ E E₀ : I → Profile G} {α α' β γ : Profile G} {N A Q : Ω.Sub Unit} {ε Λ : ℝ}

variable (S) in
structure Sizes (T L : Frame Ω G P) (ψ E E₀ : I → Profile G) (ε Λ : ℝ) (α α' β γ : Profile G) : Prop where
  narrow : L.width ≤ T.width
  fits (i) : S.Fits T (ψ i)
  le (i) : E₀ i ≤ ψ i ∧ E i ≤ ψ i
  near (i) : (ψ i).area - (E₀ i).area ≤ ε * T.width ^ 2
  margins (i) : Margin α.star (E₀ i) (E i) ∧ Margin α (E i) (ψ i)
  outer : S.Fits L α' ∧ S.Fits L α'.star
  thin : S.Fits L β ∧ S.Fits L β.star
  between : γ ≤ α.star ∧ α ≤ α'
  margin : Margin β.star γ α.star
  graphs : InGraphs α' β α
  pos : 0 < β.area
  price : Λ * (β.area * α.area) = T.width ^ 2 * γ.area
  half : T.width ^ 2 ≤ 2 * Λ * β.area
  upper : (L.width + T.width + S.bound * α'.peak) ^ 2 * α'.area ≤ (1 + 3 * ε) * (T.width ^ 2 * γ.area)

theorem thin_outside {s : Set (Profile G)} (h : s ∈ thin G) : ∀ᶠ α : Profile G in thin G, ∀ ε > 0, ∃ φ ∈ s, α.Inside φ ∧ φ.area ≤ α.area + ε := by
  rw [← Level.thin_bot] at h ⊢
  obtain ⟨V, m, δ, p, h⟩ := Level.eventually_thin.1 h
  refine Level.eventually_thin.2 ⟨interior V, isOpen_interior.mem_nhdsSet.2 (subset_interior_iff_mem_nhdsSet.2 m), δ / 2, half_pos p,
    fun α z _ i l ε e => ?_⟩
  obtain ⟨φ, a, b, c, d⟩ := exists_outside α (subset_interior_iff_mem_nhdsSet.1 i) (lt_min e (half_pos p))
  exact ⟨φ, h φ (area_pos.1 ((area_pos.2 z).trans_le (area_mono a.le))) (by simp) b (by grind), a, by grind⟩

theorem exists_sizes [Finite I] (f : ∀ i, S.Fits T (ψ i)) (n : L ∈ S.frames) (e : 0 < ε) (e1 : ε ≤ 1) (l : L.width ≤ ε / 8 * T.width) :
    ∃ E E₀, ∀ᶠ α in thin G, ∃ α' γ, ∃ c ∈ Set.Icc (1 / 2) 1, ∀ᶠ β : Profile G in thin G,
      Sizes S T L ψ E E₀ ε (c * (1 / β.area * T.width ^ 2)) α α' β γ := by
  have w := T.width_pos
  obtain ⟨δ, d, near⟩ := ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := .Ioi 0)).and (nhdsWithin_le_nhds (eventually_all.2 fun i =>
    (tendsto_area_lower (ψ i)).eventually (le_mem_nhds (sub_lt_self _ (mul_pos e (pow_pos w 2))))))).exists
  choose δ' d' ins using fun i => (inside_lower (ψ i) d).exists_between
  have star : Tendsto Divisor.star (thin G) (thin G) := by simpa using (⊥ : Level G).tendsto_star
  have nz : ∀ᶠ α : Profile G in thin G, 0 < α.area := by simpa [area_pos] using (⊥ : Level G).thin_ne_zero
  have fit := (S.thin_fits n).and (star.eventually (S.thin_fits n))
  refine ⟨fun i => (ψ i).lower (δ' i), fun i => (ψ i).lower δ, ?_⟩
  filter_upwards [nz, thin_outside fit, eventually_all.2 fun i => (star.eventually (ins i).margin_left).and (inside_lower (ψ i) (d' i)).margin_left]
    with α p out margins
  obtain ⟨α', f', i, a⟩ := out (ε / 4 * α.area) (by positivity)
  obtain ⟨θ, t, b⟩ := exists_lower_area α.star (ε := ε / 4 * α.area) (by positivity)
  have j := inside_lower α.star t
  rw [area_star] at b
  have half : 1 / 2 ≤ (α.star.lower θ).area / α.area := by rw [le_div_iff₀ p]; nlinarith
  refine ⟨α', α.star.lower θ, _, ⟨half, (div_le_one p).2 ((area_mono j.le).trans_eq α.area_star)⟩, ?_⟩
  filter_upwards [nz, fit, star.eventually j.margin_left, i.inGraphs] with β q g x y
  refine ⟨by nlinarith, f, fun _ => ⟨lower_le_self _ _, lower_le_self _ _⟩, fun i => by linarith [near i], margins, f', g, ⟨j.le, i.le⟩, x, y, q,
    by field_simp, by grw [← half]; exact le_of_eq (by field_simp), ?_⟩
  have := L.width_pos; have := S.bound_pos; have := α'.peak_nonneg; have := α'.area_nonneg
  grw [f'.1.wide, l, a, ← b]
  have k : (1 + ε / 4) ^ 3 ≤ (1 + 3 * ε) * (1 - ε / 4) := by
    linarith [pow_le_of_le_one e.le e1 two_ne_zero, pow_le_of_le_one e.le e1 three_ne_zero]
  linear_combination T.width ^ 2 * α.area * k

namespace Sizes
variable (s : Sizes S T L ψ E E₀ ε Λ α α' β γ)
include s

theorem of_width (m : T' ∈ S.frames) (n : L' ∈ S.frames) (t : T'.width = T.width) (l : L'.width = L.width) : Sizes S T' L' ψ E E₀ ε Λ α α' β γ :=
  { s with
    narrow := t ▸ l ▸ s.narrow
    fits i := (s.fits i).of_width_le m t.ge
    near := t ▸ s.near
    outer := s.outer.imp (·.of_width_le n l.ge) (·.of_width_le n l.ge)
    thin := s.thin.imp (·.of_width_le n l.ge) (·.of_width_le n l.ge)
    price := t ▸ s.price
    half := t ▸ s.half
    upper := t ▸ l ▸ s.upper }

theorem fits_thin (m : T ∈ S.frames) : S.Fits T α := (s.outer.1.mono s.between.2).of_width_le m s.narrow

variable [IsRich Ω] (m : T ∈ v.frames) (n : L ∈ v.frames)
include m n

theorem fills (d : Disjoint T.sites L.sites) (q : v.const Q) {R : Set Site} (c : R.Countable) (o : On R Q) (dT : Disjoint T.sites R)
    (dL : Disjoint L.sites R) : ∃ Q' D, v.Fills T ψ E ε Λ (T.unit * L.unit * rk Q * (T.width ^ 2 * γ.area)) (L.space ⊓ T.space ⊓ Q)
      (L.K v.pt β ⊔ T.K v.pt α) Q' D := by
  have wide {φ} (f : S.Fits L φ) : S.Fits T φ := f.of_width_le (v.subset m) s.narrow
  have le : α.star ≤ α'.star := fun _ => s.between.2 _
  have a := s.fits_thin (v.subset m)
  have a' := s.outer.2.mono le
  have g := a'.mono s.between.1
  obtain ⟨C, k, oC, z, sum, r⟩ := v.exists_compl_K n g (T.countable.union c) (Set.disjoint_union_right.2 ⟨d.symm, dL⟩)
  have l : C ≤ L.space := sum ▸ le_sup_right
  have o₁ : On T.sitesᶜ C := On.mono oC (by simp)
  have o₂ : On T.sitesᶜ (C ⊓ Q) := Class.inf _ o₁ (On.compl o dT)
  have r' : rk (C ⊓ Q) = L.unit * γ.area * rk Q := by rw [(On.indep_compl (On.inr o) oC).symm.rk_inf, r]
  have field := Class.sup _ (v.field_K n β) (v.field_K m α)
  have := T.unit_pos; have := L.unit_pos; have := rk_nonneg Q; have := γ.area_nonneg
  refine ⟨C ⊓ Q, L.D T α', m, s.fits, Class.inf _ k q, v.const_D n m d.symm s.outer.1 (wide s.outer.1), field, o₂,
    by grw [l, inf_left_comm, inf_assoc], (L.D_le_box T v.pt s.graphs).trans (sup_le_sup inf_le_left inf_le_right), ?_, ?_, ?_, fun i =>
    (v.vanishes_K m (s.fits i) a (s.margins i).2).mono le_rfl le_rfl le_sup_right field, fun i Y B y h => ?_⟩
  · have e := v.Γ_inf m (v.dom_K n d γ) (v.dom_const k o₁)
    rw [z, v.Γ_const m (Class.bot _) (Class.bot _), v.Γ_const m k o₁, v.Γ_K m n d (wide g) g, bot_inf_eq, pow_unit] at e
    grw [← le_bot_iff, e, s.between.1, le, Frame.D_star, inf_le_left (b := Q), inf_comm, inf_comm C]
  · rw [(On.indep_compl T.on_space o₂).rk_inf, r', T.rk_space]; ring
  · grw [excess_inf_eq_mul_rk₂ (Class.inf _ (On.inl L.on_space) (On.inr T.on_space)) (L.on_D T α') (On.compl o (dL.union_left dT)),
      S.excess_diagonal_le₅ s.outer.1 (wide s.outer.1) d.symm]
    linear_combination T.unit * L.unit * rk Q * s.upper
  · have f := (s.fits i).mono (s.le i).2
    have x := v.excess_thick_kernel_le_of_pad m n d ((s.fits i).mono (s.le i).1) f.small a (wide a') s.thin.1 s.thin.2 g (s.margins i).1 s.margin k o₁ l z
      (y.trans (inf_le_inf_left _ inf_le_left)) h
    have area : (E i).area ≤ T.width ^ 2 := sub_nonneg.1 (nonneg_of_mul_nonneg_right (S.rk_K f v.pt ▸ rk_nonneg _) T.unit_pos)
    grw [area, s.half, mul_right_comm, mul_le_mul_iff_left₀ s.pos] at x
    · have b : Y ⊓ T.K v.pt (E₀ i) ≤ T.K v.pt (E₀ i) ⊓ (C ⊓ Q) := le_inf inf_le_right (inf_le_left.trans (y.trans inf_le_right))
      grw [← inf_le_right (a := T.K v.pt (E₀ i)) (b := T.K v.pt (ψ i)), excess_inf_eq_add₂, x, b, excess_inf_eq_mul_rk₂ (T.on_K ..) (T.on_K ..) o₂, r',
        T.exc_le _ (s.le i).1, s.near]
      exact le_of_eq (by ring)
    all_goals exact exc_nonneg ..

theorem exists_fills (q : v.const Q) (e : sys N A = v.pad L β * v.pad T α * sys Q ⊥) :
    ∃ g Q' D, v.Fills (T.move g) ψ E ε Λ (Λ * exc N A) N A Q' D := by
  have u : Λ * exc N A = T.unit * L.unit * rk Q * (T.width ^ 2 * γ.area) := by
    rw [← Sys.rank_sys, e, Sys.rank_mul, Sys.rank_mul, v.rank_pad s.thin.1, v.rank_pad (s.fits_thin (v.subset m)), Sys.rank_sys, excess_bot₂, ← s.price]
    ring
  obtain ⟨R, -, c, o⟩ := On.exists_countable (on_univ Q)
  obtain ⟨h, off, dis⟩ := Frame.exists_moves c (cond · T L)
  have d : Disjoint (T.move (h true)).sites (L.move (h false)).sites := dis (by decide : true ≠ false)
  have dT : Disjoint (T.move (h true)).sites R := off true
  have dL : Disjoint (L.move (h false)).sites R := off false
  rw [← v.pad_move L (h false), ← v.pad_move T (h true), Surface.Var.pad, Surface.Var.pad,
    sys_mul_of_disjoint d.symm (Frame.on_space _) (Frame.on_K ..) (Frame.on_space _) (Frame.on_K ..),
    sys_mul_of_disjoint (dL.union_left dT) (Class.inf _ (On.inl (Frame.on_space _)) (On.inr (Frame.on_space _)))
      (Class.sup _ (On.inl (Frame.on_K ..)) (On.inr (Frame.on_K ..))) o (Class.bot _), sup_bot_eq] at e
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e.symm
  have m' := v.move_mem (v.move_mem m (h true)) g
  have n' := v.move_mem (v.move_mem n (h false)) g
  have image {a b : Set Site} := Set.disjoint_image_of_injective (s := a) (t := b) g.injective
  obtain ⟨Q', D, f⟩ := (s.of_width (v.subset m') (v.subset n') rfl rfl).fills m' n' (image d) (v.const.perm_mem g q) (c.image g) (On.image o g)
    (image dT) (image dL)
  refine ⟨g * h true, Q', D, ?_⟩
  rw [u, ← Frame.move_move, (perm g).map_inf, (perm g).map_inf, (perm g).map_sup, ← (perm g).rk_eq Q]
  exact f

end Sizes
end SteinbergRankThree.Uniqueness
