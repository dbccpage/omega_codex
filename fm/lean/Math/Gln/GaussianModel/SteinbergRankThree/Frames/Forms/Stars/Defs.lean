import Gln.GaussianModel.SteinbergRankThree.Surface.Variety
import Gln.GaussianModel.SteinbergRankThree.Surface.Copies
import Gln.GaussianModel.SteinbergRankThree.Surface.Extension.Basic

noncomputable section

namespace SteinbergRankThree.Surface

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Finset Hulls Stars Hodge Hodge.Variety

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : HaarGroup} {P P' : Type} [MulAction G P] [MulAction G P']
  {S : Surface Ω G P} {S' : Surface Ω' G P'} {κ : ℝ}

def SharpOn (F : Set (Frame Ω G P)) (κ : ℝ) (R : (P → Ω.Sub Unit) → Ω.Sub Unit → Prop) : Prop :=
  ∀ h > 0, ∃ M, ∀ (ι : Type) [Fintype ι], M ≤ Fintype.card ι → ∀ {T} {L : ι → _}, T ∈ F → (∀ i, L i ∈ F) → (∀ i, Disjoint T.sites (L i).sites) →
    (Pairwise fun i j => Disjoint (L i).sites (L j).sites) → ∀ {α φ : ι → Profile G} {β}, (∀ i, InGraphs (α i) β (φ i)) → ∀ t > 0, (∀ i, (α i).peak ≤ t) →
      ∃ Y, R (fun x => T.K x β ⊔ kernels L φ x) Y ∧
        exc (T.space ⊓ spaces L) Y ≤ T.unit * (T.width + ∑ i, ((L i).width + κ * (α i).peak + h * t)) ^ 2 * jets L α

variable (S κ) in
def SharpStars : Prop := SharpOn S.frames κ fun X Y => ∀ x, Y ≤ X x

def Var.SharpStars (v : S.Var) (κ : ℝ) : Prop := SharpOn v.frames κ fun X Y => v.const Y ∧ Y ≤ X v.pt

variable [IsRich Ω] [IsRich Ω']

theorem SharpStars.full (s : S.SharpStars κ) : S.full.SharpStars κ := fun h p => (s h p).imp fun _ k ι _ big U M m n root leaves α φ β i t pt le => by
  obtain ⟨L, a, c⟩ := S.exists_originals (M := Option.elim' U M) (R := ∅) (Option.rec m n)
    (by rintro (_ | i) (_ | j) n; exacts [(n rfl).elim, root j, (root i).symm, leaves (by simpa using n)]) (by simp) (by simp)
  obtain ⟨T, L, rfl⟩ : ∃ T L', L = Option.elim' T L' := ⟨L none, (L ·), funext (Option.rec rfl fun _ => rfl)⟩
  obtain ⟨Y, y, l⟩ := k ι big (T := T) (L := L) (a none) (a <| some ·) (fun i => c.left (i := none) (j := some i) nofun)
    (fun i j n => c.left (i := some i) (j := some j) (by simpa)) i t pt le
  replace l := (excess_mono₃ le_rfl (le_iInf y)).trans l
  have e := c.excess_star_eq (X := ⨅ x, T.K x β ⊔ kernels L φ x) (Y := ⨅ x, U.K x β ⊔ kernels M φ x) (.iInf fun x => by unfold kernels; same_expr)
  have w : U.width = T.width := (c.copy none).width
  have v (i) : (M i).width = (L i).width := (c.copy (some i)).width
  refine ⟨_, iInf_le _, ?_⟩
  simp only [jets, prod_mul_distrib, w, v] at l ⊢
  rw [mul_mul_mul_comm, ← div_le_iff₀' (mul_pos (SteinbergRankThree.Frame.unit_pos _) (prod_pos fun _ _ => SteinbergRankThree.Frame.unit_pos _))] at l ⊢
  exact e.trans_le l

theorem SharpStars.generic (s : S.SharpStars κ) (e : S.Ext S') {v : S'.Var} (f : v.frames = e.frame '' S.frames) (c : v.const = e.emb.range) :
    v.SharpStars κ := fun h p => (s h p).imp fun _ k ι _ big U M m' n' root leaves α φ β i t pt le => by
  have V : v.Values (U.K v.pt β ⊔ kernels M φ v.pt) fun x => U.K x β ⊔ kernels M φ x := .sup (v.values_K m' β) <| by
    unfold kernels
    induction (univ : Finset ι) using Finset.cons_induction with
    | empty => exact .const (Class.bot _)
    | cons i s _ h => simp only [sup_cons]; exact .sup (v.values_K (n' i) _) h
  obtain ⟨T, m, rfl⟩ := f.le m'
  choose L n q using fun j => f.le (n' j)
  obtain rfl := funext q
  obtain ⟨Y, y, l⟩ := k ι big m n (by simpa only [e.sites_eq, m, n] using root) (by simpa only [e.sites_eq, n] using leaves) i t pt le
  have o : v.const (e.emb Y) := c ▸ ⟨Y, trivial, rfl⟩
  refine ⟨_, ⟨o, excess_eq_zero₂.1 (tendsto_nhds_unique ((v.tendsto_excess₂ (.const o) V).comp e.tendsto_generic) (tendsto_const_nhds.congr fun x => ?_))⟩, ?_⟩
  · refine (excess_eq_zero₂.2 ?_).symm
    simpa [kernels, e.K_eq, m, n, Function.comp_def] using e.emb.mono (y x)
  · simp only [spaces, jets, e.width_eq, e.unit_eq, e.space_eq, m, n]
    refine le_of_eq_of_le ?_ l
    rw [← e.emb.excess_hom_eq]; simp [spaces, Function.comp_def]

namespace Var.SharpStars

variable {v : S.Var} (s : v.SharpStars κ) {h : ℝ}
include s

theorem hull_le (p : 0 < h) : ∃ M, ∀ (ι : Type) [Fintype ι], M ≤ Fintype.card ι → ∀ {T L} {α : ι → Profile G}, T ∈ v.frames → v.Leaves ⊥ L α →
    ∀ t > 0, (∀ i, (α i).peak ≤ t) → ∀ ε > 0, ∀ᶠ β : Profile G in thin G, ∀ Λ ≥ 0,
      β.area * (v.pad T β * ∏ i, v.pad (L i) (α i)).hull v.const (Λ / β.area) ≤
        (T.width + ∑ i, ((L i).width + κ * (α i).peak + h * t)) ^ 2 + ε * Λ := by
  refine (s h p).imp fun M s ι _ big T L α m ⟨mem, f, _, z⟩ t pt le ε e => ?_
  have a := jets_pos L z
  obtain ⟨δ, near, d⟩ := (((Stars.tendsto_jets L α).eventually (le_mem_nhds (sub_lt_self _ (mul_pos e a)))).and self_mem_nhdsWithin).exists
  filter_upwards [eventually_all.2 fun i => thin_inGraphs (α i) d, S.thin_fits (v.subset m), thin_ne_zero] with β i fit β0 Λ n
  have := T.unit_pos; have := Divisor.area_pos.2 β0
  have n' : 0 ≤ Λ / β.area := by positivity
  obtain ⟨g, r, dj⟩ := Frame.exists_moves T.countable L
  replace r (i) := (r i).symm
  obtain ⟨Y, ⟨c, y⟩, l⟩ := s ι big m (fun i => v.move_mem (mem i) (g i)) r dj i t pt le
  have h₁ : (v.pad T β * ∏ i, v.pad (L i) ((α i).lower δ)).raw v.const (Λ / β.area) ≤
      T.unit * (T.width + ∑ i, ((L i).width + κ * (α i).peak + h * t)) ^ 2 * Stars.jets L α := by
    rw [v.prod_pad dj, Var.pad, sys_mul T.on_space (T.on_K ..) (on_spaces r) (on_kernels r ..), Sys.raw_sys_eq_unnormalisedHull]
    refine (rawHull_le n' c).trans ?_
    rwa [excess_eq_zero₂.2 y, mul_zero, add_zero]
  have h₂ := Sys.mul_le_add_inf (Sys.source_mem_sys.1 (v.prod_pad dj α ▸ v.source_prod_pad mem α)) (v.source_pad m β) n'
    (kernels (fun i => (L i).move (g i)) α v.pt) (kernels (fun i => (L i).move (g i)) (fun i => (α i).lower δ) v.pt)
  rw [excess_inf_eq_sub₅ (kernels_anti (fun i => (α i).lower_le_self δ) _), ← Sys.rank_sys, ← Sys.rank_sys, ← v.prod_pad dj, ← v.prod_pad dj,
    v.rank_prod_pad f, v.rank_prod_pad fun i => (f i).lower δ, v.rank_pad fit, ← mul_comm (v.pad T β), ← mul_comm (v.pad T β)] at h₂
  grw [Sys.hull_eq_div, Sys.rank_mul, v.rank_prod_pad f, v.rank_pad fit, h₂, h₁, sub_le_comm.1 near]
  exact le_of_eq (by field_simp)

variable [v.Pointed]

theorem volume_le {ι : Type} [Fintype ι] [Nonempty ι] {L} {α : ι → Profile G} (l : v.Leaves ⊥ L α) :
    v.variety.cls (∏ i, v.pad (L i) (α i)) ⬝ v.variety.cls (∏ i, v.pad (L i) (α i)) ≤ (∑ i, ((L i).width + κ * (α i).peak)) ^ 2 := by
  obtain ⟨t, pt, le⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => eventually_ge_atTop (α i).peak)).exists
  refine (le_of_forall_near (f := fun h => (∑ i, ((L i).width + κ * (α i).peak + h * t)) ^ 2) (fun h p => ?_) (by fun_prop)).trans (by simp)
  obtain ⟨M, k⟩ := s.hull_le p
  have := v.tower.volume_le_of_hull (X := (∏ i, v.pad (L i) (α i)) ^ (M + 1)) (w := (M + 1 : ℕ) * ∑ i, ((L i).width + κ * (α i).peak + h * t))
    fun m η q ε e => by
      obtain ⟨T, mem, rfl⟩ := v.exists_frame q
      refine ⟨T, mem, rfl, Eventually.frequently ?_⟩
      obtain rfl | n := m.eq_zero_or_pos
      · simpa using (Width.one.hull_le v.tower.small q e).mono fun _ h => h T mem rfl
      refine ((k (Fin (m * (M + 1)) × ι) (by simpa using M.le_succ.trans ((Nat.le_mul_of_pos_left _ n).trans (Nat.le_mul_of_pos_right _ Fintype.card_pos)))
        mem ⟨(l.mem ·.2), (l.fits ·.2), (l.fixes ·.2), (l.ne_zero ·.2)⟩ t pt (le ·.2) ε e).filter_mono (by simp)).mono fun β k Λ a => ?_
      specialize k Λ a
      simp only [Fintype.prod_prod_type, Fintype.sum_prod_type, prod_const, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_mul', Nat.cast_mul,
        mul_assoc] at k
      linarith
  rw [cls_pow (V := v.variety) (.of_width l.width), smul_dot, dot_smul, mul_pow, ← mul_assoc, ← sq] at this
  exact le_of_mul_le_mul_left this (by positivity)

theorem degree_le {T ψ} (m : T ∈ v.frames) (f : S.Fits T ψ) (z : ψ ≠ 0) : v.H ⬝ v.variety.cls (v.pad T ψ) ≤ T.width + κ * ψ.peak :=
  v.tower.degree_le_of_volume fun t p => by
    obtain ⟨U, n, rfl⟩ := v.exists_frame p
    have F : v.tower.Fits T ψ := ⟨m, f, Level.bot_fixes, z⟩
    have := (((v.tower.level.tendsto_peak.const_mul κ).const_add U.width).const_add (T.width + κ * ψ.peak)).pow 2
    rw [mul_zero, add_zero] at this
    refine le_of_tendsto_of_tendsto (((continuous_id.hodgeDot continuous_id).tendsto _).comp ((v.tower.tendsto_pad n).const_add _)) this
      ((v.tower.thin_fits n).mono fun α g => ?_)
    have := s.volume_le (L := Bool.rec U T) (α := Bool.rec α ψ) ⟨Bool.rec n m, Bool.rec g.fits f, fun _ => Level.bot_fixes, Bool.rec g.ne_zero z⟩
    simpa only [Fintype.prod_bool, Fintype.sum_bool, cls_mul (V := v.variety) F.finite g.finite, Function.comp_apply, id] using this

end Var.SharpStars

end SteinbergRankThree.Surface
