import Gln.GaussianModel.SteinbergForms.Variety.Stars.Defs
import Gln.GaussianModel.SteinbergForms.Variety.Stars.SubspaceJetBound
noncomputable section
namespace SteinbergForms.DimGroup
variable (G : DimGroup) {w p q : Width}

def slack (w p : Width) : ℝ := 2 * G.vol (w + 2 * p) - G.vol (w - p) - G.vol w

@[simp] theorem slack_zero (w) : G.slack w 0 = 0 := by simp [slack, two_mul]

theorem slack_mul (t w p) : G.slack (t * w) (t * p) = G.vol t * G.slack w p := by
  simp only [slack, mul_left_comm 2 t, ← mul_add, ← mul_sub t, vol_mul]; ring

theorem slack_mono (z : 0 ≤ p) (l : p ≤ q) (k : q ≤ w) : G.slack w p ≤ G.slack w q := by
  have a : G.vol (w + 2 * p) ≤ G.vol (w + 2 * q) := G.vol_mono (add_nonneg (z.trans (l.trans k)) (mul_nonneg zero_le_two z)) (by rw [two_mul, two_mul]; gcongr)
  unfold slack; linarith [G.vol_mono (sub_nonneg.2 k) (sub_le_sub_left l w)]

@[fun_prop] theorem continuous_slack (w) : Continuous (G.slack w) := by unfold slack; fun_prop

end SteinbergForms.DimGroup

namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hulls Stars Filter Topology Finset Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} (v : S.Var)
  {ι : Type} [Fintype ι] {T : Frame Ω G P} {L : ι → Frame Ω G P} {α φ : ι → Cell G} {β : Cell G} {X : Sys Ω} {ε Λ : ℝ} {η p w : Width}

theorem prod_pad {g : ι → Equiv.Perm Site} (d : Pairwise fun i j => Disjoint ((L i).move (g i)).sites ((L j).move (g j)).sites) (α : ι → Cell G) :
    ∏ i, v.pad (L i) (α i) = sys (spaces fun i => (L i).move (g i)) (kernels (fun i => (L i).move (g i)) α v.pt) :=
  (prod_congr rfl fun i _ => (v.pad_move _ (g i) _).symm).trans (prod_sys d α v.pt)

theorem rank_prod_pad (f : ∀ i, S.Fits (L i) (α i)) : (∏ i, v.pad (L i) (α i)).rank = jets L α :=
  (map_prod (⟨⟨Sys.rank, Sys.rank_one⟩, Sys.rank_mul⟩ : Sys Ω →* ℝ) ..).trans (prod_congr rfl fun i _ => v.rank_pad (f i))

theorem source_pad (m : T ∈ v.frames) (β) : v.const (v.pad T β).source := Sys.source_mem_sys.2 (v.const_space m)

section
variable (m : ∀ i, L i ∈ v.frames)
include m

theorem source_prod_pad (α : ι → Cell G) : v.const (∏ i, v.pad (L i) (α i)).source :=
  prod_induction _ (fun X : Sys Ω => v.const X.source) (fun _ _ => Sys.source_mem_mul) (Sys.Over.one (F := ⊤)).1 fun i _ => v.source_pad (m i) _

variable (f : ∀ i, S.Fits (L i) (α i))
include f

theorem excess_kernels_le_generic (d : Pairwise fun i j => Disjoint (L i).sites (L j).sites) {Y} (c : v.const Y) (y) :
    exc Y (kernels L α y) ≤ exc Y (kernels L α v.pt) := by
  have e y : exc (Frame.block L α y) (Y.comap (.sumFst ι)) = exc (kernels L α y) Y := by
    have := rk_exact (.sumFst ι) (Frame.block L α y ⊓ Y.comap (.sumFst ι))
    rw [Lin.Sub.map_inf_comap, inf_assoc, inf_eq_right.2 (show Lin.Sub.ker _ ≤ Y.comap (.sumFst ι) from Lin.Sub.comap_mono _ bot_le)] at this
    rw [kernels, ← map_sumFst_pi, ← Frame.block, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact (.sumFst ι) (Frame.block L α y)]
  have r y : rk (kernels L α y) = 1 - ∏ i, (1 - (L i).unit * (G.vol (L i).width - (α i).area)) := by
    unfold kernels
    induction (univ : Finset ι) using Finset.cons_induction with
    | empty => simp
    | cons i s n h =>
      rw [sup_cons, prod_cons, (On.indep_compl ((L i).on_K ..) (on_sup (fun j m => d fun e : i = j => n (e ▸ m)) α y)).rk_sup, h, S.rk_K (f i), sub_sub_cancel]
  have h := (le_ciSup (f := fun y => exc (Frame.block L α y) (Y.comap (.sumFst ι)))
    ⟨1, Set.forall_mem_range.2 fun y => (e y).trans_le ((excess_le_rk₂ ..).trans (rk_le_one _))⟩ y).trans_eq
      (tendsto_nhds_unique (S.tendsto_excess₂ f _) (v.generic ι L α _ m (Class.comap _ c)))
  rw [e, e] at h
  linarith [excess_swap₂ (kernels L α y) Y, excess_swap₂ (kernels L α v.pt) Y, r y, r v.pt]

variable (t : T ∈ v.frames) (wide : S.bound • ∑ i, (α i).peak ≤ T.width)
include t wide

theorem star_le_width_mul_jets (i : ∀ i, InGraphs (α i) β (φ i)) (n : 0 ≤ Λ) : (v.pad T β * ∏ i, v.pad (L i) (φ i)).raw v.const Λ ≤
    T.unit * G.vol (T.width + ∑ i, ((L i).width + S.bound • (α i).peak)) * jets L α := by
  obtain ⟨g, r, d⟩ := Frame.exists_moves T.countable L
  have s : S.IsStar T (fun i => (L i).move (g i)) α := ⟨v.subset t, wide, fun i => (f i).move _, fun i => (r i).symm, d⟩
  have c : v.const (starRelations T (fun i => (L i).move (g i)) α) := sup_induction (Class.bot _) (fun _ a _ b => Class.sup _ a b) fun i u =>
    v.const_D t (v.move_mem (m i) _) (s.root i) ⟨s.mem, (f i).small,
      (smul_le_smul_of_nonneg_left (single_le_sum (f := fun j => (α j).peak) (fun j _ => (α j).peak_nonneg) u) S.bound_pos.le).trans wide⟩ (s.fits i)
  rw [v.prod_pad d, pad, sys_mul T.on_space (T.on_K ..) (on_spaces s.root) (on_kernels s.root ..), Sys.raw_sys_eq_unnormalisedHull]
  refine (rawHull_le n c).trans ?_
  rw [excess_eq_zero₂.2 (starRelations_le i _), mul_zero, add_zero]
  exact S.star_le s

theorem le_hull_star (hw : T.width + ∑ i, (L i).width = w) (hp : S.bound • (β.peak + ∑ i, (α i).peak) = p) (pw : p ≤ w) (b : S.Fits T β)
    (z : β ≠ 0) (z' : ∀ i, α i ≠ 0) (sm : β.star.supp ⊆ S.nhd) (le : ∀ i, φ i ≤ α i) (i : ∀ i, InGraphs (α i) β.star (φ i)) :
    G.vol (w - p) * (jets L φ / jets L α) - (G.vol (w + 2 * p) - G.vol w) ≤
      β.area * (v.pad T β * ∏ i, v.pad (L i) (α i)).hull v.const (G.vol (w + 2 * p) / β.area) := by
  obtain ⟨g, r, d⟩ := Frame.exists_moves T.countable L
  have s : S.IsStar T (fun i => (L i).move (g i)) α := ⟨v.subset t, wide, fun i => (f i).move _, fun i => (r i).symm, d⟩
  have := T.unit_pos; have := jets_pos L z'; have a := Cell.area_pos.2 z
  have c := Sys.source_mem_mul (v.source_pad t β) (v.source_prod_pad m α)
  rw [Sys.hull_eq_div, Sys.rank_mul, v.rank_pad b, v.rank_prod_pad f, ← div_le_iff₀' a, le_div_iff₀ (by positivity)]
  rw [v.prod_pad d, pad, sys_mul T.on_space (T.on_K ..) (on_spaces s.root) (on_kernels s.root ..)] at c ⊢
  rw [Sys.raw_sys_eq_unnormalisedHull]
  have p0 : 0 ≤ p := hp ▸ smul_nonneg S.bound_pos.le (add_nonneg β.peak_nonneg (sum_nonneg fun i _ => (α i).peak_nonneg))
  have := G.vol_nonneg (add_nonneg (p0.trans pw) (mul_nonneg zero_le_two p0))
  refine le_unnormalisedHull_of_le (Sys.source_mem_sys.1 c) (by positivity) fun Y y l => ?_
  have h := transfer s hw hp pw b z sm le i l fun x => by
    simpa only [kernels_option] using v.excess_kernels_le_generic (L := (Option.elim · T fun i => (L i).move (g i))) (α := (Option.elim · β α))
      (Option.rec t (fun i => v.move_mem (m i) _) ·) (Option.rec b s.fits ·) (pairwise_option s) y x
  change _ * (_ * jets L φ - _) ≤ _ * exc Y (T.K v.pt β ⊔ kernels (fun i => (L i).move (g i)) α v.pt) + _ * (_ * jets L α) at h
  field_simp
  linarith

end
variable {v} (pos : η.Pos)
include pos

theorem thin_fits_all : ∀ᶠ β in G.thin, ∀ T ∈ v.frames, T.width = η → S.Fits T β :=
  let ⟨_, m, e⟩ := S.exists_frame pos
  (S.thin_fits m).mono fun _ f _ t h => f.of_width_le (v.subset t) (e.trans h.symm).le

theorem HasWidth.hull_le (h : v.HasWidth X w) (e : 0 < ε) : ∀ᶠ β : Cell G in G.thin, ∀ T ∈ v.frames, T.width = η → ∀ Λ ≥ 0,
    β.area * (v.pad T β * X).hull v.const (Λ / β.area) ≤ G.vol (η + w) + ε + ε * Λ := by
  have w0 := pos.add h.nonneg
  have := G.vol_pos w0
  obtain ⟨ι, _, L, α, s, l, rfl⟩ := h
  have a := jets_pos L s.ne_zero
  have b := S.bound_pos
  have z : 0 ≤ ∑ i, (α i).peak := sum_nonneg fun i _ => (α i).peak_nonneg
  obtain ⟨δ, near, d⟩ := (((Stars.tendsto_jets L α).eventually (le_mem_nhds (sub_lt_self _ (mul_pos e a)))).and self_mem_nhdsWithin).exists
  have lim : Tendsto (fun γ : Cell G => G.vol (η + w + 2 * S.bound • γ.peak)) G.thin (𝓝 (G.vol (η + w))) :=
    (Continuous.tendsto' (f := fun t => G.vol (η + w + 2 * S.bound • t)) (by fun_prop) _ _ (by simp)).comp Cell.tendsto_peak_thin
  obtain ⟨γ, i, γ0, sm, fit, wd⟩ := ((eventually_all.2 fun i => ((α i).inside_lower d).inGraphs).and (Cell.thin_ne_zero.and ((Cell.thin_support S.nhd_mem).and
    ((Cell.tendsto_star_thin.eventually (v.thin_fits_all pos)).and (lim.eventually (gt_mem_nhds (lt_add_of_pos_right _ e))))))).exists
  have ar := Cell.area_pos.2 γ0
  obtain ⟨τ, big, t⟩ := ((((γ.tendsto_area_lower.const_mul _).eventually (lt_mem_nhds (mul_lt_mul_of_pos_right wd ar))).filter_mono
    nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  obtain ⟨R, r, wr⟩ := v.exists_frame (((Cell.peak_pos.2 γ0).add z).smul b)
  filter_upwards [(γ.inside_lower t).inGraphs, v.thin_fits_all pos, Cell.thin_ne_zero]
  rintro β j f β0 T m rfl Λ n
  have := T.unit_pos; have := R.unit_pos; have := Cell.area_pos.2 β0
  have n' : 0 ≤ Λ / β.area := by positivity
  have h₁ := v.star_le_width_mul_jets (L := (Option.elim · T L)) (α := (Option.elim · γ.star α)) (φ := (Option.elim · β fun i => (α i).lower δ))
    (Option.rec m s.mem ·) (Option.rec (fit T m rfl) s.fits ·) r (by simp [wr])
    (Option.rec (inGraphs_star.2 j) (fun k => (i k).mono le_rfl (γ.lower_le_self τ) le_rfl) ·) n'
  simp only [jets, Fintype.prod_option, Fintype.sum_option, Option.elim, Cell.area_star, Cell.peak_star] at h₁
  rw [mul_comm (v.pad R _), ← jets] at h₁
  replace h₁ := (Sys.unnormalizedHull_le_mul v.rich (Sys.source_mem_mul (v.source_pad m β) (v.source_prod_pad s.mem _)) (v.source_pad r _) n').trans h₁
  rw [v.rank_pad (Frames.Fits.lower ⟨v.subset r, sm, wr ▸ smul_le_smul_of_nonneg_left (le_add_of_nonneg_right z) b.le⟩ τ)] at h₁
  replace h₁ : (v.pad T β * ∏ i, v.pad (L i) ((α i).lower δ)).raw v.const (Λ / β.area) ≤ (G.vol (T.width + w) + ε) * (T.unit * jets L α) := by
    have := G.vol_pos (w0.add (mul_nonneg zero_le_two (smul_nonneg b.le γ.peak_nonneg)))
    have : 0 < (γ.lower τ).area := pos_of_mul_pos_right (big.trans_le' (by positivity)) (by positivity)
    refine le_of_mul_le_mul_right (h₁.trans ?_) (by positivity)
    calc _ ≤ R.unit * G.vol (T.width + w + 2 * S.bound • γ.peak) * (T.unit * γ.area * jets L α) := by
           gcongr _ * ?_ * _
           rw [sum_add_distrib, ← mul_sum, ← smul_sum] at l
           rw [sum_add_distrib, ← smul_sum]
           refine G.vol_mono (add_nonneg R.width_pos.le (add_nonneg (add_nonneg pos.le (smul_nonneg b.le γ.peak_nonneg))
             (add_nonneg (sum_nonneg fun i _ => (L i).width_pos.le) (smul_nonneg b.le z)))) ?_
           grw [← l, wr, smul_add]; exact le_of_eq (by ring)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left big.le (show 0 ≤ R.unit * T.unit * jets L α by positivity)]
  obtain ⟨g, -, dj⟩ := Frame.exists_moves Set.countable_empty L
  have h₂ := Sys.mul_le_add_inf (Sys.source_mem_sys.1 (v.prod_pad dj α ▸ v.source_prod_pad s.mem α)) (v.source_pad m β) n'
    (Stars.kernels (fun i => (L i).move (g i)) α v.pt) (Stars.kernels (fun i => (L i).move (g i)) (fun i => (α i).lower δ) v.pt)
  rw [excess_inf_eq_sub₄ (kernels_anti (fun i => (α i).lower_le_self δ) _), ← Sys.rank_sys, ← Sys.rank_sys, ← v.prod_pad dj, ← v.prod_pad dj,
    v.rank_prod_pad s.fits, v.rank_prod_pad fun i => (s.fits i).lower δ, v.rank_pad (f T m rfl), ← mul_comm (v.pad T β), ← mul_comm (v.pad T β)] at h₂
  grw [Sys.hull_eq_div, Sys.rank_mul, v.rank_prod_pad s.fits, v.rank_pad (f T m rfl), h₂, h₁, _root_.sub_le_comm.1 near]
  exact le_of_eq (by field_simp)

theorem Leaves.le_hull (s : v.Leaves L α) (hw : η + ∑ i, (L i).width = w) (hp : S.bound • ∑ i, (α i).peak = p) (wide : p ≤ η) (e : 0 < ε) :
    ∀ᶠ β : Cell G in G.thin, ∀ T ∈ v.frames, T.width = η → ∀ Λ ≥ 0,
      min Λ (G.vol w) - G.slack w p - ε ≤ β.area * (v.pad T β * ∏ i, v.pad (L i) (α i)).hull v.const (Λ / β.area) := by
  have a := jets_pos L s.ne_zero
  have p0 : 0 ≤ ∑ i, (α i).peak := sum_nonneg fun i _ => (α i).peak_nonneg
  have p1 : p ≤ ∑ i, (L i).width := by rw [← hp, smul_sum]; exact sum_le_sum fun i _ => (s.fits i).wide
  have w0 : w.Pos := hw ▸ pos.add (sum_nonneg fun i _ => (L i).width_pos.le)
  let F (p : Width) (r : ℝ) := G.vol (w + 2 * p) - (G.vol (w - p) * (r / jets L α) - (G.vol (w + 2 * p) - G.vol w))
  have l : F p (jets L α) < G.slack w p + ε := by simp only [F, div_self a.ne', DimGroup.slack]; linarith
  obtain ⟨δ, near, d⟩ := (((((show Continuous (F p) by fun_prop).tendsto _).comp (Stars.tendsto_jets L α)).eventually (gt_mem_nhds l)).and
    self_mem_nhdsWithin).exists
  have lim : Tendsto (fun β : Cell G => S.bound • (β.peak + ∑ i, (α i).peak)) G.thin (𝓝 p) := by
    simpa [hp] using (Cell.tendsto_peak_thin.add_const (∑ i, (α i).peak)).const_smul S.bound
  filter_upwards [(((show Continuous (F · _) by fun_prop).tendsto _).comp lim).eventually (gt_mem_nhds near), v.thin_fits_all pos, Cell.thin_ne_zero,
    Cell.tendsto_star_thin.eventually ((Cell.thin_support S.nhd_mem).and (eventually_all.2 fun i => ((α i).inside_lower d).inGraphs))]
  rintro β k f z i T t rfl Λ n
  have h := v.le_hull_star s.mem s.fits t (hp ▸ wide) hw rfl (by rw [smul_add, hp, ← hw]; exact add_le_add (f T t rfl).wide p1) (f T t rfl) z s.ne_zero i.1
    (fun i => (α i).lower_le_self δ) i.2
  have o := (v.over_pad t (f T t rfl) z).top.mul s.width.over.top
  have b := Cell.area_pos.2 z
  have q0 : 0 ≤ S.bound • (β.peak + ∑ i, (α i).peak) := smul_nonneg S.bound_pos.le (add_nonneg β.peak_nonneg p0)
  simp only [Function.comp, F] at k
  generalize S.bound • (β.peak + ∑ i, (α i).peak) = q at *
  have m : 0 ≤ min Λ (G.vol w) / β.area := by have := G.vol_pos w0; positivity
  have h₁ := (o.hull_le_add m (div_le_div_of_nonneg_right (min_le_of_right_le (G.vol_mono w0.le (le_add_of_nonneg_right (mul_nonneg zero_le_two q0)))) b.le)).trans
    (add_le_add (Sys.hull_mono m (div_le_div_of_nonneg_right (min_le_left ..) b.le)) le_rfl)
  replace h₁ := mul_le_mul_of_nonneg_left h₁ b.le
  rw [mul_add, ← sub_div, mul_div_cancel₀ _ b.ne'] at h₁
  linarith

end SteinbergForms.Variety.Var
