import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Holder.VanishingCorank

noncomputable section
namespace SteinbergRankThree.Descent.Tower.Holder
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Hulls Stars Filter Topology Finset Surface Var Hodge Hodge.Variety

variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {G : HaarGroup} {P P' : Type} [MulAction G P] [MulAction G P']
  {T L : Frame Ω G P} {α β γ φ : Profile G} {Λ κ θ : ℝ}

theorem prod_sys_on {ι : Type} {Z : ι → Set Site} {N A : ι → Ω.Sub Unit} (d : Pairwise fun i j => Disjoint (Z i) (Z j)) (n : ∀ i, On (Z i) (N i))
    (a : ∀ i, On (Z i) (A i)) (s : Finset ι) : ∏ i ∈ s, sys (N i) (A i) = sys (s.inf N) (s.sup A) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons i s m h =>
    have e j (k : j ∈ s) : Z j ⊆ (Z i)ᶜ := (d fun e : j = i => m (e ▸ k)).subset_compl_right
    rw [prod_cons, h, inf_cons, sup_cons,
      sys_mul (n i) (a i) (Class.finsetInf _ fun j k => On.mono (n j) (e j k)) (Class.finsetSup _ fun j k => On.mono (a j) (e j k))]

variable [Complete Ω] [Complete Ω'] {S : Surface Ω G P} {S' : Surface Ω' G P'} {v : S.Var} {v' : S'.Var} (f : v.Map v') (z : PartialFieldEmb v.field Ω')

def cell (L : Frame Ω G P) (γ α : Profile G) : Sys Ω' := sys (z (L.K v.pt γ)) (f.emb (L.K v.pt α))

theorem cell_move (l : L ∈ v.frames) (g) : cell f z (L.move g) γ α = cell f z L γ α := by
  rw [cell, Frame.move_K, Frame.move_K, z.map_perm g (v.field_K l _), f.emb.map_perm g (v.field_K l _), sys_perm, cell]

variable [IsRich Ω] [v.Pointed] (c : ∀ X : Ω.Sub Unit, v.const X → z X = f.emb X) (l : L ∈ v.frames) (g : S.Fits L γ)
include c l g

theorem hull_cell_le (t : T ∈ v.frames) (b : S.Fits T β) (a : S.Fits L α) (b0 : β ≠ 0) (a0 : α ≠ 0) (le : φ ≤ γ) (h : Margin α φ γ)
    (full : (cell f z L γ α).rank = L.unit * α.area) (m : ℕ) (p : 0 < Λ) (k : κ ∈ Set.Ioc 0 1) (th : θ ∈ Set.Icc 0 1)
    (big : κ * (T.width + m * L.width) ^ 2 ≤ m ^ 2 * φ.area) (few : (v.pad T β * v.pad L α ^ m).hull v.const (8 * Λ) < (1 + θ) * Λ) :
    ((v.pad T β).map f.emb.toPPoint * cell f z L γ α ^ m).hull v'.const Λ ≤ (1 + θ - κ / 200) * Λ := by
  obtain ⟨σ, -, d⟩ := Frame.exists_moves Set.countable_empty fun i : Option (Fin m) => i.elim T fun _ => L
  have mem (i : Option (Fin m)) : (i.elim T fun _ => L).move (σ i) ∈ v.frames := v.move_mem (by cases i <;> assumption) _
  have r : 0 < T.unit * β.area * (L.unit * α.area) ^ m := mul_pos (mul_pos T.unit_pos (area_pos.2 b0)) (pow_pos (mul_pos L.unit_pos (area_pos.2 a0)) m)
  have pads := v.prod_pad d (Option.elim · β fun _ => α)
  simp only [Fintype.prod_option, Option.elim_none, Option.elim_some, Fin.prod_const] at pads
  rw [Sys.hull_eq_div, Sys.rank_mul, Sys.rank_pow, v.rank_pad b, v.rank_pad a, div_lt_iff₀ r, pads, Sys.raw_sys_eq_unnormalisedHull] at few
  have sm : m • φ = (m : ℝ) • φ := by ext; simp
  obtain ⟨Q, q, h⟩ := exists_relations (α := (Option.elim · β fun _ => α)) (γ := (Option.elim · 0 fun _ => γ)) (φ := (Option.elim · 0 fun _ => φ)) mem d
    (Option.rec (b.move _) (fun _ => a.move _) ·) (Option.rec ((S.fits_zero b.mem).move _) (fun _ => g.move _) ·) (Option.rec le_rfl (fun _ => le) ·)
    (Option.rec (by simp [Margin]) (fun _ => h) ·) (Option.rec b0 (fun _ => a0) ·) p k th (by simpa [sm] using big) (by simpa [Stars.jets] using few)
  have cells := prod_sys_on d (fun i => z.toPPoint.on (v.field_K (mem i) (i.elim 0 fun _ => γ)) (Frame.on_K ..))
    (fun i => f.emb.toPPoint.on (v.field_K (mem i) (i.elim β fun _ => α)) (Frame.on_K ..)) univ
  change ∏ i, cell f z _ _ _ = sys (univ.inf fun i => z _) (univ.sup fun i => f.emb _) at cells
  simp only [Fintype.prod_option, Option.elim_none, Option.elim_some, cell_move f z l, cell_move f z t, Fin.prod_const] at cells
  have first : (v.pad T β).map f.emb.toPPoint = cell f z T 0 β := by
    rw [cell, T.K_zero, c _ (v.const_space t)]; exact Sys.map_sys _ (v.const_le (v.const_space t)) (v.field_K t _)
  rw [Sys.hull_eq_div, Sys.rank_mul, Sys.rank_pow, full, Sys.rank_map _ v.const_le (v.over_pad t b b0), v.rank_pad b, div_le_iff₀ r, first, cells, Sys.raw_sys_eq_unnormalisedHull,
    ← z.map_finsetInf fun i _ => v.field_K (mem i) _, ← f.emb.map_finsetSup fun i _ => v.field_K (mem i) _]
  refine (rawHull_le p.le (f.const q)).trans ?_
  rw [f.emb.exc_apply_apply (v.const_le q) (Class.finsetSup _ fun i _ => v.field_K (mem i) _), ← c _ q,
    z.exc_apply_apply (Class.finsetInf _ fun i _ => v.field_K (mem i) _) (v.const_le q)]
  exact h.trans (by simp [Stars.jets])

theorem volume_cell_le [IsRich Ω'] [v'.Pointed] (g0 : γ ≠ 0) : ∀ᶠ α in thin G, v'.variety.Finite (cell f z L γ α) →
    (cell f z L γ α).rank = L.unit * α.area → v'.variety.cls (cell f z L γ α) ⬝ v'.variety.cls (cell f z L γ α) ≤ L.width ^ 2 - γ.area / 3200 := by
  have pos := area_pos.2 g0; have w := L.width_pos
  obtain ⟨δ, d, half⟩ := γ.exists_lower_area (half_pos pos)
  have top : γ.area ≤ L.width ^ 2 := sub_nonneg.1 (nonneg_of_mul_nonneg_right (S.rk_K g v.pt ▸ rk_nonneg _) L.unit_pos)
  obtain ⟨θ, t, area⟩ : ∃ θ > 0, γ.area = 6400 * θ * L.width ^ 2 := ⟨γ.area / 6400 / L.width ^ 2, by positivity, by field_simp⟩
  have t1 : 6400 * θ ≤ 1 := le_of_mul_le_mul_right (by linarith) (pow_pos w 2)
  have e : 0 < θ * L.width ^ 2 := by positivity
  have lim := (v.tower.tendsto_width L.width).pow 2
  simp only [Level.thin_bot] at lim
  filter_upwards [S.thin_fits g.mem, thin_ne_zero, (γ.inside_lower d).margin_left, lim.eventually_lt_const (lt_add_of_pos_right _ (half_pos e))]
    with α a a0 margin narrow x full
  obtain ⟨η, vol, ⟨n, lt⟩, narrow⟩ := ((hasVolume x _ (sq_nonneg L.width) _ e).and (Eventually.and (Ioo_mem_nhdsGT w) (nhdsWithin_le_nhds
    ((Continuous.tendsto' (f := fun η : ℝ => (η + (L.width + 2 * S.bound * α.peak)) ^ 2) (by fun_prop) 0 _ (by rw [zero_add])).eventually_lt_const narrow)))).exists
  obtain ⟨m, vol, one⟩ := (vol.and ((tendsto_natCast_atTop_atTop.atTop_mul_const w).eventually_ge_atTop (1 : ℝ))).exists
  have m0 : (0 : ℝ) < m := pos_of_mul_pos_left (one_pos.trans_le one) w.le
  obtain ⟨T, mem, width⟩ := v.exists_frame (mul_pos n m0)
  obtain ⟨T', mem', width', -, map⟩ := f.map_pad mem
  obtain ⟨β, vol, few, b⟩ := ((v'.tower.eventually_pads.1 vol T' mem' (width'.trans ((one_mul _).trans width))).and
    ((((width_pad l a a0 Level.bot_fixes).pow m).hull_le v.tower.small (mul_pos n m0) (ε := θ / 18) (by positivity)).and (v.tower.thin_fits mem))).exists
  have b0 := area_pos.2 b.ne_zero
  have h := hull_cell_le f z c l g mem b.fits a b.ne_zero a0 (γ.lower_le_self δ) margin full m (Λ := 1 / β.area * m ^ 2 * L.width ^ 2) (κ := 800 * θ)
    (by positivity) ⟨by positivity, by linarith⟩ ⟨t.le, by linarith⟩ (by grw [width, lt, ← half, area]; exact le_of_eq (by ring)) <| by
      replace few := few T mem width (8 * m ^ 2 * L.width ^ 2) (by positivity)
      rw [show 8 * (1 / β.area * m ^ 2 * L.width ^ 2) = 8 * m ^ 2 * L.width ^ 2 / β.area by ring]
      refine lt_of_mul_lt_mul_left (few.trans_lt ?_) b0.le
      linear_combination (norm := (apply le_of_eq; field)) mul_lt_mul_of_pos_left narrow (pow_pos m0 2) + θ / 18 * one_le_pow₀ one (n := 2)
  rw [map, Scaling.one_app] at h
  replace vol := (abs_le.1 vol).1
  simp only [Stage.variety_const] at vol
  grw [h] at vol
  have : min (v'.variety.cls (cell f z L γ α) ⬝ v'.variety.cls (cell f z L γ α)) (L.width ^ 2) ≤ L.width ^ 2 - 2 * θ * L.width ^ 2 := by
    linear_combination (norm := (apply le_of_eq; field)) vol
  rcases min_le_iff.1 this with h | h <;> linarith

end SteinbergRankThree.Descent.Tower.Holder
