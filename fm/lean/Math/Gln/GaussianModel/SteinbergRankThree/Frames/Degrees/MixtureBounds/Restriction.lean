import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.MixtureBounds.Submodularity
import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.StableRadius
import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.Mixtures

noncomputable section

namespace SteinbergRankThree.Twisted
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Divisor Hulls Hodge Hodge.Variety Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {ξ : V.Cl} {R U : Set Site} {N W J A W' K Q Δ Y : Ω.Sub Unit} {a : Ω.Sub Unit → ℝ}
  {c D z ε η b : ℝ} {f : Ω.Map Unit Unit}

structure Shares (ξ : V.Cl) (R : Set Site) (N : Ω.Sub Unit) (a : Ω.Sub Unit → ℝ) (W J A : Ω.Sub Unit) (c D : ℝ) : Prop where
  on_N : On R N
  const_N : V.const N
  on_W : On Rᶜ W
  const_W : V.const W
  on_J : On Rᶜ J
  le : J ≤ A
  tame : Tame V (sys (N ⊓ W) A)
  degree : ξ ⬝ V.chern (sys (N ⊓ W) A) ≤ D * (a N * c)
  share {Y : Ω.Sub Unit} : On R Y → exc (Y ⊓ W) A = a Y * c

theorem image_inf (y : On R Y) (w : On Rᶜ W) (o : On Rᶜ f.graph) : f.image (Y ⊓ W) = Y ⊓ f.image W := by
  refine eq_of_le_of_rk_le (le_inf (f.gc.l_le (inf_le_left.trans (Including.le_preimage (On.indep_compl y o).symm))) (f.image_mono inf_le_right)) ?_
  rw [(On.indep_compl y (Class.HasMap.image o w)).rk_inf, f.rk_image, f.rk_image, inf_comm,
    excess_inf_eq_mul_rk₂ w (Class.HasMap.preimage o (Class.bot _)) (by simpa), mul_comm]

namespace Shares
variable (s : Shares ξ R N a W J A c D)
include s

theorem mul (x : V.Finite (sys W' K)) (l : ξ ⬝ V.cls (sys W' K) ≤ z) (w' : On U W') (k : On U K) (d : Disjoint R U) (w : On Uᶜ W) (o : On Uᶜ A) :
    Shares ξ R N a (W ⊓ W') (J ⊔ K) (A ⊔ K) (c * exc W' K) (D + z) := by
  have e {Y} (y : On R Y) : sys (Y ⊓ W) A * sys W' K = sys (Y ⊓ (W ⊓ W')) (A ⊔ K) := by
    rw [sys_mul_of_disjoint disjoint_compl_left (Class.inf _ (On.compl y d.symm) w) o w' k, inf_assoc]
  have ⟨t, h⟩ := s.tame.mul x
  rw [e s.on_N] at t h
  refine ⟨s.on_N, s.const_N, Class.inf _ s.on_W (On.compl w' d), Class.inf _ s.const_W (Sys.over_sys.1 x.over).1, Class.sup _ s.on_J (On.compl k d),
    sup_le_sup_right s.le _, t, ?_, fun y => by simpa [s.share y, mul_assoc] using (congrArg Sys.rank (e y)).symm⟩
  simp only [h, dot_smul, dot_add, Sys.rank_sys]
  have := exc_nonneg W' K
  have := exc_nonneg (N ⊓ W) A
  grw [s.degree, l, s.share s.on_N]; linarith

theorem pull (nef : Nef ξ) (k : V.const f.graph) (o : On Rᶜ f.graph) (n : V.const W') (w : On Rᶜ W') (l : f.image W' ≤ W) (g : W ≤ f.image W' ⊔ J) :
    Shares ξ R N a W' (f.preimage J) (f.preimage A) c D := by
  have ⟨t, h⟩ := s.tame.sub (Class.inf _ s.const_N (Class.HasMap.image k n)) (inf_le_inf_left N l)
  have e {Y} (y : On R Y) : exc (Y ⊓ W') (f.preimage A) = exc (Y ⊓ f.image W') A := by rw [← Including.excess_image_eq_excess_preimage₄, image_inf y w o]
  have ⟨t, h'⟩ := t.of_into (into_sys k (image_inf s.on_N w o).le (e s.on_N) (by simp)) (Class.inf _ s.const_N n)
    (Class.HasMap.preimage (V.le k) (tame_sys.1 t).2.1) (by simp [e s.on_N])
  refine ⟨s.on_N, s.const_N, w, n, Class.HasMap.preimage o s.on_J, f.preimage_mono s.le, t, (nef.dot_le (h'.trans h)).trans s.degree, fun {Y} y => ?_⟩
  rw [e y, ← s.share y]
  refine (excess_mono₃ (inf_le_inf_left _ l) le_rfl).antisymm ((excess_mono₃ (inf_le_inf_left _ g) le_rfl).trans ?_)
  grw [Indep.inf_sup (On.indep_compl y (Class.HasMap.image o w)) (On.indep_compl y s.on_J), excess_sup_le₂, excess_eq_zero₂.2 (inf_le_right.trans s.le), add_zero]

theorem quot (nef : Nef ξ) (k : V.const Δ) (o : On Rᶜ Δ) (l : Δ ≤ W) (g : W ⊓ K ≤ Δ ⊔ J) (e : exc Δ J ≤ ε * c) (p : 0 < c) (d : 0 ≤ D + η) (m : ε < a N)
    (small : (D + η) * ε ≤ η * a N) : ∃ A, N ⊓ W ⊓ K ≤ A ∧ Tame V (sys (N ⊓ W) A) ∧ ξ ⬝ V.cls (sys (N ⊓ W) A) ≤ D + η ∧
      ∀ Y, On R Y → |exc (Y ⊓ W) A / c - a Y| ≤ ε := by
  have ⟨t, h⟩ := s.tame.quot (Class.inf _ s.const_N k) (inf_le_inf_left N l)
  have lo {Y} (y : On R Y) : (a Y - ε) * c ≤ exc (Y ⊓ W) (A ⊔ N ⊓ Δ) := by
    linarith [s.share y, excess_triangle₄ (Y ⊓ W) (A ⊔ N ⊓ Δ) A, excess_sup_le₂ A (N ⊓ Δ) A, excess_self₃ A, excess_mono₃ (inf_le_right (a := N) (b := Δ)) s.le]
  refine ⟨A ⊔ N ⊓ Δ, ?_, t, ?_, fun Y y => ?_⟩
  · grw [inf_assoc, g, Indep.inf_sup (On.indep_compl s.on_N o) (On.indep_compl s.on_N s.on_J)]
    have := s.le; order
  · replace h := (nef.dot_le h).trans s.degree
    rw [chern, dot_smul, Sys.rank_sys] at h
    refine le_of_mul_le_mul_left (h.trans ?_) ((mul_pos (sub_pos.2 m) p).trans_le (lo s.on_N))
    linear_combination mul_le_mul_of_nonneg_left (lo s.on_N) d + c * small
  have := s.share y ▸ excess_mono₃ (le_refl (Y ⊓ W)) (le_sup_left (a := A) (b := N ⊓ Δ))
  rw [div_sub' p.ne', abs_div, abs_of_pos p, div_le_iff₀ p, abs_le]
  constructor <;> linarith [lo y]

end Shares

variable [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} {T L T₀ : Frame Ω G P} {β : Profile G}

theorem thin_diagonal (m : T ∈ v.frames) (m' : L ∈ v.frames) (t : S.Fits T β) (l : S.Fits L β) (z : β ≠ 0) (d : Disjoint L.sites T.sites)
    (q : v.const Q) (o : On (L.sites ∪ T.sites)ᶜ Q) (e : 0 < ε) : ∀ᶠ γ : Profile G in thin G, ∃ Δ, v.const Δ ∧ On (L.sites ∪ T.sites) Δ ∧
      Δ ⊓ Q ≤ T.space ⊓ Q ⊓ L.space ∧ T.space ⊓ Q ⊓ L.space ⊓ (T.K v.pt β ⊔ L.K v.pt γ) ≤ Δ ⊓ Q ⊔ L.K v.pt γ ∧
        exc (Δ ⊓ Q) (T.K v.pt β ⊔ L.K v.pt γ) ≤ ε * (exc T.space (T.K v.pt β) * rk Q * exc L.space (L.K v.pt γ)) := by
  obtain ⟨δ, p, area⟩ := exists_lower_area β (mul_pos e (area_pos.2 z))
  filter_upwards [(inside_lower β p).margin_right, S.thin_fits l.mem] with γ margin c
  have h := S.le_D_sup (A := 0) (l.lower δ) (t.lower δ) d c v.pt (margin_mono margin le_rfl tsub_le_self le_rfl)
  rw [L.K_zero] at h
  have le := L.D_le T (β.lower δ)
  have oD := L.on_D T (β.lower δ)
  refine ⟨_, v.const_D m' m d (l.lower δ) (t.lower δ), oD, by order, ?_, ?_⟩
  · have h₁ := kernel_inf_sup L.on_space (L.on_K v.pt γ) (On.compl T.on_space d) (On.compl (T.on_K v.pt β) d)
    have h₂ := Indep.sup_inf (On.indep_compl oD o) (On.indep_compl (On.inl (L.on_K v.pt γ)) o)
    have : L.space ⊓ T.space ⊓ (L.K v.pt γ ⊔ T.K v.pt β) ≤ L.D T (β.lower δ) ⊔ L.K v.pt γ := by
      rw [h₁, inf_eq_right.2 (T.K_le ..)]
      exact sup_le (by order) (h.trans (sup_le_sup_left inf_le_left _))
    exact le_trans (le_inf (le_trans (by order) this) (by order)) (h₂.trans_le (sup_le_sup_left inf_le_left _))
  have h₁ := S.excess_diagonal_jets₂ (l.lower δ) (t.lower δ) d c v.pt
  have h₂ := Frame.excess_box₃ d v.pt γ β
  have h₃ : exc (L.D T (β.lower δ)) (T.K v.pt β ⊔ L.K v.pt γ) ≤ exc (L.D T (β.lower δ) ⊔ L.K v.pt γ ⊓ T.space) (L.box T v.pt γ β) :=
    excess_mono₃ le_sup_left (by unfold Frame.box; order)
  rw [excess_of_ge₂ (b := L.box ..) (sup_le le_sup_right h)] at h₃
  rw [excess_of_ge₂ (sup_le le (inf_le_inf_right _ (L.K_le ..)))] at h₁
  rw [excess_of_ge₂ (L.box_le ..), S.exc_K c, S.exc_K t] at h₂
  rw [excess_inf_eq_mul_rk₂ oD (Class.sup _ (On.inr (T.on_K ..)) (On.inl (L.on_K ..))) o, S.exc_K c, S.exc_K t]
  have := rk_nonneg Q; have := L.unit_pos; have := T.unit_pos; have := γ.area_nonneg
  linear_combination rk Q * (h₃ + h₂ - h₁ + L.unit * γ.area * T.unit * area)

variable [v.Pointed]

theorem Shares.exists_flat (s : Shares v.H R N a W K A (exc W K) D) (r : R.Countable) (x : (sys W K).Over v.const v.field) (m₀ : T₀ ∈ v.frames)
    (has : ∀ ε > 0, ∀ᶠ β in thin G, v.Has ε b β (v.pad T₀ β * sys W K)) (d : 0 ≤ D) (p : 0 < a N) (h : 0 < η) :
    ∃ W K A, v.Flat (sys W K) (2 * b) (2 * η) ∧ On Rᶜ W ∧ On Rᶜ K ∧ N ⊓ W ⊓ K ≤ A ∧ Tame v.variety (sys (N ⊓ W) A) ∧
      v.H ⬝ v.variety.cls (sys (N ⊓ W) A) ≤ D + T₀.width + b + 3 * η ∧ ∀ Y, On R Y → |exc (Y ⊓ W) A / exc W K - a Y| ≤ η := by
  have nef : Nef v.H := v.tower.nef_H
  have b0 : 0 < b := let ⟨_, k⟩ := (has 1 one_pos).exists; let ⟨T, _, w, _⟩ := k.into 2 one_lt_two; w ▸ T.width_pos
  have w0 := T₀.width_pos
  have lim (k : ℝ) : Tendsto (fun ε : ℝ => k * ε) (𝓝[>] 0) (𝓝 0) := ((continuous_const_mul k).tendsto' 0 0 (mul_zero k)).mono_left nhdsWithin_le_nhds
  obtain ⟨ε, e0, e1, e2, e3⟩ := (eventually_mem_nhdsWithin.and (((lim 6).eventually_le_const h).and (((lim 6).eventually_lt_const p).and
    ((lim (6 * (D + T₀.width + b + 3 * η))).eventually_le_const (mul_pos h p))))).exists
  replace e0 : 0 < ε := e0
  obtain ⟨β, has, flat₀, flat⟩ := ((has ε e0).and ((v.eventually_flat_pad w0 h).and (v.eventually_flat_pad b0 h))).exists
  have fresh {U : Set Site} (u : U.Countable) {T} (m : T ∈ v.frames) : ∃ T' ∈ v.frames, T'.width = T.width ∧ Disjoint U T'.sites ∧
      v.pad T' β = v.pad T β := let ⟨g, d⟩ := Site.exists_disjoint T.countable u; ⟨T.move g, v.move_mem m g, rfl, d, v.pad_move ..⟩
  have large (W K A : Ω.Sub Unit) {U : Set Site} (u : U.Countable) : ∃ U' : Set Site, U'.Countable ∧ U ⊆ U' ∧ On U' W ∧ On U' K ∧ On U' A :=
    Site.exists_large ((Site.eventually_subset u).and ((eventually_on W).and ((eventually_on K).and (eventually_on A))))
  obtain ⟨W, K, A, eq, s⟩ : ∃ W' K' A, v.pad T₀ β * sys W K = sys W' K' ∧ Shares v.H R N a W' K' A (exc W' K') (D + (T₀.width + η)) := by
    obtain ⟨U, u, sub, oW, oK, oA⟩ := large W K A r
    obtain ⟨T, m, w, d, eq⟩ := fresh u m₀
    have := s.mul (flat₀ T m w).finite (flat₀ T m w).dot_le T.on_space (T.on_K ..) (d.mono_left sub) (On.compl oW d.symm) (On.compl oA d.symm)
    rw [← excess_inf_sup_of_on_compl₂ oW oK (On.compl T.on_space d) (On.compl (T.on_K ..) d)] at this
    exact ⟨_, _, _, by rw [← eq, mul_comm]; exact sys_mul_of_disjoint d oW oK T.on_space (T.on_K ..), this⟩
  rw [eq] at has
  obtain ⟨T', m', w', fit, into⟩ := has.into (2 * ε) (by linarith)
  obtain ⟨T, m, w, dT, eT⟩ := fresh r m'
  replace fit := fit.of_width_le (v.subset m) w.ge
  rw [w'] at w; rw [← eT] at into
  obtain ⟨U, u, sub, oW, oK, oA⟩ := large W K A T.countable
  have oT := T.on_space
  have oβ := T.on_K v.pt β
  obtain ⟨Q, Q', f, q, q', z, z', oQ, oQ', rank, kf, of, le, gen, -, near⟩ := into.exists_spectators v.rich v.variety.swaps (v.over_pad m fit has.ne_zero)
    has.over (δ := 5 * ε) (by linarith) r (u.mono (Set.inter_subset_left (t := Rᶜ))) (by grind)
    ⟨by sites, by sites, On.inter oW s.on_W, On.inter oK s.on_J⟩
  have cQ {Q} (q : v.const Q) (z : Q ≠ ⊥) : v.Flat (sys Q ⊥) 0 0 := .const (Sys.over_const q z)
  have s₂ := s.mul (cQ q' z').finite (cQ q' z').dot_le oQ' (Class.bot _) (by sites) (by sites) (by sites)
  rw [sup_bot_eq, sup_bot_eq, excess_bot₂, ← rank] at s₂
  replace s₂ := s₂.pull nef kf of (Class.inf _ (v.const_space m) q) (by sites) le gen
  generalize f.preimage A = A' at s₂
  generalize f.preimage K = J at s₂ near
  obtain ⟨U', u', sub', oQ₁, oJ, oA'⟩ := large Q J A' (r.union T.countable)
  obtain ⟨L, mL, wL, dL⟩ := v.exists_frame_off u' b0
  obtain ⟨γ, flatL, Δ, kΔ, oΔ, l, g, small⟩ := ((v.eventually_flat_pad b0 h).and (thin_diagonal m mL fit
    (fit.of_width_le (v.subset mL) (w.trans wL.symm).le) has.ne_zero (by sites) q (by sites) e0)).exists
  replace flatL := flatL L mL wL
  have oL := L.on_space
  have oγ := L.on_K v.pt γ
  have s₃ := s₂.mul flatL.finite flatL.dot_le oL oγ (by sites) (by sites) (by sites)
  have eq : v.pad T β * sys Q ⊥ * v.pad L γ = sys (T.space ⊓ Q ⊓ L.space) (T.K v.pt β ⊔ L.K v.pt γ) := by
    rw [Surface.Var.pad, sys_mul oT oβ (by sites) (Class.bot _), sup_bot_eq]
    exact sys_mul_of_disjoint dL.symm (by sites) (by sites) oL oγ
  have fl := eq ▸ ((flat T m w).mul (cQ q z)).mul flatL
  have rank : exc T.space (T.K v.pt β) * rk Q * exc L.space (L.K v.pt γ) = exc (T.space ⊓ Q ⊓ L.space) (T.K v.pt β ⊔ L.K v.pt γ) := by
    simpa [Surface.Var.pad] using congrArg Sys.rank eq
  obtain ⟨B, lB, tB, dB, sB⟩ := s₃.quot (ε := 6 * ε) (η := η) nef (Class.inf _ kΔ q) (by sites) l (g.trans (sup_le_sup_left le_sup_right _)) (by
    refine (excess_triangle₄ _ (T.space ⊓ Q ⊓ L.space ⊓ (T.K v.pt β ⊔ L.K v.pt γ)) _).trans ?_
    rw [excess_inf_right_of_le₂ l, excess_kernel_inf_sup (by sites) (by sites) oJ (by sites) (by sites)]
    linarith [mul_le_mul_of_nonneg_right ((excess_mono₃ le_rfl inf_le_right).trans ((excess_le_dist₂ ..).trans near)) (exc_nonneg L.space (L.K v.pt γ))])
    (rank ▸ (Sys.over_sys.1 fl.finite.over).2.2) (by positivity) e2 (by linarith)
  exact ⟨_, _, B, by simpa [two_mul] using fl, by sites, by sites, lB, tB, by linarith, fun Y y => rank ▸ (sB Y y).trans e1⟩

end SteinbergRankThree.Twisted
