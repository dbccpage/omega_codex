import Gln.GaussianModel.SteinbergRankThree.Line.Frames.StandardFrames
import Gln.GaussianModel.MaassForms.Line.Frames.Semicontinuity

noncomputable section
set_option linter.unusedSectionVars false
namespace SteinbergRankThree.Line
open Maass GaussianFoundations Adic Filter Topology Polynomial Matrix Module Fractions IsUltrametricDist
open scoped Kronecker
open GaussianFoundations.Ideles (Place pnorm)
variable {K : Type} [Field K] [NumberField K] {v : Place K} {σ : Scale} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] (F : Embedding v E)
  {k : Lin} [Tensor k] [Complete k] (𝒜 : Adic σ E k) {r : σ → ℤ} {w W : ℝ} {ι : σ → Type} [∀ i, Fintype (ι i)] {d : σ → ℕ}

def second (u : Away v) : Filter (Away v) := map₂ (fun v' a => u + v' + addr v a) (𝓝 0) (⨅ r, 𝓟 (disc v r : Set _))

theorem hasBasis_second (u : Away v) : (second u).HasBasis (fun p : Set (Away v) × ℤ => p.1 ∈ 𝓝 0)
    fun p => Set.image2 (fun v' a => u + v' + addr v a) p.1 (disc v p.2) := by
  simpa [second] using (𝓝 0).basis_sets.map₂ (fun v' a => u + v' + addr v a)
    (hasBasis_iInf_principal (s := fun r => (disc v r : Set K)) disc_mono.directed_ge)

namespace Fractions
export Maass.Line.Fractions (Shrinks exists_depth)
end Fractions

theorem Poles.eventually_shrinks (P : Poles v r w ι) (h : Tendsto r σ.𝒰 atTop) (α : Profile (Shift v)) (u : Away v) {δ : ℝ} (p : 0 < δ) (C d) :
    ∀ᶠ q in second u, Shrinks C (P.jets F ((α.about u).lower δ)) (P.exact F 1 d (α.about q)) := by
  obtain ⟨B, b⟩ := P.jets_le F ((α.about u).lower δ)
  obtain ⟨e, l⟩ := exists_nat_ge ((B - C) / (δ / 2) / Real.log F.base)
  have log := Real.log_pos F.one_lt
  rw [div_le_iff₀ log, div_le_iff₀ (half_pos p)] at l
  refine (hasBasis_second u).eventually_iff.2 ⟨(_, -e), ((shift.continuous.inv.tendsto' 0 1 (by simp)).eventually
    ((α.about u).eventually_le_add (half_pos p))), ?_⟩
  rintro _ ⟨v', hv, a, ha, rfl⟩
  filter_upwards [b, h.eventually_ge_atTop 0] with i b pos x m y
  refine (b x (‖x‖ / (F.base ^ e) ^ ⌈δ / 2 * σ.N i⌉₊) (fun b s q => ?_) y).trans ?_
  · obtain ⟨hb, z⟩ := of_orders_ne_zero (Nat.ne_zero_of_lt q)
    have : s + ⌈δ / 2 * σ.N i⌉₊ ≤ orders (r i) (σ.N i) ((1 : Shift v) • α.about (u + v' + addr v a)) (b + a) := by
      rw [orders_of_mem hb, ← Nat.add_one_le_iff, Nat.le_floor_iff' (by simp)] at q
      rw [one_smul, orders_of_mem (add_mem hb (disc_mono (by omega) ha))]
      have o : α.about u (addr v b) ≤ α.about (u + v' + addr v a) (addr v (b + a)) + δ / 2 := (hv _).trans_eq (by simp; abel_nf)
      rw [Divisor.lower_apply, max_eq_left p.le] at q z
      rw [max_eq_left (by grind)] at q
      refine Nat.le_floor ?_
      push_cast at q o ⊢; nlinarith [Nat.ceil_lt_add_one (a := δ / 2 * σ.N i) (by positivity), (σ.N i).cast_nonneg (α := ℝ)]
    have := F.schwarz (b := b) e (neg_add_cancel _) (by simpa using ha) ((pow_dvd_pow _ this).trans (F.zeros_dvd_iff.1 (mem_multiples.1 (m : _)).2 (b + a)))
    have p := F.base_pos
    grw [div_mul_eq_mul_div, ← P.gauss_numerator_le, ← this, ← F.le_gauss _ _ _ s]
    apply le_of_eq; simp [pow_add]; field_simp
  · rw [← pow_mul, F.base_pow_eq_exp, mul_div_left_comm, ← Real.exp_sub, mul_comm]
    grw [← Nat.le_ceil]; gcongr; nlinarith [(σ.N i).cast_nonneg (α := ℝ)]

theorem Poles.semicontinuous {κ : σ → Type} [∀ i, Fintype (κ i)] (P : Poles v r w ι) (Q : Poles v r W κ) (h : IsLevel v σ r) (p : 0 < w) (p' : 0 < W)
    {R : Chart ι} {S : Chart κ} (n : 𝒜.top R ≠ ⊥) (n' : 𝒜.top S ≠ ⊥) (dis : Disjoint R.sites S.sites) {T T' : Frame k (Shift v) (Away v)}
    (e : ∀ D, T.K D = 𝒜.ker R (Kills (P.jets F D))) (e' : ∀ D, T'.K D = 𝒜.ker S (Kills (Q.jets F D))) (α α') : T.Semicontinuous T' α α' second second := by
  classical
  intro I _ u ε pos
  obtain ⟨U, red, -, f⟩ := P.exists_frame F 𝒜 h p R n
  obtain ⟨U', red', -, f'⟩ := Q.exists_frame F 𝒜 h p' S n'
  have key {β γ : I → σ → Type} {D D' : I → Div v} {a : ∀ t i, Matrix (β t i) (ι i) E} {b : ∀ t i, Matrix (γ t i) (κ i) E} (ha : ∀ t, Bounded (a t))
      (hb : ∀ t, Bounded (b t)) (x : ∀ t, T.K (D t) = 𝒜.ker R (Kills (a t))) (y : ∀ t, T'.K (D' t) = 𝒜.ker S (Kills (b t))) :
      rk (T.K 0 ⊓ T'.K 0 ⊓ Finset.univ.inf fun t => T.K (D t) ⊔ T'.K (D' t)) =
        rk (𝒜.top (R.tens S dis)) * share fun x => ∀ t ∈ Finset.univ, Kills (fun i => a t i ⊗ₖ b t i) x := by
    have c (t) (_ : t ∈ Finset.univ) := isCond_kills ((ha t).kronecker (hb t))
    have z : T.K 0 = 𝒜.top R := (e 0).trans (𝒜.ker_eq_top R fun _ _ _ => .of_forall fun _ p => by simpa using p.2)
    have z' : T'.K 0 = 𝒜.top S := (e' 0).trans (𝒜.ker_eq_top S fun _ _ _ => .of_forall fun _ p => by simpa using p.2)
    have box := U.box_eq U' (by rwa [red.sites, red'.sites, Finset.disjoint_coe])
    simp only [Frame.box, f, f', ← e, ← e', z, z'] at box
    rw [← 𝒜.rk_ker _ (.all c), 𝒜.ker_all _ c, 𝒜.top_tens, z, z']
    simp only [𝒜.ker_kronecker R S dis (ha _) (hb _), ← x, ← y, box]
    exact congrArg rk (eq_of_forall_le_iff fun X => by simp +contextual)
  obtain ⟨δ, l, d⟩ := ((((continuous_rk.tendsto _).comp (tendsto_const_nhds (x := T.K 0 ⊓ T'.K 0) |>.inf_nhds (Tendsto.finset_inf_nhds_apply (s := .univ) fun t _ =>
    (T.tendsto_K_lower (α.about (u t).1)).sup_nhds (T'.tendsto_K_lower (α'.about (u t).2))))).eventually_le_const
    (lt_add_of_pos_right _ (half_pos pos))).and_frequently (frequently_gt_nhds 0)).exists
  have ha (t) := P.bounded_jets F ((α.about (u t).1).lower δ)
  have hb (t) := Q.bounded_jets F ((α'.about (u t).2).lower δ)
  obtain ⟨B, b⟩ := (eventually_all.2 fun t => (ha t).eventually.and (hb t).eventually).exists
  obtain ⟨C, c⟩ := exists_depth (fun i => Matrix.of (Sigma.uncurry fun t =>
    P.jets F ((α.about (u t).1).lower δ) i ⊗ₖ Q.jets F ((α'.about (u t).2).lower δ) i)) (half_pos pos)
  filter_upwards [eventually_pi fun t => (P.eventually_shrinks F h.tendsto α (u t).1 d (C - B) fun i => (P.order i).degree).prod_mk
    (Q.eventually_shrinks F h.tendsto α' (u t).2 d (C - B) fun i => (Q.order i).degree)] with q s
  choose π hπ using fun t => exists_isProj (P.exact F 1 (fun i => (P.order i).degree) (α.about (q t).1))
  choose ρ hρ using fun t => exists_isProj (Q.exact F 1 (fun i => (Q.order i).degree) (α'.about (q t).2))
  rw [Function.comp, key ha hb (fun _ => e _) fun _ => e' _] at l
  rw [Frame.pairKernel, key (fun t => Bounded.one.sub (bounded_proj (hπ t))) (fun t => Bounded.one.sub (bounded_proj (hρ t)))
    (fun t => by rw [e, ← f, ← near_iff (hπ t), ker_near]; exact red.K_eq _) fun t => by rw [e', ← f', ← near_iff (hρ t), ker_near]; exact red'.K_eq _]
  grw [← add_halves ε, ← add_assoc, Frame.pairKernel, ← l, ← mul_le_of_le_one_left (half_pos pos).le (a := rk (𝒜.top (R.tens S dis))) (by simpa using GaussianFoundations.rk_mono (le_top (a := 𝒜.top (R.tens S dis)))), ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (rk_nonneg _)
  refine share_le (add_nonneg (share_nonneg _) (half_pos pos).le) fun Z z => (c Z ?_).trans (add_le_add_left (share_mono ?_) _)
  swap; exact fun x _ n t _ C => (n C).mono fun _ n v' => n ⟨t, v'⟩
  exact (eventually_all.2 fun t => (s t).1.kronecker (s t).2 (hπ t) (hρ t) (b t).1 (b t).2 (z.mono fun _ _ n => n t (by simp))).mono fun i h x m v' => h v'.1 x m v'.2

variable {F 𝒜} in
theorem IsLine.exists_semicontinuous {m C} (h : IsLine F 𝒜 m C) {w w' : ℝ} (p : 0 < w) (p' : 0 < w') {S : Set Site} (c : S.Countable) :
    ∃ T ∈ C.frames, ∃ T' ∈ C.frames, T.width = w ∧ T'.width = w' ∧ Disjoint S T.sites ∧ Disjoint S T'.sites ∧ Disjoint T.sites T'.sites ∧
      ∀ α α', T.Semicontinuous T' α α' second second := by
  let P := Poles.standard h.level (tendsto_floor p.le)
  let Q := Poles.standard h.level (tendsto_floor p'.le)
  obtain ⟨R, d, n⟩ := P.exists_chart 𝒜 h.level p c
  obtain ⟨R', d', n'⟩ := Q.exists_chart 𝒜 h.level p' (c.union R.sites.countable_toSet)
  obtain ⟨T, m, a, s, e⟩ := h.frame (j := 0) P R (by simp) p n
  obtain ⟨T', m', a', s', e'⟩ := h.frame (j := 0) Q R' (by simp) p' n'
  rw [Set.disjoint_union_left] at d'
  exact ⟨T, m, T', m', a, a', s ▸ d, s' ▸ d'.1, s ▸ s' ▸ d'.2, P.semicontinuous F 𝒜 Q h.level p p' n n' (Finset.disjoint_coe.1 d'.2) e e'⟩

end SteinbergRankThree.Line
