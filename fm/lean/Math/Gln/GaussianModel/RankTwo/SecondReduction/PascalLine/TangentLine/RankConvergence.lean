import Gln.GaussianModel.Foundations.Moduli.Germ.Main
import Gln.GaussianModel.Foundations.Moduli.Regular.Main

noncomputable section
namespace RankTwoForms.Integers.Pascal.Tangent
open GaussianFoundations GaussianFoundations.Moduli GaussianFoundations.Moduli.Germ GaussianFoundations.Moduli.Germ.Stages Lin.Sub Set Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) {ℓ ε w : ℝ} {χ : ℝ → ℝ}

def pick {α : Type} (V : Slabs α) (i : Fin 3) : ℝ → α := ![V.y, V.x, V.u] i

theorem pick_map {α β : Type} (V : Slabs α) (f : α → β) (r i a) : pick (V.map f r) i a = f (pick V i a) := by fin_cases i <;> rfl

theorem all_pick {α : Type} {V : Slabs α} {P} (h : V.All P) (i a) : P (pick V i a) := by
  fin_cases i; exacts [(h a).2.1, (h a).1, (h a).2.2.1]

def flag (s : Stage) : Fin 3 → ℝ → L.Sub (Fin s.k × Fin s.k) :=
  ![fun a => (perm c.second (c.germ s a)).right _, fun a => (c.germ s a).left _, c.diagonal s]

theorem pick_slabs (s i a) : pick (slabs c s 0) i (max a 0) = flag c s i a := by
  have x := flow_x c s 0 (max a 0); have y := flow_y c s 0 (max a 0); have u := flow_u c s 0 (max a 0)
  fin_cases i <;> simp [pick, flag, ← x, ← y, ← u, SmoothCurve.flow, SmoothCurve.germ, SmoothCurve.diagonal]

theorem alg_flag (s i a) : c.Alg (flag c s i a) := pick_slabs c s i a ▸ (all_pick (all_slabs c s 0) i _).1

theorem eventually_area (pos : 0 < ℓ) (tame : c.Tame χ) (one : χ 0 = 1) (supp : χ.support ⊆ Icc (-(ℓ / 3)) (ℓ / 3)) (w₀ : 0 < w) (i t) (p : 0 < ε) :
    ∀ᶠ n in (𝓝[>] 0).curry atTop, ∀ (Ω : Lin) [Tensor Ω] (x : c.Valued Ω), c.IsRegular x → c.Free ℓ x →
      dist (exc (x (flag c ⟨χ, 0, w, 1, n.1, n.2⟩ i t)) (x (c.order ⟨χ, 0, w, 1, n.1, n.2⟩ w)) / (1 - Real.exp (-n.1)) ^ 2) (Strip.area (w - max t 0)) < ε := by
  let a : Start := ⟨0, χ, 0, w, 1⟩
  have good : a.Good c ℓ 0 0 := ⟨fun h k => ⟨tame, one, le_rfl, w₀, one_pos, h, k⟩, supp, by constructor <;> simp [a, Start.cuts, cuts, w₀, w₀.le]⟩
  obtain ⟨N, l, l'⟩ := exists_ge_ge w (max t 0); have N₀ := w₀.trans_le l
  let F : Filter (ℝ × ℕ) := (𝓝[>] 0).curry atTop
  have large (W : ℝ → ℝ) : ∀ᶠ n in F, W n.1 ≤ n.2 := eventually_curry_iff.2 (.of_forall fun h => tendsto_natCast_atTop_atTop.eventually_ge_atTop (W h))
  have positive : ∀ᶠ n in F, 0 < n.1 ∧ 0 < n.2 := (eventually_mem_nhdsWithin.prod_mk (eventually_gt_atTop 0)).filter_mono curry_le_prod
  have key {P : ℝ × ℕ → Prop} (h : ∃ᶠ n in F, P n) : ∃ (I : Type) (𝒰 : Ultrafilter I) (f : I → ℝ × ℕ), Tendsto f 𝒰 F ∧ ∀ n, P (f n) :=
    have : (F.comap (Subtype.val (p := P))).NeBot := comap_neBot_iff_frequently.2 (by simpa using h)
    ⟨Subtype P, .of (F.comap Subtype.val), _, tendsto_comap.mono_left (Ultrafilter.of_le _), fun n => n.2⟩
  by_contra bad
  obtain ⟨I, 𝒰, f, tend, bad⟩ := key ((not_eventually.1 bad).and_eventually positive)
  have v n := good.valid (bad n).2.1 (bad n).2.2
  replace bad n := (bad n).1
  simp only [not_forall] at bad
  choose Ω _ x reg free bad using bad
  choose S P Φ count _ eq packs const _ off using fun n => exists_placed c (v n).k
  have P' n : Placed c (f n).2 (S n)ᶜ := (P n).copy _ (Site.exists_disjoint (count n) (count n)).choose_spec.subset_compl_left
  let g : Germs c ℓ 𝒰 Ω :=
    { point := x, leg n := ![(P n).G, (P' n).G, (P' n).F, (P n).F], z _ := 0, h n _ := (f n).1, pos, regular := reg, free, h_pos n _ := (v n).h
      isLeg n i := by fin_cases i; exacts [(P n).leg.2, (P' n).leg.2, (P' n).leg.1, (P n).leg.1]
      disjoint n i j e := by
        have d := (P n).disjoint; have d' := (P' n).disjoint
        have k {A B} (l : A ⊆ S n) (l' : B ⊆ (S n)ᶜ) : Disjoint A B := disjoint_compl_right.mono l l'
        obtain ⟨_, _⟩ := (P n).sub; obtain ⟨_, _⟩ := (P' n).sub
        fin_cases i <;> fin_cases j <;> dsimp <;> first
          | exact (e rfl).elim | with_reducible first | assumption | exact Disjoint.symm ‹_› | exact k ‹_› ‹_› | exact Disjoint.symm (k ‹_› ‹_›)
      shrinks _ := (tend.mono_right curry_le_prod).fst.mono_right nhdsWithin_le_nhds
      wide W i := (tend.eventually (large fun h => W fun _ => h)).mono fun n l => by
        fin_cases i; exacts [l.trans (P n).width.2.ge, l.trans (P' n).width.2.ge, l.trans (P' n).width.1.ge, l.trans (P n).width.1.ge] }
  obtain ⟨α, _, _, _, _, Λ, lies, e, family, ex, eu⟩ := FormFamily.out g (fun _ _ => a.profile) N₀ fun _ _ _ => good.admissible
  have floor n : g.floor (side N) n = g.x 3 (4 * N) n ⊔ g.x 0 N n ⊔ (g.x 2 (3 * N) n ⊔ g.x 1 (2 * N) n) := by
    rw [Germs.floor, show (Finset.univ : Finset (Fin 4)) = {3, 0, 2, 1} by decide]
    simp only [Finset.sup_insert, Finset.sup_singleton, sup_assoc, side]; norm_num
  have o i r n {T} (l : (g.leg n i).sites ⊆ T) : On T (g.x i r n) := (x n).on ((g.leg n i).alg_K _) ((g.leg n i).on_K' l)
  obtain ⟨s, H, sum, same⟩ := exists_half a x P v (by simpa [a, Start.cuts, cuts]) (by linarith : N ≤ 4 * N)
    (tend.eventually (large fun h => 4 * N * Rules.mass (θ 0 h)))
    (K₂ := g.x 2 (3 * N) ⊔ g.x 1 (2 * N)) (fun n => Class.sup _ (o 2 _ n (P' n).sub.1) (o 1 _ n (P' n).sub.2)) Λ
    (X := g.x 3) (Y := g.x 0) (U := fun t => g.D 0 3 (max t 0 • a.profile)) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) floor
  set V : Slabs _ := ⟨a.cuts, (4 * N * N)⁻¹, g.x 3, g.x 0, fun t => g.D 0 3 (max t 0 • a.profile), s⟩
  have value : exc (Λ.lim (pick V i (max t 0))) (Λ.lim (s w)) / V.ρ = Strip.area (w - max t 0) := by
    have lt : (0 : Fin 4) < 3 := by decide
    have m : max t 0 ∈ Icc 0 N := ⟨by simp, l'⟩; have z := left_mem_Icc.2 N₀.le
    rw [div_eq_iff (by dsimp [V]; positivity), show V.ρ = (side N 3 * side N 0)⁻¹ by norm_num [V, side],
      Strip.sum_eq family N₀ (s := fun t => Λ.lim (s t)) (funext (ex 3) ▸ funext (ex 0) ▸ sum) l w₀.le, ← div_eq_mul_inv]
    have x := Strip.excess_box₂ family N₀ lt m z l; have y := Strip.excess_box₂ family N₀ lt z m l; have u := Strip.excess_diagonal family N₀ lt m l
    simp only [Strip.edge_zero family N₀ le_rfl, inf_top_eq, top_inf_eq, sub_zero] at x y
    rw [ex] at x y; rw [eu _ _ _ lt] at u
    fin_cases i; exacts [y, x, u]
  generalize g.x 3 (4 * N) ⊔ g.x 0 N = K at H same
  have above : Above K (g.x 2 (3 * N) ⊔ g.x 1 (2 * N)) (s w) := by simpa [Slabs.zero, V, a, Start.cuts, cuts] using H.above_zero (i := 0) one_pos
  have T := (H.tendsto_excess₂ Λ (X := fun n => pick V i (max t 0) n ⊔ K n) (fun n => ⟨le_sup_right, (all_pick H.all i _ n).sup_left (H.indep n)⟩) above).div_const V.ρ
  rw [Λ.lim_sup, Λ.eq_bot (X := K) fun n => H.floor n ▸ le_sup_left, sup_bot_eq, value] at T
  obtain ⟨n, near, same⟩ := ((Metric.tendsto_nhds.1 T ε p).and same).exists
  refine bad n (lt_of_eq_of_lt (congrArg (dist · _) ?_) near)
  have e₁ := congrArg (pick · i (max t 0)) same; have e₂ := congrArg (·.s w) same; have e₃ := congrArg (·.ρ) same
  simp only [pick_map, Slabs.map_s, Slabs.map_ρ] at e₁ e₂ e₃
  have all := all_slabs c (a.stage (f n).1 (f n).2) 0
  have packed {X Y} (a : c.OnLegs X) (b : c.OnLegs Y) : exc (x n ((P n).J X)) (x n ((P n).J Y)) = ((f n).2 ^ 2 : ℝ)⁻¹ * exc (x n X) (x n Y) := by
    have i : Indep X (Φ n) := ⟨_, a.2, off n⟩; have j : Indep Y (Φ n) := ⟨_, b.2, off n⟩
    have k := c.alg_of_const (const n); have p := (x n).isPacking (const n) (packs n)
    rw [eq, (x n).map_pack (const n) (packs n) a.1 i, (x n).map_pack (const n) (packs n) b.1 j,
      p.packs.excess_pack_eq_mul_rank ((x n).indep a.1 k i).base ((x n).indep b.1 k j).base, p.rk_base]
    simp [sq, mul_comm]
  rw [exc.eq_1 (_ ⊔ K n), sup_assoc, sup_eq_right.2 (above n).1, ← exc, div_div, e₁, show s w n = _ from e₂, e₃, packed (all_pick all ..) (all w).2.2.2,
    mul_div_mul_left _ _ (by have := (v n).k; positivity), pick_slabs]
  simp [slabs, a, mass_eq _ (v n).h.le, w₀.le, SmoothCurve.flow]

end RankTwoForms.Integers.Pascal.Tangent
