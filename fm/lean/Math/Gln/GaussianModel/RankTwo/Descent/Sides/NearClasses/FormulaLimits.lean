import Gln.GaussianModel.RankTwo.Descent.Sides.NearClasses.Defs
import Gln.GaussianModel.RankTwo.Descent.Classes.DegreeSemicontinuity

noncomputable section
namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Surf
open scoped RealInnerProductSpace
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {A B C F : Coeff S} {x : A.Spec B} {y : B.Spec C} {α α' : A.surf.SystemClass₂} {β β' : B.surf.SystemClass₂}
  {γ : C.surf.SystemClass₂} {X : Sys (Fun A.k)} {J J' : Type*} {l : Filter J} {l' : Filter J'} [l.NeBot] [l'.NeBot] {d : Fin 2 → ℝ}

theorem Near.exists_tendsto {H : Type*} [NormedAddCommGroup H] [CompleteSpace H] {u : J → H} {v : J' → H}
    (h : Tendsto (fun q : J × J' => u q.1 + v q.2) (l ×ˢ l') (𝓝 0)) : ∃ D, Tendsto u l (𝓝 D) ∧ Tendsto v l' (𝓝 (-D)) := by
  obtain ⟨D, t⟩ : ∃ D, Tendsto u l (𝓝 D) := CompleteSpace.complete <| Metric.cauchy_iff.2 ⟨map_neBot, fun ε e => by
    obtain ⟨k, h⟩ := (eventually_swap_iff.1 (Metric.tendsto_nhds.1 h _ (half_pos e))).curry.exists
    exact ⟨Metric.ball (-v k) (ε / 2), h.mono fun _ h => by simpa [dist_eq_norm] using h,
      fun _ a _ b => (dist_triangle_right ..).trans_lt ((add_lt_add a b).trans_eq (add_halves ε))⟩⟩
  refine ⟨D, t, ?_⟩
  rw [← map_snd_prod l l', tendsto_map'_iff]
  simpa [Function.comp_def] using h.sub (t.comp tendsto_fst)

namespace Coeff.Spec

theorem isPoint (x : A.Spec B) : A.surf.IsPoint B.surf x.point := isPoint_of_comp (S.surf.isChange _) (S.surf.isChange _) x.comm

theorem kernel_le (x : A.Spec B) (h : X.kernel ≤ X.source) : (Fun.sys x.point X).kernel ≤ (Fun.sys x.point X).source :=
  kernel_le_source_iff.2 ((Fun.point _).mono h)

theorem sys_comp (y : B.Spec C) (x : A.Spec B) (X) : Fun.sys (y.comp x).point X = Fun.sys y.point (Fun.sys x.point X) := by
  have e (Y : (Fun A.k).Sub Unit) : Fun.point (y.comp x).point Y = Fun.point y.point (Fun.point x.point Y) := by
    obtain ⟨Y, _, rfl⟩ := exists_ultralimit_eq Y; simp
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  simp only [map_toPPoint_sys, e]

theorem takes_cls (x : A.Spec B) (p : A.surf.Fixed X) (h : X.kernel ≤ X.source) : x.Takes (A.surf.cls X) (B.surf.cls (Fun.sys x.point X)) :=
  subset_closure ⟨X, ⟨p, h⟩, rfl⟩

namespace Takes

theorem of_tendsto {a : J → A.surf.SystemClass₂} {b : J → B.surf.SystemClass₂} (s : Tendsto a l (𝓝 α)) (t : Tendsto b l (𝓝 β)) (h : ∀ᶠ j in l, x.Takes (a j) (b j)) : x.Takes α β :=
  isClosed_closure.mem_of_tendsto (s.prodMk_nhds t) h

theorem exists_seq (h : x.Takes α β) : ∃ X : ℕ → _, (∀ n, A.surf.Fixed (X n)) ∧ (∀ n, (X n).kernel ≤ (X n).source) ∧
    Tendsto (fun n => A.surf.cls (X n)) atTop (𝓝 α) ∧ Tendsto (fun n => B.surf.cls (Fun.sys x.point (X n))) atTop (𝓝 β) := by
  obtain ⟨u, m, t⟩ := mem_closure_iff_seq_limit.1 h
  choose X p e using m
  obtain rfl := funext e
  exact ⟨X, fun n => (p n).1, fun n => (p n).2, t.fst_nhds, t.snd_nhds⟩

theorem nef (h : x.Takes α β) : Nef α := let ⟨_, _, _, s, _⟩ := h.exists_seq; .of_tendsto s (by simp)

theorem fst_le (h : x.Takes α β) : β.1 ≤ α.1 := let ⟨_, p, k, s, t⟩ := h.exists_seq
  le_of_tendsto_of_tendsto' t.fst_nhds s.fst_nhds fun n => x.isPoint.degrees_le (p n) (rank_sysAt _ (k n))

theorem fst_eq (h : x.Takes α β) (h' : x.Takes ((d, 0) - α) ((d, 0) - β)) : α.1 = β.1 := le_antisymm ((sub_le_sub_iff_left d).1 h'.fst_le) h.fst_le

theorem sq_le (h : x.Takes α β) (h' : x.Takes α' β') : dot (β + β') (β + β') ≤ dot (α + α') (α + α') := by
  obtain ⟨X, p, k, s, t⟩ := h.exists_seq
  obtain ⟨X', p', k', s', t'⟩ := h'.exists_seq
  refine le_of_tendsto_of_tendsto' ((t.add t').dot (t.add t')) ((s.add s').dot (s.add s')) fun n => ?_
  simpa using x.isPoint.sq_le (X := ![X n, X' n]) (c := 1) (a := 0) (by simp [p, p']) (Fin.forall_fin_two.2 ⟨rank_sysAt _ (k n), rank_sysAt _ (k' n)⟩) zero_le_one le_rfl

theorem map {σ : A.Hom B} (h : (y.comp σ.spec).Takes α γ) : y.Takes (σ.cl α) γ := by
  obtain ⟨X, p, k, s, t⟩ := h.exists_seq
  refine of_tendsto ((σ.cl.continuous.tendsto _).comp s) t (.of_forall fun n => ?_)
  rw [sys_comp]
  exact (σ.ground.change.cl_cls (p n)).symm.subst (motive := (y.Takes · _)) (y.takes_cls (σ.ground.change.fixed (p n)) (σ.spec.kernel_le (k n)))

theorem extend (h : x.Takes α β) (σ : B.Hom C) : (σ.spec.comp x).Takes α (σ.cl β) := by
  obtain ⟨X, p, k, s, t⟩ := h.exists_seq
  refine of_tendsto s (((σ.cl.continuous.tendsto _).comp t).congr fun n => ?_) (.of_forall fun n => takes_cls _ (p n) (k n))
  rw [sys_comp]
  exact σ.ground.change.cl_cls (x.isPoint.fixed (p n) (rank_sysAt _ (k n)))

theorem dot_le (h : x.Takes α β) {e' : F.Hom A} {e : F.Hom B} (c : x.comp e'.spec = e.spec) {ζ} (n : Nef ζ) : dot (e.cl ζ) β ≤ dot (e'.cl ζ) α := by
  obtain ⟨X, p, k, s, t⟩ := h.exists_seq
  refine le_of_tendsto_of_tendsto' (tendsto_const_nhds.dot t) (tendsto_const_nhds.dot s) fun j => ?_
  simpa only [proj_cls] using e'.ground.change.dot_proj_point e.ground.change (x := x.point) congr(($c).point) (p j) (fun _ => k j) n

theorem inner_eq (h : x.Takes α β) (h' : x.Takes ((d, 0) - α) ((d, 0) - β)) {e' : F.Hom A} {e : F.Hom B} (c : x.comp e'.spec = e.spec) (D) :
    ⟪e'.prim D, α.2⟫ = ⟪e.prim D, β.2⟫ := by
  induction D using Prim.induction with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | of Z =>
    have a := h.dot_le c (nef_cls Z); have b := h'.dot_le c (nef_cls Z)
    rw [dot_sub_right, dot_sub_right] at b
    simp only [dot, IsChange.cl_fst, IsChange.cl_snd, h.fst_eq h', inner_zero_right] at a b
    linarith
  | add _ _ a b => simp only [map_add, inner_add_left, a, b]
  | smul _ _ a => simp only [map_smul, inner_smul_left, a]

theorem converge {a : J → A.surf.SystemClass₂} {b : J → B.surf.SystemClass₂} {a' : J' → A.surf.SystemClass₂} {b' : J' → B.surf.SystemClass₂} (h : ∀ᶠ j in l, x.Takes (a j) (b j))
    (h' : ∀ᶠ j in l', x.Takes (a' j) (b' j)) (t : Tendsto b l (𝓝 β)) (t' : Tendsto b' l' (𝓝 ((d, 0) - β))) (s : Tendsto (fun j => (a j).1) l (𝓝 β.1))
    (s' : Tendsto (fun j => (a' j).1) l' (𝓝 (d - β.1))) : ∃ α, Tendsto a l (𝓝 α) ∧ Tendsto a' l' (𝓝 ((d, 0) - α)) := by
  have e := tendsto_pi_nhds.1 ((s.comp tendsto_fst).add (s'.comp tendsto_snd))
  have v := (t.comp tendsto_fst).add (t'.comp tendsto_snd)
  have z := (((e 0).mul (e 1)).sub ((v.dot v).div_const 2)).sqrt
  simp only [add_sub_cancel, Function.comp_apply] at z
  rw [show √(d 0 * d 1 - dot ((d, 0) : B.surf.SystemClass₂) (d, 0) / 2) = 0 by rw [dot_self]; simp] at z
  obtain ⟨D, p, q⟩ := Near.exists_tendsto (u := fun j => (a j).2) (v := fun j => (a' j).2) <| squeeze_zero_norm' ((h.prod_mk h').mono fun q h =>
    Real.le_sqrt_of_sq_le (by have := h.1.sq_le h.2; rw [dot_self (a _ + _), Prod.fst_add, Prod.snd_add] at this; linarith)) z
  exact ⟨(β.1, D), s.prodMk_nhds p, by simpa using s'.prodMk_nhds q⟩

theorem factor (h : (y.comp x).Takes α γ) (h' : (y.comp x).Takes ((d, 0) - α) ((d, 0) - γ)) :
    ∃ β, (x.Takes α β ∧ x.Takes ((d, 0) - α) ((d, 0) - β)) ∧ y.Takes β γ ∧ y.Takes ((d, 0) - β) ((d, 0) - γ) := by
  have key {α γ} (h : (y.comp x).Takes α γ) (e : α.1 = γ.1) : ∃ a b c : ℕ → _, (∀ᶠ n in atTop, x.Takes (a n) (b n)) ∧ (∀ᶠ n in atTop, y.Takes (b n) (c n)) ∧
      Tendsto a atTop (𝓝 α) ∧ Tendsto c atTop (𝓝 γ) ∧ Tendsto (fun n => (b n).1) atTop (𝓝 γ.1) := by
    obtain ⟨X, p, k, s, t⟩ := h.exists_seq
    simp only [sys_comp] at t
    have u n := x.takes_cls (p n) (k n)
    have v n := y.takes_cls (x.isPoint.fixed (p n) (rank_sysAt _ (k n))) (x.kernel_le (k n))
    exact ⟨_, _, _, .of_forall u, .of_forall v, s, t, tendsto_pi_nhds.2 fun i =>
      (t.fst_nhds.apply_nhds i).squeeze (e ▸ s.fst_nhds.apply_nhds i) (fun n => (v n).fst_le i) fun n => (u n).fst_le i⟩
  obtain ⟨a, b, c, u, v, s, t, r⟩ := key h (h.fst_eq h')
  obtain ⟨a', b', c', u', v', s', t', r'⟩ := key h' (by simp [h.fst_eq h'])
  obtain ⟨β, p, q⟩ := converge v v' t t' r r'
  exact ⟨β, ⟨of_tendsto s p u, of_tendsto s' q u'⟩, of_tendsto p t v, of_tendsto q t' v'⟩

theorem norm_sum_le {ι : Type} [Fintype ι] {a : ι → A.surf.SystemClass₂} {b : ι → B.surf.SystemClass₂} {c : ι → ℝ} (h : ∀ i, x.Takes (a i) (b i)) (e : ∀ i, (a i).1 = (b i).1)
    (c0 : 0 ≤ c) : ‖∑ i, c i • (a i).2‖ ^ 2 ≤ ‖∑ i, c i • (b i).2‖ ^ 2 := by
  choose X p k s t using fun i => (h i).exists_seq
  have s := tendsto_finsetSum .univ fun i _ => (s i).const_smul (c i)
  have t := tendsto_finsetSum .univ fun i _ => (t i).const_smul (c i)
  have := le_of_tendsto_of_tendsto' (t.dot t) (s.dot s) fun n => by
    simpa only [Prod.mk_zero_zero, zero_add] using x.isPoint.sq_le (a := 0) (p · n) (fun i => rank_sysAt _ (k i n)) c0 le_rfl
  simp only [dot_self, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, e] at this
  linarith

theorem norm_le {ι : Type} {a : ι → A.surf.SystemClass₂} {b : ι → B.surf.SystemClass₂} (h : ∀ i, x.Takes (a i) (b i)) (h' : ∀ i, x.Takes ((d, 0) - a i) ((d, 0) - b i))
    (t : Finset ι) (c : ι → ℝ) : ‖∑ i ∈ t, c i • (a i).2‖ ^ 2 ≤ ‖∑ i ∈ t, c i • (b i).2‖ ^ 2 := by
  have (i : t) : ∃ α β, x.Takes α β ∧ α.1 = β.1 ∧ |c i| • α.2 = c i • (a i).2 ∧ |c i| • β.2 = c i • (b i).2 := by
    obtain p | p := le_total 0 (c i)
    · exact ⟨_, _, h i, by simp [abs_of_nonneg p, (h i).fst_eq (h' i)]⟩
    · exact ⟨_, _, h' i, by simp [abs_of_nonpos p, (h i).fst_eq (h' i)]⟩
  choose α β k e u v using this
  simpa only [u, v, ← Finset.sum_coe_sort t] using norm_sum_le k e fun i => abs_nonneg (c i)

end Takes
end Coeff.Spec
end RankTwoForms.Descent
