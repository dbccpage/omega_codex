import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Relations.Pushforward
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Modules

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Link

open GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Covers Set
open GaussianFoundations.Laurent hiding reach
open Summit.Model Summit.Model.Over

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a v p : Deg H} {r K : ℝ} {ω : ℝ → ℝ}

local notation "𝐡" => Tests.Space.polar H

variable (Y) in
noncomputable abbrev copier : Summit.Near.EvenSiteBaseChange Y := ⟨Y, .id .., fun _ => rfl, .id _, fun _ => rfl, id⟩

theorem hall_of_kernels {G} (A : Weak.Action (H := H) G (.id Y.C)) (k : A.R.Kernels a v r) (cv : IsConvex v.1) : Values.Hall A.R a v r := by
  refine ⟨k, .of_forall fun _ ι _ s _ Ξ Z Λ ρ m pos l => ?_⟩
  obtain ⟨x, z, big⟩ := Free.exists_large (Y.fn <| s ·) Z pos l
  obtain ⟨t, n, e, act⟩ := A.exists_comb (fun j => mem_step (m j) a) x
  rw [add_sub_cancel_left] at n
  obtain ⟨y, i, c, small, u⟩ := exists_completion cv n
  have o : y * Y.const c ∈ Y.all.sec v := by simpa using Y.all.mul i (Y.const_mem_sec c)
  have frob := rk_frobenius (A.R.act a (a + v) (t + y * Y.const c)) (A.R.act a a 1) (Ξ.map od)
  rw [A.R.mul_one (mem_step (add_mem n o) a)] at frob
  have odd : Lies (range TestsBoundedBy.odd) (A.R.act a a 1 * Ξ.map od) := lies_pi.2 fun i => lies_pi.2 fun j =>
    (lying Y.C (range TestsBoundedBy.odd)).sum_mem (t := .univ) fun l _ => Subring.mul_mem _ (A.odd_one (A.R.one a) i l) (lies_range_odd_oddEmbedding (Ξ l j))
  have : Mx.rk (A.R.act a (a + v) (t + y * Y.const c) * Ξ.map od) ≤ Mx.rk (A.R.act a (a + v) t * Ξ.map od) + ‖UltraPower.mk late c‖ * Mx.rk (A.R.act a a 1 * Ξ.map od) := by
    grw [A.R.add (mem_step n a) (mem_step o a), Matrix.add_mul, Mx.rk_add_le, ← A.R.mul' (fun h _ => h) (const_mem_sub c a) (mem_step i a), Matrix.mul_assoc,
      Mx.rk_mul_le_right (A.R.act _ _ y), A.const, Matrix.smul_mul, Mx.rk_smul ((lies_ev _).apart odd disjoint_halves), rkOf_field, norm_hom]
    rfl
  refine ⟨x, z, le_of_le_of_eq (b := Mx.rk (A.R.act a (a + v) t * Ξ.map od) + r) ?_ (by rw [act]; rfl)⟩
  have unit := k _ (add_mem n o) u
  rw [← e] at big; rw [Weak.Rows.dim] at unit
  nlinarith [Mx.rk_nonneg (A.R.act a a 1 * Ξ.map od)]

def HasModulus (M : Y.Mod H) (p : Deg H) (K : ℝ) (ω : ℝ → ℝ) : Prop := ∀ ⦃a v : Deg H⦄, Cvx a → Cvx (K • p - a) → ∀ θ ∈ Ioc (0 : ℝ) 1, Cvx v → Cvx (θ • p - v) →
  Kernels M a v (ω θ) ∧ dim M (a + v) ≤ dim M a + ω θ ∧ θ * dim M a ≤ ω θ

theorem exists_narrow (am : Transport.IsAmple (Y.all.rich H) p) (h : ∀ K, ∃ ω, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ HasModulus M p K ω) (g : Transport.IsAmple (Y.all.rich H) a) (pos : 0 < r) :
    ∃ δ > (0 : ℝ), ∀ x ∈ Icc (-δ) δ, ∀ θ ∈ Ioc 0 δ, Weak.ample H (a + x • 𝐡) ∧ Kernels M (a + x • 𝐡) (θ • 𝐡) r ∧ dim M (a + x • 𝐡 + θ • 𝐡) ≤ dim M (a + x • 𝐡) + r := by
  obtain ⟨K, -, high⟩ := (am.eventually (a + 𝐡)).exists
  obtain ⟨ω, lim, h⟩ := h K
  obtain ⟨ε, small, m⟩ := ((lim.eventually_le_const pos).and (Ioc_mem_nhdsGT one_pos)).exists
  obtain ⟨δ, ⟨⟨z, thin⟩, -, low⟩, -, one⟩ := (((eventually_narrow am m.1).and (eventually_narrow g (show (0 : ℝ) < 1 / 2 by simp))).and (Ioc_mem_nhdsGT one_pos)).exists
  refine ⟨δ, z, fun x i θ j => ?_⟩
  have c : Cvx (a + x • 𝐡 - δ • 𝐡) := ((low.smul zero_le_two).add (Cvx.polar.smul (neg_le_iff_add_nonneg.1 i.1))).congr
  obtain ⟨k, l, -⟩ := h (show Cvx (a + x • 𝐡) from (c.add (Cvx.polar.smul z.le)).congr) ((Cvx.of (a := K • p - (a + 𝐡)) high).add (Cvx.polar.smul (sub_nonneg.2 (i.2.trans one)))).congr ε m
    (Cvx.polar.smul j.1.le) (thin.add (Cvx.polar.smul (sub_nonneg.2 j.2))).congr
  exact ⟨⟨δ, z, c⟩, fun s m u => by linarith [k s m u], by linarith⟩

theorem exists_freeCoverSubspace_of_convex_rows (am : Transport.IsAmple (Y.all.rich H) p) (h : ∀ K, ∃ ω, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ HasModulus M p K ω) (o : ∀ a, Cvx a → IsOver M a) :
    ∃ (Γ : Values.Bed H (copier Y)) (ι : _), Γ.G = Weak.ample H ∧ Γ.R.IsRowMatrixModel M ι ∧ ∀ ⦃a⦄, Weak.ample H a → Γ.R.dim a = dim M a ∧ ∀ ⦃v r⦄, Cvx v → Kernels M a v r → Values.Hall Γ.R a v r := by
  let : Consts Y.C Y.C := ⟨.id _⟩
  have : Serves Y.C Y.C := ⟨OpField.swaps⟩
  obtain ⟨A, ι, of, -⟩ := Weak.exists_action (G := Weak.ample H) (M := M) (fun a g => (o a (Weak.isConvex_of_ample g)).imp fun _ => .imp fun _ k => ⟨k.1, k.2⟩) fun e g ε z => by
    obtain ⟨δ, y, k⟩ := exists_narrow am h g (div_pos z three_pos)
    filter_upwards [Ioc_mem_nhdsGT y] with θ j a b s
    rintro side rfl m u
    obtain ⟨x, i, rfl⟩ : ∃ x ∈ Icc (-δ) δ, e + x • 𝐡 = a := by
      obtain rfl | rfl := side; exacts [⟨0, ⟨by linarith, y.le⟩, by simp⟩, ⟨-θ, ⟨neg_le_neg j.2, by linarith [j.1]⟩, by module⟩]
    linarith [(k x i θ j).2.1 s m u, (k x i θ j).2.2]
  have key ⦃a⦄ (g : Weak.ample H a) : A.R.dim a = dim M a ∧ ∀ ⦃v r⦄, Cvx v → Kernels M a v r → Values.Hall A.R a v r :=
    have e : A.R.dim a = dim M a := (of.reach g g (A.R.one a)).symm.trans reach_one
    ⟨e, fun v r c k => hall_of_kernels A (fun s m u => by rw [e, ← of.reach g ((Weak.ample H).add g c) (mem_step m a)]; exact k s m u) c⟩
  exact ⟨⟨A.R, A.smul, A.const, fun a g r z => (exists_narrow am h g z).imp fun δ => .imp_right fun k x i θ j => (key (k x i θ j).1).2 (Cvx.polar.smul j.1.le) (k x i θ j).2.1, id⟩, ι, rfl, of, key⟩

theorem HasModulus.times {H'} (T : PolarisedCircleProduct Y H H') {p : Deg H'} (h : HasModulus M (T.mid p) K ω) (o : ∀ a, Cvx a → IsOver M a ∧ tame M a = ⊤) (short : (slopes p).1 + (slopes p).2 ≤ T.L) :
    HasModulus (T.times M) p K (2 * ω ·) := fun a v c k θ m cv l => by
  have mid {a} (c : Cvx a) : Cvx (T.mid a) := Line.isConvex_middle c
  have pos {a : Deg H'} (c : Cvx a) : 0 ≤ (slopes a).1 + (slopes a).2 := by rw [(hasSlopes_of_convex c).eq]; linarith [(Line.hasEnds c).le]
  have len {a} (c : Cvx a) := T.dim_long (o _ (mid c)).1 (o _ (mid c)).2
  obtain ⟨x, y, z⟩ := h (mid c) (mid k) θ m (mid cv) (mid l)
  have d0 := dim_nonneg (M := M) (a := T.mid a)
  have ω0 := (mul_nonneg m.1.le d0).trans z
  have w : width T.L (slopes (a + v)) ≤ width T.L (slopes a) + θ := width_le.trans <| add_le_add le_rfl <| (div_le_iff₀ (by positivity)).2 <| by
    have := pos l
    simp only [map_add, map_sub, map_smul, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this ⊢
    rw [abs_of_nonneg (by linarith [pos cv])]; nlinarith [m.1]
  have u := width_mem (L := T.L) (w := slopes (a + v)); have u' := width_mem (L := T.L) (w := slopes a)
  rw [kernels_turn, dim_turn, dim_turn, len c, len (c.add cv), map_add T.mid]
  refine ⟨T.kernels_long (o _ (mid c)).1.finite cv fun s m u => by linarith [x s m u], ?_, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left y u.1, mul_le_mul_of_nonneg_right w d0, u.2]
  · nlinarith [mul_nonneg m.1.le d0, u'.2]

theorem tame_of_modulus (big : X.IsBig H) (space : ∀ b, IsLat Y.C (M.obj b)) (am : Transport.IsAmple (Y.all.rich H) p) (h : ∀ K, ∃ ω, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧ HasModulus M p K ω)
    (o : ∀ a, Cvx a → IsOver M a) (g : Transport.IsAmple (Y.all.rich H) a) : tame M a = ⊤ := tame_eq_top big space fun ε z => by
  obtain ⟨θ, y, k⟩ := exists_narrow am h g (div_pos z four_pos)
  obtain ⟨g', k, l⟩ := k (-θ) ⟨le_rfl, by linarith⟩ θ ⟨y, le_rfl⟩
  rw [show a + -θ • 𝐡 = a - θ • 𝐡 by module] at g' k l
  obtain ⟨δ, δ0, lt⟩ := exists_pos_mul_lt (div_pos z four_pos) (2 * dim M (a - θ • 𝐡))
  refine ⟨δ, δ0, θ, y, fun s m r => ?_⟩
  have low := o _ (Weak.isConvex_of_ample g')
  have := k.le low (Cvx.polar.smul y.le) m
  rw [sub_add_cancel] at this l
  rw [loss_eq low.finite (o a g.nef).finite]; nlinarith [dim_nonneg (M := M) (a := a - θ • 𝐡)]

end FormsAsCovers.Summit.Robustness.Link
