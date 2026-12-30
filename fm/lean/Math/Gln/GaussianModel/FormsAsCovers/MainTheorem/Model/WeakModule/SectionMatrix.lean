import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.GeneratorProducts

noncomputable section

namespace FormsAsCovers.Summit.Weak
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set Summit.Near
open GaussianFoundations.TestsBoundedBy (even odd)
open Submodule (span)
open Free (κ pad vec FreeAmbientModule rows)
open EvenSiteBaseChange (op_smul_mulVec pad_eq span_pad value)

local notation "I" => ℕ × ℕ × ℕ

variable {P α : Type} [Divisors P] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {G : Degrees H} {𝕋 : EvenSiteBaseChange Y} {a b c : Deg H} {D : P → ℝ}
  {Q : ∀ n, Val (X.E n) → ℝ} {θ : ℝ}

local notation "𝐡" => Tests.Space.polar H

namespace Ready
variable (A : Ready G 𝕋) {x : I → 𝕋.base.Fn}

theorem rk_proj (a) : Mx.rk (A.proj a) = A.R.dim a := tendsto_nhds_unique (tendsto_limitMatrix _) tendsto_const_nhds

theorem proj_proj (a) : A.proj a * A.proj a = A.proj a := by rw [proj, ← limitMatrix_mul₂, A.R.mul_one (Y.all.one_mem_sub a)]

def seqMat (a b : Deg H) (s : I → Y.Ring) := limitMatrix fun q => A.R.act a b (s q)

theorem rk_le_seqMat [Fintype α] {τ : I → Y.Ring} {ε} (u : IsUnit (Y.seq τ)) (m : ∀ᶠ q in tripleUltrafilter, τ q ∈ Y.all.sec ↑(θ • 𝐡)) (p : 0 < θ) (h : A.R.Kernels b (θ • 𝐡) ε)
    {Z : Matrix (Fin (A.n b)) α 𝕋.base.flat.C} (e : A.proj b * Z = Z) : Mx.rk Z ≤ Mx.rk (A.seqMat b (b + θ • 𝐡) τ * Z) + ε := by
  have big : _ ≤ Mx.rk (A.seqMat b (b + θ • 𝐡) τ) + ε := le_of_tendsto_of_tendsto ((tendsto_mk₃ (Y.fn <| τ ·)).const_mul (A.R.dim b)) ((tendsto_limitMatrix _).add_const ε)
    (m.mono fun q m => A.le_rk h (Divisors.smul_mem p.le H.2) m)
  have fix : A.seqMat b (b + θ • 𝐡) τ * A.proj b = A.seqMat b _ τ :=
    (limitMatrix_mul₂ ..).symm.trans (limitMatrix_congr (m.mono fun _ m => A.R.mul_one (mem_step m b)))
  have := rk_frobenius (A.seqMat b (b + θ • 𝐡) τ) (A.proj b) Z
  rw [fix, e, rk_proj] at this
  rw [← seq_apply, isUnit_iff_rank.1 u] at big
  linarith

theorem le_rk_lower {τ : I → Y.Ring} {δ : I → ℝ} {ε} (u : IsUnit (Y.seq τ)) (p : 0 < ε) (h : ∀ᶠ q in tripleUltrafilter, 0 < δ q ∧ τ q ∈ Y.all.sec ↑(δ q • 𝐡) ∧
    A.R.dim a ≤ A.R.dim (lower a (δ q)) + ε ∧ A.R.Kernels (lower a (δ q)) (δ q • 𝐡) ε) : ∀ᶠ q in tripleUltrafilter, A.R.dim a ≤ Mx.rk (A.R.act (lower a (δ q)) a (τ q)) + 3 * ε := by
  filter_upwards [h, ((tendsto_mk₃ (Y.fn <| τ ·)).const_mul (A.R.dim a)).eventually_const_le (u := A.R.dim a - ε) (by rw [← seq_apply, isUnit_iff_rank.1 u]; linarith)] with q ⟨z, m, l, k⟩ o
  have := A.le_rk k (Divisors.smul_mem z.le H.2) m
  rw [sub_add_cancel] at this
  nlinarith [norm_nonneg (Y.fn (τ q)), Laurent.rank_le_one (Y.fn (τ q))]

theorem exists_inverse (g : G a) {δ : Tiny} {τ : I → Y.Ring} (m : ∀ q, τ q ∈ Y.all.sec ↑(a - lower a (δ.1 q))) (u : IsUnit (Y.seq τ)) :
    ∃ W : ∀ q, Matrix (Fin (A.n (lower a (δ.1 q)))) (Fin (A.n a)) 𝕋.base.C, limitMatrix (fun q => A.R.act (lower a (δ.1 q)) a (τ q) * W q) = A.proj a := by
  choose W reg _ using fun q => Mx.regular (A.R.act (lower a (δ.1 q)) a (τ q))
  refine ⟨fun q => W q * A.R.act a a 1, limitMatrix_eq (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_)⟩
  replace p := div_pos p three_pos
  filter_upwards [A.le_rk_lower u p (((tendsto_nhdsWithin_iff.2 ⟨δ.2.2, .of_forall δ.2.1⟩).eventually (A.lower g p)).mono fun q h =>
    ⟨δ.2.1 q, by simpa only [sub_sub_cancel] using m q, h⟩)] with q l
  rw [Metric.mem_closedBall, Real.dist_0_eq_abs, abs_of_nonneg (Mx.rk_nonneg _)]
  have := rk_frobenius (A.R.act (lower a (δ.1 q)) a (τ q) * W q - 1) (A.R.act a a 1) (A.R.act (lower a (δ.1 q)) a (τ q))
  rw [Matrix.mul_assoc, A.R.one_mul (m q)] at this
  simp only [Matrix.sub_mul, show A.R.act (lower a (δ.1 q)) a (τ q) * W q * A.R.act (lower a (δ.1 q)) a (τ q) = _ from reg q,
    Matrix.one_mul, sub_self, Mx.rk_zero] at this
  rw [Rows.dim] at l
  rw [← Matrix.mul_assoc]; linarith

variable {A} in
theorem Seed.combine_mem (t : A.Seed) (g : G b) {q x p} (m : ∀ u ∈ p, u.1 ∈ Y.all.sec ↑(c - b)) (h : x ∈ t.graph {s | Lies (range TestsBoundedBy.odd) s} q b) :
    (ev (ev (𝕋.value p)) * x.1, combine (A.R.act b c) p *ᵥ x.2) ∈ t.graph univ q c := by
  induction p with
  | nil => simp [value, combine, Prod.mk_zero_zero]
  | cons u p ih =>
    obtain ⟨m, rest⟩ := List.forall_mem_cons.1 m
    simp only [value, combine, List.map_cons, List.sum_cons, map_add, add_mul, add_mulVec, ← Prod.mk_add_mk]
    refine add_mem ((Submodule.span_le (p := (t.graph univ q c).comap ((lmul _ _).prodMap (Mx.lin _)))).2 ?_ h) (ih rest)
    rintro _ ⟨s, ⟨n, o⟩, rfl⟩
    refine (congrArg (· ∈ t.graph univ q c) (Prod.ext ?_ ?_)).mpr
      ((t.graph univ q c).smul_mem (op (ev (ev u.2))) (Submodule.subset_span ⟨_, ⟨Y.all.mul_mem_sub n (toEven_mem m), trivial⟩, rfl⟩))
    · have := ((lies_ev (emb _ 𝕋.base.Fn u.2)).apart (𝕋.change.hom.lies_iff.2 (UltraPower.lies_mk late (Lies.apply o))) disjoint_halves).commute.map ev
      change _ * _ = _ * emb 𝕋.base.C 𝕋.base.Fn (ev (ev u.2))
      simp only [map_mul, fn_toEven, map_ev]; exact this.right_comm _
    · refine (op_smul_mulVec (k := ev (ev u.2)) (v := A.R.act t.h b s *ᵥ t.ξ q) _ fun j =>
        Commute.sum_right .univ (fun i => A.R.act t.h b s j i * t.ξ q i) _ fun i _ => .mul_right ?_ (t.commute (q := q) _ i)).trans
        (congrArg _ ((mulVec_mulVec ..).trans (congrArg (· *ᵥ _) (A.R.mul g n (toEven_mem m)))))
      exact A.commute_mat n o ((lies_ev _).mono disjoint_halves.subset_compl_right) j i

variable (k : 𝕋.Cleared H D x) (big : X.IsBig H) {S : Matrix (Fin (A.n b)) (Fin (A.n a)) 𝕋.base.flat.C}

def den (b : Deg H) (θ : ℝ) := A.seqMat b (b + θ • 𝐡) (Y.toEven <| k.τ ·)

def Solves (S : Matrix (Fin (A.n b)) (Fin (A.n a)) 𝕋.base.flat.C) : Prop :=
  ∀ θ > (0 : ℝ), A.den k b θ * S = limitMatrix fun q => combine (A.R.act a (b + θ • 𝐡)) (k.p q)

include big

theorem eq_zero (g : G b) [Fintype α] {Z : Matrix (Fin (A.n b)) α 𝕋.base.flat.C} (e : A.proj b * Z = Z) (z : ∀ θ > 0, A.den k b θ * Z = 0) : Z = 0 := by
  refine Mx.rk_eq_zero.1 ((le_of_forall_pos_le_add fun ε p => ?_).antisymm (Mx.rk_nonneg _))
  obtain ⟨θ, ⟨-, h⟩, p⟩ := ((A.upper g p).and self_mem_nhdsWithin).exists
  exact (A.rk_le_seqMat (isUnit_toEven k.unit) (k.eventually_den big p) p h e).trans_eq (congrArg (· + ε) (Mx.rk_eq_zero.2 (z θ p)))

theorem exists_solves (ga : G a) (gb : G b) (l : a.1 + D ≤ b.1) : ∃ S : Matrix (Fin (A.n b)) (Fin (A.n a)) 𝕋.base.flat.C, A.proj b * S = S ∧ S * A.proj a = S ∧ A.Solves k S := by
  have low {s} (a : Deg H) q (m : s ∈ Y.all.sec (k.δ.1 q • H.1)) : s ∈ Y.all.sec ↑(a - lower a (k.δ.1 q)) := by rwa [sub_sub_cancel]
  have one a q := low a q (Y.all.one (big.smul (k.δ.2.1 q)).nonneg)
  have mem q := low b q (toEven_mem (k.mem q))
  obtain ⟨V, v⟩ := A.exists_inverse gb mem (isUnit_toEven k.unit)
  obtain ⟨W, w⟩ := A.exists_inverse ga (τ := 1) (one a) (by simp)
  refine ⟨limitMatrix (fun q => A.R.act (lower b (k.δ.1 q)) b 1 * (V q * (combine (A.R.act (lower a (k.δ.1 q)) b) (k.p q) * W q))) * A.proj a, ?_, by rw [Matrix.mul_assoc, proj_proj], fun θ p => ?_⟩
  · rw [← Matrix.mul_assoc]
    exact congrArg (· * _) ((limitMatrix_mul₂ ..).symm.trans (congrArg limitMatrix (funext fun q => by rw [← Matrix.mul_assoc, A.R.one_mul (one b q)])))
  have up := mem_step (u := θ • 𝐡) (Y.all.one (big.smul p).nonneg) b
  have fix : limitMatrix (fun q => combine (A.R.act a (b + θ • 𝐡)) (k.p q)) * A.proj a = _ := (limitMatrix_mul₂ ..).symm.trans <| limitMatrix_congr <|
    (k.eventually_mem big p l).mono fun q h => (combine_mul (A.odd_one (Y.all.one_mem_sub a)) ..).trans
      (combine_congr fun t m => A.R.mul_one (toEven_mem (h.2 t m)))
  rw [← Matrix.mul_assoc]
  refine (congrArg (· * _) (.trans ?_ fix)).trans fix
  calc _ = limitMatrix (fun _ => A.R.act b (b + θ • 𝐡) 1) * A.proj b * limitMatrix fun q => combine (A.R.act (lower a (k.δ.1 q)) b) (k.p q) * W q := by
        simp only [← v, den, seqMat, ← limitMatrix_mul₂, ← Matrix.mul_assoc]
        exact limitMatrix_congr ((k.eventually_mem big p l).mono fun q h => by
          rw [A.R.mul gb (one b q) (toEven_mem h.1), A.R.mul gb (mem q) up, _root_.mul_one, _root_.one_mul])
    _ = _ := by
      simp only [← w]
      simp only [proj, ← limitMatrix_mul₂, ← Matrix.mul_assoc, A.R.mul_one up, mul_combine, Pi.one_apply, combine_mul (A.odd_one (one a _))]
      refine limitMatrix_congr ((k.eventually_mem big p l).mono fun q h => congrArg (· * _) (combine_congr fun t m => ?_))
      rw [A.R.mul ga (one a q) (toEven_mem (h.2 t m)), A.R.mul gb (toEven_mem ?_) up, _root_.mul_one, _root_.one_mul]
      rw [sub_lower]; exact Y.sec_le (add_le_add (le_sub_iff_add_le'.2 l) le_rfl) (k.terms q t m)

variable {k A}

theorem Solves.eq_mulVec (h : A.Solves k S) (ga : G a) (gb : G b) (slow : 𝕋.IsSlow Q x) (near : X.Near D Q) (l : a.1 + D ≤ b.1) (fix : A.proj b * S = S) {t : A.Seed} {σ v w w'}
    (s : t.Sends σ a v w) (s' : t.Sends σ b ((mk₃ x : 𝕋.base.flat.Fn) • v) w') : w' = S *ᵥ w := by
  suffices z : ∀ θ > 0, A.den k b θ *ᵥ (w' - S *ᵥ w) = 0 from sub_eq_zero.1 <| funext fun i => congrFun₂ (A.eq_zero k big gb (Z := replicateCol Unit (w' - S *ᵥ w))
    (by rw [← replicateCol_mulVec, mulVec_sub, s'.proj, mulVec_mulVec, fix]) fun θ p => by rw [← replicateCol_mulVec, z θ p]; rfl) i ()
  intro θ p
  obtain ⟨⟨U, R, z, u, m, rfl, g, mem, r, rfl⟩, V, R', z', u', m', e, g', mem', r', rfl⟩ := And.intro s s'
  rw [mulVec_sub, mulVec_mulVec, h θ p, den, seqMat, Flat.limitMatrix_mulVec₂ _ (g' · |>.2), Flat.limitMatrix_mulVec₂ _ (g · |>.2)]
  have comm (a b : 𝕋.base.Fn) := (commute_evenEmbedding_oddEmbedding a b).map ev
  have odd {y} (z : I → 𝕋.base.Fn) (s : Shares (ev.comp (od.comp 𝕋.change.hom.toRingHom)) y) : Shares (ev.comp 𝕋.change.hom.toRingHom) ((ev <| ev <| z ·) * y) :=
    (s.mul fun _ _ => comm ..).mono fun y => ⟨od y, congrArg ev (map_oddEmbedding 𝕋.change.hom y)⟩
  refine funext fun i => .trans ((map_sub mk₃ ..).symm.trans (congrArg mk₃ (funext fun q => ?_))) (t.lim_eq_zero big (G.up gb p) ((k.eventually_mem big p l).mono fun q h =>
    sub_mem (t.combine_mem gb (p := [(k.τ q, 1)]) (List.forall_mem_singleton.2 h.1) (mem' q)) (t.combine_mem ga h.2 (mem q)))
    ((slow.isOldNull near u u' m m' e).congr (fun q => ev (Y.fn (k.τ q)) * od (σ q)) ?_) i)
  · simp [combine]
  refine (((odd (𝕋.value <| k.p ·) r).sub (odd (𝕋.change.hom <| Y.fn <| k.τ ·) r')).add ((((k.shares.map ev).map ev).mono fun y =>
    ⟨ev y, congrArg ev (map_ev 𝕋.change.hom y)⟩).dvd fun q => dvd_mul_right _ (ev (od (𝕋.change.hom (σ q))) * z q))).dvd fun q => dvd_of_eq ?_
  have : 𝕋.value [(k.τ q, 1)] = 𝕋.change.hom (Y.fn (k.τ q)) := by simp [value]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Prod.fst_sub, this, map_sub, map_mul, map_ev, map_oddEmbedding, mul_sub, sub_mul, mul_assoc, (comm (x q) _).left_comm]
  abel

end Ready

end FormsAsCovers.Summit.Weak
