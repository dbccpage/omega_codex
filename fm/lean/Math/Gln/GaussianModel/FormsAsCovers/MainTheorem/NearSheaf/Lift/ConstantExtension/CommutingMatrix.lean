import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Lift.ConstantExtension.SectionAsRatio

noncomputable section
namespace FormsAsCovers.Summit.Near
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set
open GaussianFoundations.TestsBoundedBy (even odd)

local notation "I" => ℕ × ℕ × ℕ

variable {P L α β γ : Type} [Divisors P] [OpField L] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b c : Deg H} {D : P → ℝ}
  {Q : ∀ n, Val (X.E n) → ℝ} {θ : ℝ}

local notation "𝐡" => Tests.Space.polar H

theorem limitMatrix_congr [Fintype α] [Fintype β] {S T : I → Matrix α β L} (h : ∀ᶠ q in tripleUltrafilter, S q = T q) : limitMatrix S = limitMatrix T :=
  limitMatrix_eq (tendsto_const_nhds.congr' (h.mono fun _ e => by simp [e]))

def combine (f : Y.Ring → Matrix α β L) (p : List (Y.Ring × L)) : Matrix α β L := (p.map fun t => op (ev (ev t.2)) • f (Y.toEven t.1)).sum

theorem combine_congr {f g : Y.Ring → Matrix α β L} {p} (h : ∀ t ∈ p, f (Y.toEven t.1) = g (Y.toEven t.1)) : combine f p = combine g p :=
  congrArg _ (List.map_congr_left fun t m => by rw [h t m])

theorem mul_combine [Fintype α] (B : Matrix γ α L) (f : Y.Ring → Matrix α β L) (p) : B * combine f p = combine (B * f ·) p := by
  induction p <;> simp_all [combine, Matrix.mul_add]

theorem combine_mul [Fintype β] {B : Matrix β γ L} (o : ∀ i j, Lies (range odd) (B i j)) (f : Y.Ring → Matrix α β L) (p) : combine f p * B = combine (f · * B) p := by
  have e (k : L) (C : Matrix α β L) : op (ev k) • C * B = op (ev k) • (C * B) := Matrix.ext fun i j =>
    congrFun (EvenSiteBaseChange.op_smul_mulVec C fun l => ((lies_ev k).apart (o l j) disjoint_halves).commute) i
  clear o; induction p <;> simp_all [combine, Matrix.add_mul]

theorem isUnit_toEven {τ : I → Y.Ring} (u : IsUnit (Y.seq τ)) : IsUnit (Y.seq (Y.toEven <| τ ·)) := by
  simp only [seq_apply, fn_toEven]; exact (congrArg IsUnit (move_mk₃ ..)).mp (u.map ev)

namespace EvenSiteBaseChange
variable (𝕋 : EvenSiteBaseChange Y) (A : Shown M) {x : I → 𝕋.base.Fn}

def value (p : List (Y.Ring × 𝕋.base.C)) : 𝕋.base.Fn := (p.map fun t => 𝕋.change.hom (Y.fn t.1) * emb _ _ t.2).sum

variable (H) in
structure Cleared (D : P → ℝ) (x : I → 𝕋.base.Fn) where
  δ : Tiny
  τ : I → Y.Ring
  p : I → List (Y.Ring × 𝕋.base.C)
  unit : IsUnit (Y.seq τ)
  mem (q) : τ q ∈ Y.all.sec (δ.1 q • H.1)
  terms (q) : ∀ t ∈ p q, t.1 ∈ Y.all.sec (D + δ.1 q • H.1)
  shares : Shares 𝕋.change.hom.toRingHom fun q => 𝕋.change.hom (Y.fn (τ q)) * x q - 𝕋.value (p q)

theorem odd_one (m : 1 ∈ Y.all.sec ↑(b - a)) (i j) : Lies (range odd) ((𝕋.mat A).act a b 1 i j) := by
  simpa using! 𝕋.lies (A.lies_act (S := ∅) m (.of_fixed smul_one) i j)

theorem rk_proj (a) : Mx.rk (𝕋.proj A a) = dim M a := tendsto_nhds_unique (tendsto_limitMatrix _) (by simp only [rk_mat, A.rk_one, tendsto_const_nhds])

theorem proj_proj (a) : 𝕋.proj A a * 𝕋.proj A a = 𝕋.proj A a := by rw [proj, ← limitMatrix_mul₂, (𝕋.mat A).mul_one (Y.all.one_mem_sub a)]

def seqMat (a b : Deg H) (s : I → Y.Ring) := limitMatrix fun q => (𝕋.mat A).act a b (s q)

theorem rk_le_seqMat [Fintype α] {τ : I → Y.Ring} {ε} (u : IsUnit (Y.seq τ)) (m : ∀ᶠ q in tripleUltrafilter, τ q ∈ Y.all.sec ↑(θ • 𝐡)) (p : 0 < θ) (h : Kernels M b (θ • 𝐡) ε)
    {Z : Matrix (Fin (A.n b)) α 𝕋.base.flat.C} (e : 𝕋.proj A b * Z = Z) : Mx.rk Z ≤ Mx.rk (𝕋.seqMat A b (b + θ • 𝐡) τ * Z) + ε := by
  have big : _ ≤ Mx.rk (𝕋.seqMat A b (b + θ • 𝐡) τ) + ε := le_of_tendsto_of_tendsto ((tendsto_mk₃ (Y.fn <| τ ·)).const_mul (dim M b)) ((tendsto_limitMatrix _).add_const ε)
    (m.mono fun q m => by simpa only [rk_mat, A.of.reach (mem_step m b)] using h.le (A.steady.plain.isOver b) (Divisors.smul_mem p.le H.2) m)
  have fix : 𝕋.seqMat A b (b + θ • 𝐡) τ * 𝕋.proj A b = 𝕋.seqMat A b _ τ :=
    (limitMatrix_mul₂ ..).symm.trans (limitMatrix_congr (m.mono fun _ m => (𝕋.mat A).mul_one (mem_step m b)))
  have := rk_frobenius (𝕋.seqMat A b (b + θ • 𝐡) τ) (𝕋.proj A b) Z
  rw [fix, e, rk_proj] at this
  rw [← seq_apply, isUnit_iff_rank.1 u] at big
  linarith

theorem exists_inverse {δ : Tiny} {τ : I → Y.Ring} (m : ∀ q, τ q ∈ Y.all.sec ↑(a - lower a (δ.1 q))) (u : IsUnit (Y.seq τ)) :
    ∃ W : ∀ q, Matrix (Fin (A.n (lower a (δ.1 q)))) (Fin (A.n a)) 𝕋.base.C, limitMatrix (fun q => (𝕋.mat A).act (lower a (δ.1 q)) a (τ q) * W q) = 𝕋.proj A a := by
  choose W reg _ using fun q => Mx.regular ((𝕋.mat A).act (lower a (δ.1 q)) a (τ q))
  refine ⟨fun q => W q * (𝕋.mat A).act a a 1, limitMatrix_eq (squeeze_zero (fun _ => Mx.rk_nonneg _) (fun q => ?_) (A.inverts a δ τ m u))⟩
  have := rk_frobenius ((𝕋.mat A).act (lower a (δ.1 q)) a (τ q) * W q - 1) ((𝕋.mat A).act a a 1) ((𝕋.mat A).act (lower a (δ.1 q)) a (τ q))
  rw [Matrix.mul_assoc, (𝕋.mat A).one_mul (m q)] at this
  simp only [Matrix.sub_mul, show (𝕋.mat A).act (lower a (δ.1 q)) a (τ q) * W q * (𝕋.mat A).act (lower a (δ.1 q)) a (τ q) = _ from reg q,
    Matrix.one_mul, sub_self, Mx.rk_zero, rk_mat] at this
  have l := A.R.mul_one (m q) ▸ Mx.rk_mul_le_right (A.R.act (lower a (δ.1 q)) a (τ q)) (A.R.act _ _ 1)
  rw [← Matrix.mul_assoc]; linarith

variable {𝕋}

theorem IsSlow.nonempty_cleared (h : 𝕋.IsSlow Q x) (big : X.IsBig H) (near : X.Near D Q) : Nonempty (𝕋.Cleared H D x) := by
  choose N t m using h
  obtain ⟨δ, τ, y, u, h⟩ := exists_clear (N := fun q => N q.1 q.2.1) big near (fun n => (t n).comp tendsto_fst_pairFilter) 0
  have this (q : I) : ∃ p : List (Y.Ring × _), (∀ t ∈ p, t.1 ∈ Y.all.sec (D + δ.1 q • H.1)) ∧ 𝕋.change.hom (y q) ∣ 𝕋.change.hom (Y.fn (τ q)) * x q - 𝕋.value p := by
    obtain ⟨n, k, v, e⟩ := Submodule.mem_span_set'.1 (m q.1 q.2)
    choose s mem eq using fun i => (v i).2
    choose β sec dvd using fun i => (h q).2.2.2 _ (mem i)
    refine ⟨.ofFn fun i => (β i, (k i).unop), List.forall_mem_ofFn_iff.2 sec, ?_⟩
    rw [← e, value, List.map_ofFn, List.sum_ofFn, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.dvd_sum fun i _ => (map_dvd _ (dvd i)).trans ⟨emb _ _ (k i).unop, by rw [map_sub, map_mul, eq, sub_mul, mul_assoc]; rfl⟩
  choose p sec dvd using this
  exact ⟨δ, τ, p, u, (h · |>.1), sec, fun ε p => (δ.2.2.eventually_le_const p).mono fun q l => ⟨_, (h q).2.2.1.trans l, dvd q⟩⟩

variable {A} in
theorem Seed.combine_mem (t : 𝕋.Seed A) {q x p} (m : ∀ u ∈ p, u.1 ∈ Y.all.sec ↑(c - b)) (h : x ∈ t.graph {s | Lies (range TestsBoundedBy.odd) s} q b) :
    (ev (ev (𝕋.value p)) * x.1, combine ((𝕋.mat A).act b c) p *ᵥ x.2) ∈ t.graph univ q c := by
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
    · refine (op_smul_mulVec (k := ev (ev u.2)) (v := (𝕋.mat A).act t.h b s *ᵥ t.ξ q) _ fun j =>
        Commute.sum_right .univ (fun i => (𝕋.mat A).act t.h b s j i * t.ξ q i) _ fun i _ => .mul_right ?_ (t.commute (q := q) _ i)).trans
        (congrArg _ ((mulVec_mulVec ..).trans (congrArg (· *ᵥ _) ((𝕋.mat A).mul n (toEven_mem m)))))
      exact 𝕋.commute_mat A n o ((lies_ev _).mono disjoint_halves.subset_compl_right) j i

namespace Cleared
variable (k : 𝕋.Cleared H D x) (big : X.IsBig H) {S : Matrix (Fin (A.n b)) (Fin (A.n a)) 𝕋.base.flat.C}

def den (b : Deg H) (θ : ℝ) := 𝕋.seqMat A b (b + θ • 𝐡) (Y.toEven <| k.τ ·)

def Solves (S : Matrix (Fin (A.n b)) (Fin (A.n a)) 𝕋.base.flat.C) : Prop :=
  ∀ θ > (0 : ℝ), k.den A b θ * S = limitMatrix fun q => combine ((𝕋.mat A).act a (b + θ • 𝐡)) (k.p q)

include big

theorem eventually_den (p : 0 < θ) : ∀ᶠ q in tripleUltrafilter, Y.toEven (k.τ q) ∈ Y.all.sec ↑(θ • 𝐡) :=
  (k.δ.2.2.eventually_le_const p).mono fun q h => toEven_mem (Y.sec_le (smul_le_smul_of_nonneg_right h big.nonneg) (k.mem q))

theorem eventually_mem (p : 0 < θ) (l : a.1 + D ≤ b.1) :
    ∀ᶠ q in tripleUltrafilter, k.τ q ∈ Y.all.sec ↑(b + θ • 𝐡 - b) ∧ ∀ t ∈ k.p q, t.1 ∈ Y.all.sec ↑(b + θ • 𝐡 - a) := (k.δ.2.2.eventually_le_const p).mono fun q h =>
  have h := smul_le_smul_of_nonneg_right h big.nonneg
  ⟨mem_step (u := θ • 𝐡) (Y.sec_le h (k.mem q)) b, fun t m => Y.sec_le (le_sub_iff_add_le'.2 ((add_assoc ..).ge.trans (add_le_add l h))) (k.terms q t m)⟩

theorem eq_zero [Fintype α] {Z : Matrix (Fin (A.n b)) α 𝕋.base.flat.C} (e : 𝕋.proj A b * Z = Z) (z : ∀ θ > 0, k.den A b θ * Z = 0) : Z = 0 := by
  refine Mx.rk_eq_zero.1 ((le_of_forall_pos_le_add fun ε p => ?_).antisymm (Mx.rk_nonneg _))
  obtain ⟨θ, h, p⟩ := ((A.steady.kernels b ε p).and self_mem_nhdsWithin).exists
  exact (𝕋.rk_le_seqMat A (isUnit_toEven k.unit) (k.eventually_den big p) p h e).trans_eq (congrArg (· + ε) (Mx.rk_eq_zero.2 (z θ p)))

theorem exists_solves (l : a.1 + D ≤ b.1) : ∃ S : Matrix (Fin (A.n b)) (Fin (A.n a)) 𝕋.base.flat.C, 𝕋.proj A b * S = S ∧ S * 𝕋.proj A a = S ∧ k.Solves A S := by
  have low {s} (a : Deg H) q (m : s ∈ Y.all.sec (k.δ.1 q • H.1)) : s ∈ Y.all.sec ↑(a - lower a (k.δ.1 q)) := by rwa [sub_sub_cancel]
  have one a q := low a q (Y.all.one (big.smul (k.δ.2.1 q)).nonneg)
  have mem q := low b q (toEven_mem (k.mem q))
  obtain ⟨V, v⟩ := 𝕋.exists_inverse A mem (isUnit_toEven k.unit)
  obtain ⟨W, w⟩ := 𝕋.exists_inverse A (τ := 1) (one a) (by simp)
  refine ⟨limitMatrix (fun q => (𝕋.mat A).act (lower b (k.δ.1 q)) b 1 * (V q * (combine ((𝕋.mat A).act (lower a (k.δ.1 q)) b) (k.p q) * W q))) * 𝕋.proj A a, ?_, by rw [Matrix.mul_assoc, proj_proj], fun θ p => ?_⟩
  · rw [← Matrix.mul_assoc]
    exact congrArg (· * _) ((limitMatrix_mul₂ ..).symm.trans (congrArg limitMatrix (funext fun q => by rw [← Matrix.mul_assoc, (𝕋.mat A).one_mul (one b q)])))
  have up := mem_step (u := θ • 𝐡) (Y.all.one (big.smul p).nonneg) b
  have fix : limitMatrix (fun q => combine ((𝕋.mat A).act a (b + θ • 𝐡)) (k.p q)) * 𝕋.proj A a = _ := (limitMatrix_mul₂ ..).symm.trans <| limitMatrix_congr <|
    (k.eventually_mem big p l).mono fun q h => (combine_mul (𝕋.odd_one A (Y.all.one_mem_sub a)) ..).trans
      (combine_congr fun t m => (𝕋.mat A).mul_one (toEven_mem (h.2 t m)))
  rw [← Matrix.mul_assoc]
  refine (congrArg (· * _) (.trans ?_ fix)).trans fix
  calc _ = limitMatrix (fun _ => (𝕋.mat A).act b (b + θ • 𝐡) 1) * 𝕋.proj A b * limitMatrix fun q => combine ((𝕋.mat A).act (lower a (k.δ.1 q)) b) (k.p q) * W q := by
        simp only [← v, den, seqMat, ← limitMatrix_mul₂, ← Matrix.mul_assoc]
        exact limitMatrix_congr ((k.eventually_mem big p l).mono fun q h => by
          rw [(𝕋.mat A).mul (one b q) (toEven_mem h.1), (𝕋.mat A).mul (mem q) up, _root_.mul_one, _root_.one_mul])
    _ = _ := by
      simp only [← w]
      simp only [proj, ← limitMatrix_mul₂, ← Matrix.mul_assoc, (𝕋.mat A).mul_one up, mul_combine, Pi.one_apply, combine_mul (𝕋.odd_one A (one a _))]
      refine limitMatrix_congr ((k.eventually_mem big p l).mono fun q h => congrArg (· * _) (combine_congr fun t m => ?_))
      rw [(𝕋.mat A).mul (one a q) (toEven_mem (h.2 t m)), (𝕋.mat A).mul (toEven_mem ?_) up, _root_.mul_one, _root_.one_mul]
      rw [sub_lower]; exact Y.sec_le (add_le_add (le_sub_iff_add_le'.2 l) le_rfl) (k.terms q t m)

variable {k A}

theorem Solves.eq_mulVec (h : k.Solves A S) (slow : 𝕋.IsSlow Q x) (near : X.Near D Q) (l : a.1 + D ≤ b.1) (fix : 𝕋.proj A b * S = S) {t : 𝕋.Seed A} {σ v w w'}
    (s : t.Sends σ a v w) (s' : t.Sends σ b ((mk₃ x : 𝕋.base.flat.Fn) • v) w') : w' = S *ᵥ w := by
  suffices z : ∀ θ > 0, k.den A b θ *ᵥ (w' - S *ᵥ w) = 0 from sub_eq_zero.1 <| funext fun i => congrFun₂ (k.eq_zero A big (Z := replicateCol Unit (w' - S *ᵥ w))
    (by rw [← replicateCol_mulVec, mulVec_sub, s'.proj, mulVec_mulVec, fix]) fun θ p => by rw [← replicateCol_mulVec, z θ p]; rfl) i ()
  intro θ p
  obtain ⟨⟨U, R, z, u, m, rfl, g, mem, r, rfl⟩, V, R', z', u', m', e, g', mem', r', rfl⟩ := And.intro s s'
  rw [mulVec_sub, mulVec_mulVec, h θ p, den, seqMat, Flat.limitMatrix_mulVec₂ _ (g' · |>.2), Flat.limitMatrix_mulVec₂ _ (g · |>.2)]
  have comm (a b : 𝕋.base.Fn) := (commute_evenEmbedding_oddEmbedding a b).map ev
  have odd {y} (z : I → 𝕋.base.Fn) (s : Shares (ev.comp (od.comp 𝕋.change.hom.toRingHom)) y) : Shares (ev.comp 𝕋.change.hom.toRingHom) ((ev <| ev <| z ·) * y) :=
    (s.mul fun _ _ => comm ..).mono fun y => ⟨od y, congrArg ev (map_oddEmbedding 𝕋.change.hom y)⟩
  refine funext fun i => .trans ((map_sub mk₃ ..).symm.trans (congrArg mk₃ (funext fun q => ?_))) (t.lim_eq_zero big ((k.eventually_mem big p l).mono fun q h =>
    sub_mem (t.combine_mem (p := [(k.τ q, 1)]) (List.forall_mem_singleton.2 h.1) (mem' q)) (t.combine_mem h.2 (mem q)))
    ((slow.isOldNull near u u' m m' e).congr (fun q => ev (Y.fn (k.τ q)) * od (σ q)) ?_) i)
  · simp [combine]
  refine (((odd (𝕋.value <| k.p ·) r).sub (odd (𝕋.change.hom <| Y.fn <| k.τ ·) r')).add ((((k.shares.map ev).map ev).mono fun y =>
    ⟨ev y, congrArg ev (map_ev 𝕋.change.hom y)⟩).dvd fun q => dvd_mul_right _ (ev (od (𝕋.change.hom (σ q))) * z q))).dvd fun q => dvd_of_eq ?_
  have : 𝕋.value [(k.τ q, 1)] = 𝕋.change.hom (Y.fn (k.τ q)) := by simp [value]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Prod.fst_sub, this, map_sub, map_mul, map_ev, map_oddEmbedding, mul_sub, sub_mul, mul_assoc, (comm (x q) _).left_comm]
  abel

end Cleared
end EvenSiteBaseChange
end FormsAsCovers.Summit.Near
