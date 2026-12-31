import Gln.GaussianModel.RankTwo.SignComparison.Cuts.Scaling.Defs
import Gln.GaussianModel.RankTwo.Descent.Sides.NearClasses
import Gln.GaussianModel.RankTwo.Points.Values.Symmetry

noncomputable section
namespace RankTwoForms.Same.Cuts.Dilation
open GaussianFoundations GaussianFoundations.Galois Maass Points Descent Filter Topology ValuedField

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {U : Set Lattices.Lat} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {w : Weight Q.P} {σ σ' : Symmetry S} {p s : ℝ × ℝ} {a t ε : ℝ}

theorem Acts.cls_sq {A B : Coeff S} {d : Dilation A B (1 / 2)} {g X} (h : d.Acts g) (x : A.surf.Fixed X) :
    B.surf.cls (d.sys X * d.sys X) = ((A.surf.cls X).1, g (A.surf.cls X).2) := by
  rw [Surf.cls_mul (h x).1 (h x).1, (h x).2, ← add_smul, add_halves, one_smul]

theorem eq_of_takes {A : Coeff S} {α β} (h : A.id.spec.Takes α β) : α = β := by
  obtain ⟨X, -, -, a, b⟩ := h.exists_seq
  have e (Y : (Fun A.k).Sub Unit) : Fun.map (.id _) Y = Y := by obtain ⟨y, _, rfl⟩ := exists_ultralimit_eq Y; simp
  exact tendsto_nhds_unique a (b.congr fun n => by simp [Sys.map, e])

theorem eq_of_sets {B B' : Shallow S} {g : B'.coeff.surf.Prim →ₗᵢ[ℝ] B.coeff.surf.Prim} {φ η η'} (n' : IsNear B'.coeff.id.spec φ η') (n : IsNear B.coeff.id.spec φ η)
    (e : B.ξ = B'.ξ) (h : ∀ ⦃s U ν⦄, 0 < s.1 ∧ 0 < s.2 → B'.Q.IsNear s U ν → B.Q.IsNear s U (ν.1, g ν.2)) : g η' = η := by
  obtain ⟨⟨θ, a, -⟩, θ', a', b⟩ := And.intro n.out n'.out
  have eq (q) : (θ q).2 = g (θ' q).2 := by
    obtain ⟨⟨ν, k⟩, ν', k'⟩ := And.intro (a q) (a' q)
    rw [eq_of_takes k.takes, eq_of_takes k'.takes, k.near.unique B.sides_pos k.measurable (h B.sides_pos (ν := ν') (by rw [Shallow.sides, e]; exact k'.near))]
  refine IsNear.unique ⟨n.isType, θ, a, fun t c => le_trans (le_of_eq ?_) (b t c)⟩ n
  rw [← g.norm_map]; simp only [eq, e, map_sub, map_sum, map_smul]

omit [ValuedField K] in
theorem plain_half (c : ∀ m, σ.member (m * .of (1 / 2) (1 / 2)) = σ'.member m) (p0 : 0 < p.1 ∧ 0 < p.2) (a b) :
    (Q.twist σ).plain (blocksOf p a b) = (Q.twist σ').plain (blocksOf (2 * p.1, p.2) (2 * a) (2 * b)) := by
  have ⟨_, _⟩ := p0
  have e {x y : ℝ} (u : 0 < x) (v : 0 < y) : Member.of (2 * x) (2 * y) * .of (1 / 2) (1 / 2) = .of x y :=
    have k {x : ℝ} (u : 0 < x) : Leg.real (2 * x) * .real (1 / 2) = .real x := by rw [← Leg.real_mul (by positivity) one_half_pos]; ring_nf
    Member.ext (by simp) (funext (Fin.forall_fin_two.2 ⟨k u, k v⟩))
  simp only [Sample.plain_twist, blocksOf, blocks, Multiset.map_add, Multiset.map_replicate, mul_div_mul_left _ _ (two_ne_zero' ℝ), skew, Member.mirror_of, ← c]
  rw [mul_div_assoc, e, e] <;> positivity

section
variable (d : Dilation (S := S) ⟨K, f.comp σ'.const⟩ ⟨K, f.comp σ.const⟩ t) (e : d.emb = .id _) (c : ∀ m, σ.member (m * .of t t) = σ'.member m)
include e c

theorem values {A : (Fun K).Sub Unit} {B} (m : (S.surf.map (f.comp σ'.const)).V.field A) (h : (Q.twist σ').Values w A B) : (Q.twist σ).Values w (d.map A) B :=
  .of_near fun ε pos => by
    obtain ⟨r, p, q⟩ := h ε pos
    have gen (m) : (S.surf.map (f.comp σ'.const)).V.field (fnOver S (f.comp σ'.const) (S.member m)) := by
      rw [(S.surf.isChange _).field_eq_fnField]; exact fnOver_mem S _ _
    have all (i) := SubField.perm_mem _ (r.g i).1 (gen (r.g i).2)
    have k := (S.surf.map (f.comp σ'.const)).V.le ((Surf.const_eq _).ge r.const)
    refine ⟨d.map (r.K.relImage _), _, ?_, (d.map.dist_eq m (Class.relImage _ k (Class.sigma _ all))).trans_lt p, q⟩
    rw [PHom.map_relImage _ k (Class.sigma _ all), PHom.map_sigma _ all]
    refine Tracks.image (.sigma fun i => ?_) ?_
    · have eq : d.map (fnOver S _ (S.member (r.g i).2)) = fnOver S _ _ := d.map_fn _
      rw [d.map.map_perm _ (gen _), eq, S.act_member]
      simpa [allCopies, c] using ((Q.twist σ).values_member w ((r.g i).2 * .of t t)).copy (r.g i).1
    · obtain ⟨C, -, eq⟩ := r.const
      rw [show d.map r.K = r.K from eq ▸ (d.map_const C).trans (by rw [e]; rfl)]
      exact .const r.const

theorem isLattice {X M} (x : (S.surf.map (f.comp σ'.const)).Fixed X) (h : (Q.twist σ').IsLattice w X M) : (Q.twist σ).IsLattice w (d.sys X) M := by
  obtain ⟨Y, ⟨N, A, B, l, v, rfl, y⟩, i⟩ := h
  obtain ⟨n, a, -⟩ := Sys.over_sys.1 x.isOver
  exact ⟨Y, ⟨N, _, B, l, d.values e c a v, by rw [sys, Sys.map_sys _ (Variety.le _ n) a]; exact congrArg (Maass.sys · _) (by simp [d.map_const, e]), y⟩, i⟩

end

variable {π : Q.P → Lattices.Lat} {T : Quadrics S (f.comp σ.const)} {T' : Quadrics S (f.comp σ'.const)}

variable (Q w π σ T) in
def Twists : Prop := ∃ g l s b r, T = ⟨Q.twist σ, w, g, π, l, s, b, r⟩

variable {d : Dilation (S := S) ⟨K, f.comp σ'.const⟩ ⟨K, f.comp σ.const⟩ (1 / 2)} {g : (S.surf.map (f.comp σ'.const)).Prim →ₗᵢ[ℝ] (S.surf.map (f.comp σ.const)).Prim}
  (h : d.Acts g) (e : d.emb = .id _) (c : ∀ m, σ.member (m * .of (1 / 2) (1 / 2)) = σ'.member m) (q : Twists Q w σ π T) (q' : Twists Q w σ' π T') (s0 : 0 < s.1 ∧ 0 < s.2)
include h e c q q' s0

theorem Acts.typed {X} (p0 : 0 < p.1 ∧ 0 < p.2) (a0 : 0 ≤ a) (e0 : 0 ≤ ε) (x : T'.Typed s X U (2 * a) (2 * p.1, p.2) (ε / 2)) : T.Typed s (d.sys X * d.sys X) U a p ε := by
  have sq {M x U α β} (_ : 0 < α) (_ : 0 < β) (k : T.HasRect M x U a p ((1 - ε / 2) * α / 2) ((1 - ε / 2) * β / 2) (ε / 2)) :
      T.HasRect (M * M) (x * x) U a p ((1 - ε) * α) ((1 - ε) * β) ε := (Volumes.rect_mul k k).mono a0 (by simp) (by nlinarith) (by nlinarith)
  obtain ⟨⟨_, _, _, _, _, rfl⟩, _, _, _, _, _, rfl⟩ := And.intro q q'
  obtain ⟨M, m, u, v⟩ := x.lattice
  have l := d.isLattice e c x.fixed m
  have o := x.fixed.isOver
  refine ⟨(h x.fixed).1.mul (h x.fixed).1, congr(($(h.cls_sq x.fixed)).1 0 / s.1 + ($(h.cls_sq x.fixed)).1 1 / s.2).trans_le (x.degree.trans (by linarith)), _, l.mul l, ?_⟩
  rw [Sys.rank_mul, show (d.sys X).rank = X.rank from (Sys.rank_sys ..).trans (d.map.exc_apply_apply (Variety.le _ o.source) o.kernel), Samp.map_mul]
  refine ⟨sq s0.1 (by linarith) ?_, sq (by linarith) s0.2 ?_⟩ <;>
    simp only [Quadrics.HasRect, Quadrics.blockFibre, plain_half c p0, mul_zero, div_div, mul_div_mul_left _ _ (two_ne_zero' ℝ)] at u v ⊢
  exacts [u, v]

theorem Acts.isNear {ν} (n : T'.IsNear s U ν) : T.IsNear s U (ν.1, g ν.2) := fun ε e0 => by
  filter_upwards [(tendsto_id.const_mul_atTop two_pos).eventually (n _ (half_pos e0)), eventually_ge_atTop 0] with a n a0
  have t := TendstoNhdsWithinIoi.const_mul (c := (0 : ℝ)) two_pos tendsto_id
  rw [mul_zero] at t
  refine eventually_curry_iff.2 ?_
  filter_upwards [t.eventually (eventually_curry_iff.1 n), self_mem_nhdsWithin] with δ n d0
  filter_upwards [n, eventually_gt_atTop 0] with r ⟨X, X', x, x', l⟩ r0
  refine ⟨_, _, h.typed e c q q' s0 ⟨d0, r0⟩ a0 e0.le x, h.typed e c q q' s0 ⟨d0, r0⟩ a0 e0.le x', le_trans ?_ (l.trans (half_le_self e0.le))⟩
  exact (congrArg (dist · _) (h.cls_sq x.fixed)).trans_le (by rw [Prod.dist_eq, Prod.dist_eq, g.dist_map])

end RankTwoForms.Same.Cuts.Dilation
