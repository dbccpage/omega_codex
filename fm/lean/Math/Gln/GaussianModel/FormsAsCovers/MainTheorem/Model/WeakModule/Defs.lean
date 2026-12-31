import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SmallImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Flat.Action
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Thickness
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Free.SectionTerms

noncomputable section

namespace FormsAsCovers.Summit.Weak
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology MulOpposite Model Model.Over Matrix Set
open GaussianFoundations.TestsBoundedBy (even odd spare)
open scoped ENNReal

variable {P S K L ι : Type} [Divisors P] [Ring S] [OpField K] [OpField L] [Fintype ι] {d : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {a b c h u v : Deg H} {θ ε r : ℝ}

local notation "𝐡" => Tests.Space.polar H

theorem lies_of_spare {T : Set Site} {x : K} (c : T.Countable) (h : ∀ g : 𝔖, (∀ s ∈ T, g s = s) → spare g • x = x) : Lies (range odd ∪ even '' T) x := by
  obtain ⟨U, cU, o⟩ := exists_lies x
  have k := cU.preimage even.injective
  obtain ⟨b, d⟩ := Site.exists_disjoint (k.mono (sdiff_subset (t := T))) (c.union k)
  obtain ⟨g, u, v⟩ := Site.exists_glue₂ c (k.mono (sdiff_subset (t := T))) 1 b disjoint_sdiff_right (by simpa using d.mono_left subset_union_left)
  refine (o.inter (h g u ▸ o.image (spare g))).mono ?_
  rintro _ ⟨m, s, n, rfl⟩
  obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := TestsBoundedBy.even_or_odd s
  · rw [TestsBoundedBy.spare_even] at m ⊢
    by_cases t : s ∈ T
    exacts [.inr ⟨s, t, congrArg _ (u s t).symm⟩, (disjoint_left.1 d (.inr m) ⟨s, ⟨n, t⟩, (v s ⟨n, t⟩).symm⟩).elim]
  · exact .inl ⟨s, (TestsBoundedBy.spare_odd g s).symm⟩

theorem exists_even {x : K} (o : Lies (range even) x) : ∃ c, ev c = x := by
  obtain ⟨S, sub, s, l⟩ := o.exists_countable
  obtain ⟨g, e⟩ := Site.exists_extend (s.preimage even.injective) even.injective.injOn
  exact ⟨_, (move_eq _ ((l.image g⁻¹).mono (image_subset_iff.2 fun _ m => by
    obtain ⟨t, rfl⟩ := sub m; rwa [mem_preimage, g.inv_eq_iff_eq.2 (e t m).symm])) e).trans (smul_inv_smul ..)⟩

variable (H) in
def NearlyFixed {ι : Type} (ε : ℝ) (s : ι → Y.Ring) : Prop :=
  ∃ τ ∈ Y.all.sec (ε • H.1), 1 - ε ≤ ‖Y.fn τ‖ ∧ ∃ y, ‖y‖ ≤ ε ∧ ∀ i, ∃ f, y ∣ Y.fn τ * Y.embed f - Y.fn (s i)

variable (H) in
structure Degrees where
  Mem : Deg H → Prop
  add {a v : Deg H} : Mem a → IsConvex v.1 → Mem (a + v)
  down {a : Deg H} : Mem a → ∀ᶠ θ in 𝓝[>] 0, Mem (Over.lower a θ)

instance : CoeFun (Degrees H) fun _ => Deg H → Prop := ⟨Degrees.Mem⟩

instance : Top (Degrees H) := ⟨fun _ => True, fun _ _ => trivial, fun _ => univ_mem⟩

variable {G : Degrees H} {n : Deg H → ℕ} {sec : (P → ℝ) → AddSubgroup S}

variable (H) in
def ample : Degrees H where
  Mem a := ∃ θ > 0, IsConvex (Over.lower a θ).1
  add {a v} h c := h.imp fun θ => .imp_right fun k => isConvex_add (a := Over.lower a θ + v) (Divisors.add_mem k c) le_rfl (by unfold Model.Over.lower; module)
  down := fun ⟨θ, p, c⟩ => mem_of_superset (Ioo_mem_nhdsGT p) fun η l => ⟨_, sub_pos.2 l.2, isConvex_add c le_rfl (by unfold Model.Over.lower; module)⟩

theorem isConvex_of_ample : ample H a → IsConvex a.1 | ⟨_, p, c⟩ => isConvex_add c p.le (sub_add_cancel ..).symm

theorem Degrees.up (G : Degrees H) (g : G a) (p : 0 < θ) : G (a + θ • 𝐡) := G.add g (Divisors.smul_mem p.le H.2)

variable (G sec K n) in
structure Rows where
  act (a b : Deg H) : S → Matrix (Fin (n b)) (Fin (n a)) K
  add {a b : Deg H} {s t : S} : s ∈ sec ↑(b - a) → t ∈ sec ↑(b - a) → act a b (s + t) = act a b s + act a b t
  mul {a b c : Deg H} {s t : S} : G b → s ∈ sec ↑(b - a) → t ∈ sec ↑(c - b) → act b c t * act a b s = act a c (t * s)
  off {a b : Deg H} (s : S) : ¬(G a ∧ G b) → act a b s = 0
  one (a : Deg H) : 1 ∈ sec ↑(a - a)

namespace Rows
variable (R : Rows K G n sec) {s t : S}

theorem mul' (g : G a → G c → G b) (m : s ∈ sec ↑(b - a)) (k : t ∈ sec ↑(c - b)) : R.act b c t * R.act a b s = R.act a c (t * s) := by
  by_cases p : G b
  exacts [R.mul p m k, by rw [R.off t (p ·.1), R.off (t * s) fun h => p (g h.1 h.2), Matrix.zero_mul]]

theorem mul_one (m : s ∈ sec ↑(b - a)) : R.act a b s * R.act a a 1 = R.act a b s := by rw [R.mul' (fun h _ => h) (R.one a) m, _root_.mul_one]

theorem one_mul (m : s ∈ sec ↑(b - a)) : R.act b b 1 * R.act a b s = R.act a b s := by rw [R.mul' (fun _ h => h) m (R.one b), _root_.one_mul]

def hom (a b : Deg H) : sec ↑(b - a) →+ Matrix (Fin (n b)) (Fin (n a)) K := .mk' (R.act a b ·) fun s t => R.add s.2 t.2

theorem act_zero : R.act a b 0 = 0 := (R.hom a b).map_zero

theorem sub (m : s ∈ sec ↑(b - a)) (k : t ∈ sec ↑(b - a)) : R.act a b (s - t) = R.act a b s - R.act a b t := (R.hom a b).map_sub ⟨s, m⟩ ⟨t, k⟩

theorem sum {s : ι → S} (m : ∀ i, s i ∈ sec ↑(b - a)) : R.act a b (∑ i, s i) = ∑ i, R.act a b (s i) := by
  simpa only [hom, AddMonoidHom.mk'_apply, AddSubmonoidClass.coe_finsetSum] using map_sum (R.hom a b) (fun i => ⟨_, m i⟩) .univ

theorem exists_of (one : ∀ a : Deg H, 1 ∈ sec ↑(a - a)) (p : ∀ a b : Deg H, S → Matrix (Fin (n b)) (Fin (n a)) K → Prop)
    (some : ∀ {a b : Deg H} {s}, G a → G b → s ∈ sec ↑(b - a) → ∃ x, p a b s x)
    (add : ∀ {a b : Deg H} {s t x y z}, G a → G b → s ∈ sec ↑(b - a) → t ∈ sec ↑(b - a) → p a b s x → p a b t y → p a b (s + t) z → z = x + y)
    (mul : ∀ {a b c : Deg H} {s t x y}, G a → G b → G c → s ∈ sec ↑(b - a) → t ∈ sec ↑(c - b) → p a b s x → p b c t y → t * s ∈ sec ↑(c - a) ∧ ∀ z, p a c (t * s) z → y * x = z) :
    ∃ R : Rows K G n sec, ∀ {a b : Deg H} {s}, G a → G b → s ∈ sec ↑(b - a) → p a b s (R.act a b s) := by
  have this (a b s) : ∃ x, (¬(G a ∧ G b) → x = 0) ∧ (G a → G b → s ∈ sec ↑(b - a) → p a b s x) := by
    by_cases h : G a ∧ G b ∧ s ∈ sec ↑(b - a)
    exacts [(some h.1 h.2.1 h.2.2).imp fun _ k => ⟨(absurd ⟨h.1, h.2.1⟩ ·), fun _ _ _ => k⟩, ⟨0, fun _ => rfl, fun a b m => (h ⟨a, b, m⟩).elim⟩]
  choose x off k using this
  refine ⟨⟨x, fun {a b s t} m o => ?_, fun {a b c s t} g m o => ?_, off _ _, one⟩, k _ _ _⟩
  · by_cases h : G a ∧ G b
    exacts [have k s := k a b s h.1 h.2; add h.1 h.2 m o (k _ m) (k _ o) (k _ (add_mem m o)), by simp only [off _ _ _ h, add_zero]]
  by_cases ga : G a; swap; rw [off a b _ (ga ·.1), off a c _ (ga ·.1), Matrix.mul_zero]
  by_cases gc : G c; swap; rw [off b c _ (gc ·.2), off a c _ (gc ·.2), Matrix.zero_mul]
  exact (mul ga g gc m o (k _ _ _ ga g m) (k _ _ _ g gc o)).elim fun m e => e _ (k _ _ _ ga gc m)

@[simps] def map (φ : K →+* L) : Rows L G n sec :=
  ⟨fun a b s => (R.act a b s).map φ, fun m k => by rw [R.add m k, Matrix.map_add _ (map_add φ)], fun g m k => by rw [← R.mul g m k, Matrix.map_mul], fun s h => by simp [R.off s h], R.one⟩

def dim (a : Deg H) : ℝ := Mx.rk (R.act a a 1)

theorem dim_nonneg (a) : 0 ≤ R.dim a := Mx.rk_nonneg _

theorem rk_le_left (m : s ∈ sec ↑(b - a)) : Mx.rk (R.act a b s) ≤ R.dim a := R.mul_one m ▸ Mx.rk_mul_le_right ..

theorem rk_le_right (m : s ∈ sec ↑(b - a)) : Mx.rk (R.act a b s) ≤ R.dim b := R.one_mul m ▸ Mx.rk_mul_le_left ..

def Kernels (a v : Deg H) (r : ℝ) : Prop := ∀ s ∈ sec v, IsUnit s → R.dim a ≤ Mx.rk (R.act a (a + v) s) + r

structure Keeps (Z : ∀ a, Submodule Kᵐᵒᵖ (Fin (n a) → K)) : Prop where
  one {a : Deg H} {v : Fin (n a) → K} : IsConvex a.1 → v ∈ Z a → R.act a a 1 *ᵥ v = v
  mem {a b : Deg H} {s : S} {v : Fin (n a) → K} : IsConvex a.1 → IsConvex b.1 → s ∈ sec ↑(b - a) → v ∈ Z a → R.act a b s *ᵥ v ∈ Z b

abbrev matrices {F : Tests.Filtration (convex P) d S} (R : Rows K ⊤ n F.sec) : Matrices F K n := ⟨R.act, R.add, R.mul trivial⟩

end Rows

variable (G) in
structure Action (j : Y.C →ₒ L) where
  n : Deg H → ℕ
  R : Rows L G n Y.all.sec
  smul {a b : Deg H} {s : Y.Ring} (g : 𝔖) : s ∈ Y.all.sec ↑(b - a) → R.act a b (g • s) = spare g • R.act a b s
  const (a : Deg H) (c : ℕ → UltraPower Y.K late) : R.act a a (Y.const c) = ev (j (UltraPower.mk late c)) • R.act a a 1
  upper {a : Deg H} {ε : ℝ} : G a → 0 < ε → ∀ᶠ θ : ℝ in 𝓝[>] 0, R.dim (a + θ • 𝐡) ≤ R.dim a + ε ∧ R.Kernels a (θ • 𝐡) ε
  lower {a : Deg H} {ε : ℝ} : G a → 0 < ε → ∀ᶠ θ in 𝓝[>] 0, R.dim a ≤ R.dim (Over.lower a θ) + ε ∧ R.Kernels (Over.lower a θ) (θ • 𝐡) ε

namespace Action
variable {j : Y.C →ₒ L} (A : Action G j) {s : Y.Ring}

def Spans (h v : Deg H) (ω D : ℝ) : Prop := ∀ᶠ ε in 𝓝[>] 0, ∀ ⦃ι : Type⦄ [Fintype ι] ⦃s : ι → Y.Ring⦄, NearlyFixed H ε s →
  ∀ ⦃N : ℕ⦄ ⦃Λ ρ : ℝ⦄, (∀ i, s i ∈ Y.all.sec v) → 0 < N → 0 < Λ → N * D < Λ * ρ →
  ∃ ξ : Fin (A.n h) → L, (∀ i, Lies (range odd) (ξ i)) ∧ op (od (corner L N)) • ξ = ξ ∧
    A.R.dim h * (excess Y.C Λ (range (Y.fn <| s ·)) ∅ - ρ) ≤ Rk.real (Free.comb (C := L) fun i => A.R.act h (h + v) (s i) *ᵥ ξ).range ⊥ + ω

theorem lies {S : Set Site} (m : s ∈ Y.all.sec ↑(b - a)) (l : Lies S s) (i k) : Lies (range odd ∪ even '' S) (A.R.act a b s i k) :=
  let ⟨_, sub, c, l⟩ := l.exists_countable
  (lies_of_spare c fun g f => congrFun₂ ((A.smul g m).symm.trans (congrArg _ (l.fixed f))) i k).mono (union_subset_union_right _ (image_mono sub))

theorem odd_one (m : 1 ∈ Y.all.sec ↑(b - a)) (i j) : Lies (range odd) (A.R.act a b 1 i j) := by simpa using A.lies (S := ∅) m (.of_fixed smul_one) i j

theorem exists_comb {s : ι → Y.Ring} (m : ∀ j, s j ∈ Y.all.sec ↑(b - h)) (c : ι → Y.C) : ∃ t ∈ Y.all.sec ↑(b - h),
    Y.fn t = Free.comb (Y.fn <| s ·) c ∧ A.R.act h b t = ∑ i, op (ev (j (c i))) • A.R.act h b (s i) := by
  obtain ⟨a, rfl⟩ := (UltraPower.mk_surjective late).comp_left c
  have k j := Y.all.mul_mem_sub (const_mem_sub (a j) h) (m j)
  refine ⟨∑ j, s j * Y.const (a j), sum_mem fun j _ => k j, by simp only [map_sum, _root_.map_mul, fn_const]; rfl, (A.R.sum k).trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  rw [← A.R.mul' (fun h _ => h) (const_mem_sub _ h) (m i), A.const, (Matrix.ext fun u v => ((lies_ev _).apart (A.odd_one (A.R.one h) u v) disjoint_halves).commute :
    ev (j (UltraPower.mk late (a i))) • A.R.act h h 1 = op (ev (j (UltraPower.mk late (a i)))) • A.R.act h h 1), Matrix.mul_smul, A.R.mul_one (m i)]; rfl

theorem le_rk (k : A.R.Kernels a v r) (c : IsConvex v.1) (m : s ∈ Y.all.sec v) : A.R.dim a * ‖Y.fn s‖ ≤ Mx.rk (A.R.act a (a + v) s) + r := by
  obtain ⟨z, n, c, l, u⟩ := exists_completion c m
  have o : z * Y.const c ∈ Y.all.sec v := by simpa using Y.all.mul n (Y.const_mem_sec c)
  have := k _ (add_mem m o) u
  grw [A.R.add (mem_step m a) (mem_step o a), Mx.rk_add_le, ← A.R.mul' (fun h _ => h) (const_mem_sub c a) (mem_step n a), Mx.rk_mul_le_right, A.const,
    Mx.rk_smul (a := A.R.act a a 1) ((lies_ev _).apart (y := A.R.act a a 1) (lies_pi.2 fun i => lies_pi.2 (A.odd_one (A.R.one a) i)) disjoint_halves), rkOf_field, norm_hom, j.rank_map, ← Rows.dim] at this
  linarith [mul_le_mul_of_nonneg_right l (A.R.dim_nonneg a)]

def shared (h b : Deg H) (y : Y.Fn) : Submodule Lᵐᵒᵖ (Fin (A.n b) → L) := ⨆ s : {s // s ∈ Y.all.sec ↑(b - h) ∧ y ∣ Y.fn s}, Mx.img (A.R.act h b s)

theorem exists_generic {s : ι → Y.Ring} {y} (m : ∀ j, s j ∈ Y.all.sec ↑(b - h) ∧ y ∣ Y.fn (s j)) (g : G (h + u)) (g' : G b) (p : 0 < ε) :
    ∃ β ∈ Y.all.sec ↑(b - h), y ∣ Y.fn β ∧ ∀ τ ∈ Y.all.sec u, β * τ = 0 → ∃ σ ∈ Y.all.sec u, ‖Y.fn σ‖ = ‖Y.fn τ‖ ∧
      Rk ((⨆ j, Mx.img (A.R.act h b (s j))).map (Mx.lin (A.R.act b (b + u) σ))) (Mx.img (A.R.act (h + u) (b + u) β)) ≤ .ofReal ε := by
  let alg := algebraAlong ℚ (j.comp ((UltraPower.diag late).comp (UltraPower.diag late)))
  let Γ := Y.all.sec ↑(b - h) ⊓ (ideal Y.C y).toAddSubgroup.comap (Y.fn : Y.Ring →+ Y.Fn)
  obtain ⟨ρ, q, few⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := Fintype.card ι) (by simp) (ENNReal.ofReal_pos.2 p).ne'
  obtain ⟨β, best⟩ := Free.exists_greatest (C := L) (G := Γ) (Rk.ne_top _ _)
    (.mk' (fun s : Γ => Mx.lin (A.R.act (h + u) (b + u) s.1)) fun s t => LinearMap.ext fun v =>
      (congrArg (· *ᵥ v) (A.R.add (mem_shift s.2.1 u) (mem_shift t.2.1 u))).trans (add_mulVec ..)) (ε := ρ) (mod_cast q.ne')
  simp only [AddMonoidHom.mk'_apply] at best
  refine ⟨β, β.2.1, β.2.2, fun τ mτ zero => ?_⟩
  obtain ⟨θ, comm⟩ := exists_commuting τ s
  have m₁ : τ * Y.const ↑θ⁻¹ ∈ Y.all.sec u := by simpa only [add_zero] using Y.all.mul mτ (Y.const_mem_sec ↑θ⁻¹)
  have m₂ : Y.const θ * τ * Y.const ↑θ⁻¹ ∈ Y.all.sec u := by simpa only [zero_add, mul_assoc] using Y.all.mul (Y.const_mem_sec θ) m₁
  refine ⟨_, m₂, by rw [_root_.map_mul, _root_.map_mul, rank_mul_unit ((θ⁻¹.isUnit.map Y.const).map Y.fn), rank_unit_mul ((θ.isUnit.map Y.const).map Y.fn)], ?_⟩
  rw [Submodule.map_iSup]
  refine (Rk.iSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ (ρ : ℝ≥0∞) fun j _ => ?_).trans ((nsmul_eq_mul' ..).trans_le few.le))
  have m₃ : s j * Y.const θ ∈ Y.all.sec ↑(b - h) := Y.all.mul_mem_sub (const_mem_sub _ h) (m j).1
  refine (Rk.mono_left ?_).trans (best ⟨_, m₃, (m j).2.trans (map_dvd Y.fn (dvd_mul_right (s j) (Y.const θ)))⟩)
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  refine ⟨A.R.act h (h + u) (τ * Y.const ↑θ⁻¹) *ᵥ v, Mx.mem_ker.2 ?_, ?_⟩
  · rw [mulVec_mulVec, A.R.mul g (mem_step m₁ h) (mem_shift β.2.1 u), ← mul_assoc, zero, zero_mul, A.R.act_zero, zero_mulVec]
  simp only [Mx.lin_apply, mulVec_mulVec]
  rw [A.R.mul g (mem_step m₁ h) (mem_shift m₃ u), A.R.mul g' (m j).1 (mem_step m₂ b), (comm j).eq]; simp only [mul_assoc]

theorem exists_shared (big : X.IsBig H) (g : G h) (g' : G b) (p : 0 < ε) : ∃ η > 0, ∀ y, ‖y‖ ≤ η → Rk (A.shared h b y) ⊥ ≤ .ofReal ε := by
  classical
  obtain ⟨e, z, small⟩ := exists_pos_mul_lt p (A.R.dim h + A.R.dim b + 4)
  obtain ⟨δ, ⟨grow, kh⟩, ⟨-, kb⟩, pos : 0 < δ⟩ := ((A.upper g z).and ((A.upper g' z).and eventually_mem_nhdsWithin)).exists
  obtain ⟨D, c, le⟩ := exists_convex_ge (b - h)
  obtain ⟨η, q, ann⟩ := exists_annihilator (Y := Y) c (big.smul pos).convex (big.smul pos).pos z
  refine ⟨η, q, fun y l => Free.Rk_iSup_le fun t => ?_⟩
  obtain ⟨β, mβ, ⟨_, dvd⟩, best⟩ := A.exists_generic (s := fun s : t => s.1.1) (y := y) (·.1.2) (G.up g pos) g' z
  obtain ⟨τ, mτ, large, zero⟩ := ann β (Y.sec_le le mβ) (by rw [dvd]; exact (Laurent.rank_mul_le_left ..).trans l)
  obtain ⟨σ, mσ, same, few⟩ := best τ mτ zero
  obtain ⟨Z, eq⟩ := Mx.exists_eq_img (Submodule.fg_iSup _ fun s : t => Mx.fg_img (A.R.act h b s.1.1))
  have fix : A.R.act b b 1 * Z = Z := mulVec_ext fun w => (mulVec_mulVec ..).symm.trans <| (eq.ge.trans (iSup_le (a := (Mx.lin (A.R.act b b 1)).eqLocus .id) fun s => by
    rintro _ ⟨v, rfl⟩; simp [A.R.one_mul s.1.2.1])) ⟨w, rfl⟩
  rw [eq] at few ⊢
  rw [Mx.Rk_img]; refine ENNReal.ofReal_le_ofReal ?_
  rw [← Mx.img_mul] at few
  have e₁ := rk_frobenius (A.R.act b (b + δ • 𝐡) σ) (A.R.act b b 1) Z
  have e₂ : Mx.rk (A.R.act b (b + δ • 𝐡) σ * Z) ≤ _ + Mx.rk (A.R.act (h + δ • 𝐡) (b + δ • 𝐡) β) := Rk.real_triangle _ _ ⊥ (Rk.ne_top _ _) (Rk.ne_top _ _)
  have e₃ := rk_frobenius (A.R.act (h + δ • 𝐡) (b + δ • 𝐡) β) (A.R.act _ _ 1) (A.R.act h (h + δ • 𝐡) τ)
  rw [A.R.mul_one (mem_step mσ b), fix, ← Rows.dim] at e₁
  rw [A.R.mul_one (mem_shift mβ _), A.R.one_mul (mem_step (u := δ • 𝐡) mτ h), A.R.mul (G.up g pos) (mem_step (u := δ • 𝐡) mτ h) (mem_shift mβ _), zero, A.R.act_zero, Mx.rk_zero, ← Rows.dim] at e₃
  rw [Gauge.real] at e₂
  linarith [A.le_rk kh (big.smul pos).convex mτ, same ▸ A.le_rk kb (big.smul pos).convex mσ, ENNReal.toReal_le_of_le_ofReal z.le few,
    mul_le_mul_of_nonneg_left large (A.R.dim_nonneg h), mul_le_mul_of_nonneg_left large (A.R.dim_nonneg b)]

end Action

end FormsAsCovers.Summit.Weak
