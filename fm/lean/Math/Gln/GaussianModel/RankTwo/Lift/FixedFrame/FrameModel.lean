import Gln.GaussianModel.RankTwo.Lift.FixedFrame.FrameCopies
import Gln.GaussianModel.RankTwo.Lift.BoundedHeight.Parameters.Defs

set_option maxHeartbeats 1000000
noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass ValuedField Heights

theorem Amb.Is.balancedAt {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝒦 : Kit K P} {N : Amb K P} {N' θ ξ μ} (h : N.Is N') (f : 𝒦.Frame N)
    (t : θ ∈ Set.Icc 1 𝒦.H) (l : 2 * 𝒦.η ≤ ξ * N.vol) (p : 0 < μ) (m : μ ≤ N.vol * 𝒦.unit N.gen) : N'.toSample₂.BalancedAt 𝒦.w θ ξ μ := by
  have _ := one_pos.trans_le t.1
  have _ := p.trans_le m
  have _ := 𝒦.unit_pos N.gen
  have _ := h.1.rank_pos
  refine (h.1.balancedAt_of_le_len fun J j _ w => ?_).of_le m
  rw [← h.3] at j w ⊢
  have a := 𝒦.length_triangle N N.source J (𝒦.zero N θ) (v := ⟨θ, w⟩)
  have : N.vol * (θ - N.share 𝒦.w θ J - θ * ξ) ≤ 𝒦.length N N.source J := by
    simp only [← 𝒦.dim_def] at a
    linarith [𝒦.le_dim f (θ := θ) (by degs), 𝒦.dim_le_share N θ J, mul_le_mul_of_nonneg_right t.1 (show 0 ≤ ξ * N.vol by linarith [𝒦.η_pos])]
  rw [Kit.Data.length, h.5, le_div_iff₀ (by positivity), h.share] at this
  linarith

namespace Fixed
variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝓛 : Legs S j)

variable (E) in
@[ext] structure Kind where
  D : Sys (Fun E)
  s : Multiset Member

@[simps] instance : Mul (Kind E) := ⟨fun k l => ⟨k.D * l.D, k.s + l.s⟩⟩

instance : CommSemigroup (Kind E) where
  mul_assoc _ _ _ := Kind.ext (mul_assoc ..) (add_assoc ..)
  mul_comm _ _ := Kind.ext (mul_comm ..) (add_comm ..)

section
variable {𝓛} {F G : Form 𝓛} {O : Sys (Fun E)} {k l : Kind E}

def Based (F : Form 𝓛) (O : Sys (Fun E)) (k : Kind E) : Prop := ∃ M X : Form 𝓛, M.Is O 0 ∧ X.Is k.D k.s ∧ Disjoint M.sites X.sites ∧ M * X = F

theorem Based.is (h : Based F O k) : F.Is (O * k.D) k.s := by obtain ⟨M, X, m, x, _, rfl⟩ := h; simpa using m.mul x

theorem Based.mul {D s} (h : Based F O k) (g : G.Is D s) (d : Disjoint F.sites G.sites := by sites) : Based (F * G) O (k * ⟨D, s⟩) := by
  obtain ⟨M, X, m, x, _, rfl⟩ := h
  exact ⟨M, _, m, x.mul g, by sites, (mul_assoc ..).symm⟩

end

def Multiplies (u : MainLog) (θ₀ e ζ μ : ℝ) (p : Sys (Fun E) × ℝ) (D D' : Sys (Fun E)) (s s' : Multiset Member) : Prop :=
  ∀ ⦃M F X : Form 𝓛⦄ (T : Set Site), T.Countable → M.Is p.1 0 → F.Is D s → X.Is D' s' → Disjoint M.sites F.sites → Disjoint (T ∪ (M * F).sites) X.sites →
    ((M * X).space u).toSample₂.BalancedAt 𝓛.Q.w 1 ζ (μ * p.2) → ∃ G G' : Space _ _, G.IsConst ∧ G'.IsConst ∧ Disjoint (T ∪ (M * F).sites) G.sites ∧
      Disjoint (M * X).sites G'.sites ∧ ∀ θ ≥ θ₀, 𝓛.Akin ((M * F).space u * G) ((M * X).space u * G') θ e p.2

structure Window (Λ Θ θ₀ e : ℝ) extends BoundedHeightData 𝓛 where
  At : MainLog → Kit 𝓛.K 𝓛.Q.P → Prop
  O : Sys (Fun E)
  pair : (Bool → ℝ) → Multiset Member
  «over» : O.Over (𝓛.neutral.image (Fun.const E)) (surface S j).field
  numbers : 0 < e ∧ e ≤ 1 ∧ 0 < θ₀ ∧ θ₀ ≤ 1 ∧ 1 ≤ Λ ∧ 99 * Λ ≤ Θ ∧ 99 * Θ ≤ H
  κ_pos {g} : g ≤ 9 → 0 < κ g
  good {u 𝒦} : At u 𝒦 → ∃ 𝒦₀, Good u 𝒦₀ ∧ 𝒦.toData = 𝒦₀.toData.withError η
  fine {u 𝒦} : At u 𝒦 → 𝒦.Fine 𝓛.Q.w Λ Θ θ₀ e
  unit_mem {u 𝒦 g} : At u 𝒦 → g ≤ 9 → 𝒦.unit g ∈ Set.Icc (κ g / 2) (κ g) ∧ Λ ≤ 𝒦.unit g
  unit_near {u 𝒦 g} : At u 𝒦 → g ≤ 9 → (1 - e) * κ g ≤ 𝒦.unit g
  oneDirectionalDecomposition {a c : Bool → ℝ} : (∀ i, c i ∈ Set.Icc 0 (a i) ∧ a i ≤ Λ) → ∃ (d : Bool → ℝ) (s t : Bool → _), s true + s false + t true + t false = pair a ∧
    (∀ i, c i + d i ∈ Set.Icc (a i) (a i + e) ∧ rod i (c i) = O * Heights.prod S j (s i) ∧ rod i (d i) = O * Heights.prod S j (t i)) ∧
      ∀ u 𝒦, At u 𝒦 → ∀ g ≤ 9, a true * a false * κ g ≤ (c true + d true) * (c false + d false) * 𝒦.unit g

namespace Window
variable {𝓛} {Λ Θ θ₀ e : ℝ} {u : MainLog} (𝒲 : Window 𝓛 Λ Θ θ₀ e) {𝒦 : Kit 𝓛.K 𝓛.Q.P} {M F : Form 𝓛} {a c : Bool → ℝ} {g : ℕ} {U : Set Site}

theorem basic (h : 𝒲.At u 𝒦) (m : M.Is (𝒲.base g) 0) (l : g ∈ Set.Icc 1 9) : 𝒦.Basic ((M.basic 0 g).amb u) := by
  obtain ⟨𝒦₀, k, e⟩ := 𝒲.good h
  rw [e, m.1.amb_basic_eq_factor]
  exact 𝒲.basic_base k l (m.1.space u) (by simpa using m.reduces u)

structure IsModel (g : ℕ) (a c : Bool → ℝ) (N : Form 𝓛) : Prop where
  is : N.Is (𝒲.base g * 𝒲.O ^ 4) (𝒲.pair a)
  based : Based N (𝒲.base g) ⟨𝒲.O ^ 4, 𝒲.pair a⟩
  sys : N.sys = N.whole
  gen : N.gen = g
  count : N.count = 5
  deg (i) : N.deg i ∈ Set.Icc (a i) (a i + e)
  made : Made 𝒲.H 𝒲.base 𝒲.rod g 5 N.sys
  splits {u : MainLog} {𝒦 : Kit _ _} : 𝒲.At u 𝒦 → ∀ i, 𝒦.Splits (N.amb u) i (c i)
  vol {u : MainLog} {𝒦 : Kit _ _} {k : ℕ} : 𝒲.At u 𝒦 → k ≤ 9 → a true * a false * 𝒲.κ k ≤ (N.amb u).vol * 𝒦.unit k

theorem exists_model (m : M.Is (𝒲.base g) 0) (l : g ∈ Set.Icc 1 9) (h : ∀ i, c i ∈ Set.Icc 0 (a i) ∧ a i ≤ Λ) (v : U.Countable) :
    ∃ X : Form 𝓛, X.Is (𝒲.O ^ 4) (𝒲.pair a) ∧ Disjoint (U ∪ M.sites) X.sites ∧ 𝒲.IsModel g a c (M.basic 0 g * X) := by
  obtain ⟨d, s, t, e₀, r, w⟩ := 𝒲.oneDirectionalDecomposition h
  have n := 𝒲.numbers
  have hc (i) : c i ∈ Set.Icc 0 𝒲.H := by grind [h i]
  have hd (i) : d i ∈ Set.Icc 0 𝒲.H := by grind [h i, (r i).1]
  have k {i x s} (l : x ∈ Set.Icc 0 𝒲.H) (e : 𝒲.rod i x = 𝒲.O * Heights.prod S j s) (U : Set Site) (v : U.Countable) : ∃ F : Form 𝓛, F.Is 𝒲.O s ∧
      Disjoint U F.sites ∧ (F.sys = 𝒲.rod i x ∧ F.deg = Pi.single i x ∧ F.gen = 0 ∧ F.count = 1) ∧ ∀ u 𝒦, 𝒲.At u 𝒦 → 𝒦.Basic (F.amb u) := by
    obtain ⟨F, f, d⟩ := Form.exists_is 𝒲.over s v
    refine ⟨_, f.basic (Pi.single_nonneg.2 l.1) 0, d, ⟨f.eq.trans e.symm, rfl, rfl, rfl⟩, fun u 𝒦 h => ?_⟩
    obtain ⟨𝒦₀, k, e'⟩ := 𝒲.good h
    rw [e', f.1.amb_basic_eq_factor]
    exact 𝒲.basic_oneDirectional k l (f.1.space u) (e ▸ f.reduces u)
  obtain ⟨A, i₁, _, e₁, b₁⟩ := k (hc true) (r _).2.1 (U ∪ M.sites) (by valid)
  obtain ⟨B, i₂, _, e₂, b₂⟩ := k (hc false) (r _).2.1 (U ∪ M.sites ∪ A.sites) (by valid)
  obtain ⟨C, i₃, _, e₃, b₃⟩ := k (hd true) (r _).2.2 (U ∪ M.sites ∪ A.sites ∪ B.sites) (by valid)
  obtain ⟨D, i₄, _, e₄, b₄⟩ := k (hd false) (r _).2.2 (U ∪ M.sites ∪ A.sites ∪ B.sites ∪ C.sites) (by valid)
  clear k
  have x : (A * B * C * D).Is (𝒲.O ^ 4) (𝒲.pair a) := by simpa [e₀, pow_succ] using ((i₁.mul i₂).mul i₃).mul i₄
  have _ : (M.basic 0 g).sites = M.sites := rfl
  have y := (m.basic le_rfl g).mul x
  rw [zero_add] at y
  refine ⟨_, x, by sites, y, ⟨_, _, m.basic le_rfl g, x, by sites, rfl⟩, .trans ?_ y.eq.symm, by simp [e₁, e₂, e₃, e₄], by simp [e₁, e₂, e₃, e₄],
    fun i => by cases i <;> simpa [e₁, e₂, e₃, e₄] using (r _).1, ?_, fun {u 𝒦} h i => ?_, fun h l => by simpa [Amb.vol, e₁, e₂, e₃, e₄] using w _ _ h _ l⟩
  · simp only [Form.mul_sys, Form.basic_sys, Form.whole, m.eq, e₁, e₂, e₃, e₄, r, ← e₀, prod_add, prod_zero, pow_succ, pow_zero]
    ac_rfl
  · simpa [Form.whole, m.eq, e₁, e₂, e₃, e₄, mul_assoc] using
      ((Made.late (base := 𝒲.base) (rod := 𝒲.rod) l (hc true) (hc false)).mul (.rod (i := true) (hd true)) l.1).mul (.rod (i := false) (hd false)) l.1
  have ⟨_, _, _, _, _⟩ := And.intro (𝒲.basic h m l) (And.intro (b₁ _ _ h) (And.intro (b₂ _ _ h) (And.intro (b₃ _ _ h) (b₄ _ _ h))))
  have z {X} (p : 𝒦.Plain X) (e : X.gen = 0) (d : Disjoint M.sites X.sites) : 𝒦.Late ((M.basic 0 g).amb u * X) := ⟨_, X, ‹_›, p, e ▸ l.1, d, rfl⟩
  simp only [Form.form_ambient_mul]
  cases i
  · exact ⟨_, D.amb u, z (X := A.amb u * B.amb u * C.amb u) (by amb) (by simp [e₁, e₂, e₃]) (by sites), by amb, e₄.2.2.1, by simp [e₁, e₂, e₃], by simp [e₄],
      by sites, by ac_rfl⟩
  · exact ⟨_, C.amb u, z (X := A.amb u * B.amb u * D.amb u) (by amb) (by simp [e₁, e₂, e₄]) (by sites), by amb, e₃.2.2.1, by simp [e₁, e₂, e₄], by simp [e₃],
      by sites, by ac_rfl⟩

theorem exists_isModel (l : g ∈ Set.Icc 1 9) (h : ∀ i, c i ∈ Set.Icc 0 (a i) ∧ a i ≤ Λ) (v : U.Countable) : ∃ N, 𝒲.IsModel g a c N ∧ Disjoint U N.sites := by
  obtain ⟨M, m, d⟩ := Form.exists_is (𝒲.over_base l) 0 v
  obtain ⟨X, -, _, h⟩ := 𝒲.exists_model m l h v
  exact ⟨_, h, d.union_right (by sites)⟩

theorem exists_based (g s) (l : g ∈ Set.Icc 1 9) (v : U.Countable) : ∃ F : Form 𝓛, Based F (𝒲.base g) ⟨1, s⟩ ∧ F.Valid ∧ Disjoint U F.sites := by
  obtain ⟨M, m, _⟩ := Form.exists_is (𝒲.over_base l) 0 v
  obtain ⟨X, x, _⟩ := Form.exists_is (𝓛 := 𝓛) .one s (v.union m.1.countable)
  exact ⟨M * X, ⟨M, X, m, x, by sites, rfl⟩, by valid, by sites⟩

structure Tamed (g : ℕ) (a : Bool → ℝ) (F : Form 𝓛) : Prop where
  valid : F.Valid
  pos : 0 < a true * a false * 𝒲.κ g
  fits : Heights.Fits S j (e / 2) (a true * a false * 𝒲.κ g) F.whole
  balanced {u : MainLog} {𝒦 : Kit _ _} : 𝒲.At u 𝒦 → (F.space u).toSample₂.BalancedAt 𝓛.Q.w θ₀ e (a true * a false * 𝒲.κ g)
  linked {u : MainLog} {𝒦 : Kit _ _} : 𝒲.At u 𝒦 → (∀ i, a i ≤ Λ) → 𝒦.Linked θ₀ e g (𝒲.κ g) a (F.space u)

variable {𝒲} in
theorem Tamed.exists_rel (h : 𝒲.Tamed g a F) (H) : ∃ R, F.HasRel R e (a true * a false * 𝒲.κ g) ∧
    (∀ {u 𝒦}, 𝒲.At u 𝒦 → (F.space u).Tight 𝓛.Q.w (𝓛.emb u R) θ₀ e (a true * a false * 𝒲.κ g)) ∧
      ((∀ i, 𝓛.HasSize i H F.whole) → 𝓛.BothSizesLeCost (18 * (a true * a false * 𝒲.κ g) / e * (H * F.rank)) R) :=
  let ⟨p, o, t, _⟩ := 𝒲.numbers
  (h.valid.exists_rel h.fits p o h.pos H).imp fun _ ⟨r, c⟩ => ⟨r, fun k => ⟨r.space h.valid _, h.balanced k, t, p.le, h.pos.le⟩, c⟩

theorem linked {D s ζ} (h : 𝒲.At u 𝒦) (k : Multiplies 𝓛 u θ₀ e ζ (a true * a false) (𝒲.base g, 𝒲.κ g) D (𝒲.O ^ 4) s (𝒲.pair a)) (l : g ∈ Set.Icc 1 9)
    (b : ∀ i, a i ∈ Set.Ioc 0 Λ) (z : 2 * 𝒦.η ≤ ζ * (a true * a false)) (m : M.Is (𝒲.base g) 0) (f : F.Is D s) (d : Disjoint M.sites F.sites) :
    𝒦.Linked θ₀ e g (𝒲.κ g) a ((M * F).space u) := by
  intro T t c r
  obtain ⟨X, x, _, n⟩ := 𝒲.exists_model m l (fun i => ⟨r i, (b i).2⟩) (t.union f.1.countable)
  obtain ⟨⟨_, _, _, _, _, _, _⟩, ⟨_, _⟩, _, _⟩ := And.intro (𝒲.fine h).numbers (And.intro (b true) (b false))
  obtain ⟨⟨_, _⟩, _, _⟩ := And.intro (n.deg true) (n.deg false)
  have _ := 𝒲.κ_pos l.2
  have _ : 0 < ζ := pos_of_mul_pos_left (by linarith [𝒦.η_pos]) (by positivity : 0 ≤ a true * a false)
  have i : ((M.basic 0 g * X).amb u).Is ((M * X).space u) := n.is.1.amb_is_space u
  obtain ⟨G, G', γ, γ', _, d, k⟩ := k T t m f x d (by sites) <| (𝒲.fine h).w ▸ i.balancedAt
    ⟨(n.splits h true).late, by simp only [Amb.tot, Form.amb_deg, Form.amb_count, n.count]; push_cast; linarith⟩ ⟨le_rfl, by linarith⟩
    (z.trans (by simp only [Amb.vol, Form.amb_deg]; gcongr; linarith)) (by positivity) (by rw [Form.amb_gen, n.gen]; exact n.vol h l.2)
  obtain ⟨Q, q, j⟩ := γ'.exists_isConst_ambient
  exact ⟨G, _, _, γ, ‹_›, i.mul j d, by rw [Amb.mul_gen, q.gen, Form.amb_gen, n.gen, Nat.max_zero], by rw [Amb.mul_count, q.count, Form.amb_count, n.count]; decide,
    fun i => ⟨by rw [Amb.mul_deg, q.deg, Form.amb_deg]; grind [n.deg i], (n.splits h i).mul (by amb) q.gen (j.2 ▸ d)⟩, k⟩

end Window
end Fixed
end RankTwoForms.Lift
