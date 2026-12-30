import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Products.SystemProducts
import Gln.GaussianModel.RankTwo.Heights.Frames.GeneralSections
import Gln.GaussianModel.RankTwo.Lift.BoundedDegreeSystems.Properties.ConstantFactor

noncomputable section
namespace RankTwoForms.Lift.Join
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Points Heights Set Real

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝓛 : Legs S j)

theorem exists_plain (u s) {T : Set Site} (c : T.Countable) :
    ∃ W : Space 𝓛.K 𝓛.Q.P, W.Valid ∧ Disjoint T W.sites ∧ W.source = ⊤ ∧ W.toSample₂ = 𝓛.plain u s := by
  have key : (𝓛.plain u s).size = 1 ∧ ∀ z, (𝓛.plain u s).rank z = 2⁻¹ ^ s.card := by
    induction s using Multiset.induction with
    | empty => simp [Huge.plain, Sample.plain]
    | cons m s h =>
      have e : 𝓛.plain u (m ::ₘ s) = sampledSystem₂ ⊤ (fun z : 𝓛.Q.P => 𝓛.Q.value z (m * ratio u)) * 𝓛.plain u s := by simp [Huge.plain, Sample.plain, Sample.member]
      have : HasLim fun z : 𝓛.Q.P => 𝓛.Q.value z (m * ratio u) := .of_on S.countable fun _ => 𝓛.Q.on_value ..
      simp [e, h, exc, Sample.rk_value, pow_succ']; norm_num
  obtain ⟨W, v, d, -, e⟩ := Space.exists_off key.2 (by positivity) c
  have := v.hasLim
  exact ⟨W, v, d, eq_of_le_of_rk_le le_top (by simpa [← e, Space.toSample₂] using key.1.ge), e⟩

namespace ProductParameters
variable (p : ProductParameters) (O : ℕ → Sys (Fun E) × ℝ) (u : MainLog) (U : Set Lattices.Lat)

open Classical in
abbrev data : Kit.Data 𝓛.K 𝓛.Q.P :=
  let unit g := (O (min g 9)).2 / u.1.exp
  { w := 𝓛.Q.w, γ := 𝓛.γ, side z := 𝓛.Q.plane z ∈ U, H := p.H, η := p.η, unit, Basic := IsBasic 𝓛 p.ℓ p.r p.m p.n O u
    rel N := (𝓛.Q.w + 𝓛.γ).minimiser (4 * p.m ^ 2 * unit N.gen) (span N.source) N.kernel
    jet N θ := 𝓛.γ.lenMinimiser (4 * p.m ^ 2 * unit N.gen) N.source (vanish N.source N.kernel fun _ => θ) }

theorem isBoundedDegreeFamily_data : IsBoundedDegreeFamily 𝓛 p.H p.η p.ℓ p.r p.m p.n O u U (p.data 𝓛 O u U) := ⟨rfl, rfl, by simp, rfl, rfl, fun l => by simp [l], rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem errors : p.H ≤ p.m ∧ p.m ≤ p.ξ⁻¹ ∧ p.ξ ≤ p.ℓ * p.ℓ * ((p.m : ℝ) ^ 9)⁻¹ ∧ p.ξ ≤ ((p.m : ℝ) ^ 9)⁻¹ ∧ p.ξ ≤ p.ℓ := by
  have m := p.m_pos; have l := p.pos
  have o : (1 : ℝ) ≤ p.m := by linarith [p.le_mul 0]
  have i : (p.m : ℝ)⁻¹ ≤ p.ℓ := by field_simp; linarith [p.le_mul 1]
  have k := le_self_pow₀ o (n := 30) (by simp)
  refine ⟨le_of_mul_le_mul_right (by linarith [p.tiny.1, p.le_mul 1]) l, by rwa [inv_inv], ?_, inv_pow_le_inv_pow_of_le o (by simp), (inv_anti₀ m k).trans i⟩
  calc _ ≤ ((p.m : ℝ) ^ 11)⁻¹ := inv_pow_le_inv_pow_of_le o (by simp)
    _ = (p.m : ℝ)⁻¹ * (p.m : ℝ)⁻¹ * ((p.m : ℝ) ^ 9)⁻¹ := by ring
    _ ≤ _ := by gcongr

theorem le_slack : 99 * p.ℓ ≤ (p.η / (99 * p.H ^ 4)) ^ 3 := by nlinarith [p.small, p.two_le, p.pos]

variable {𝓛 p O u U} {G : Amb 𝓛.K 𝓛.Q.P} {X : Space 𝓛.K 𝓛.Q.P} {D : Sys (Fun E)} {T : Set Site}

theorem data_sets_subset_image_preimage_plane (s : U ∈ p.𝒰 ∧ Uᶜ ∈ p.𝒰) : (p.data 𝓛 O u U).sideFibres ⊆ preimage 𝓛.Q.plane '' p.𝒰 := by
  rintro _ ⟨_ | _, rfl⟩; exacts [⟨_, s.2, by ext; simp⟩, ⟨_, s.1, by ext; simp⟩]

theorem Fine.counts {κ a ε 𝒱} (f : p.Fine 𝓛 u κ a D) (v : X.Valid) (r : 𝓛.Reduces u D X.toSample₂) {d g c} (e : G = { X.amb with deg := d, gen := g, count := c })
    (s : 𝒱 ⊆ preimage 𝓛.Q.plane '' p.𝒰) (k : 0 < κ) (l : p.ξ ≤ ε) :
    G.Counts 𝓛.Q.w 𝓛.γ 𝒱 (κ / u.1.exp) (stretch u true * a true) (stretch u false * a false) p.m ε := by
  obtain ⟨m, R, -, x⟩ := f X v r
  have c := Amb.Counts.mono ⟨m.hulls X v rfl, R, by simpa using x.1, x.2⟩ v.amb (by positivity) p.errors.2.1 l s
  rw [e, show stretch u true = 1 from rfl, one_mul]; exact ⟨⟨c.lower, c.upper⟩, c.generic⟩

theorem exists_space (u) (d : ∃ a, Degrees S j a D) (c : T.Countable) : ∃ X : Space 𝓛.K 𝓛.Q.P, X.Valid ∧ Disjoint T X.sites ∧ 𝓛.Reduces u D X.toSample₂ :=
  d.elim fun _ d => (𝓛.exists_holds u d.over c).imp fun _ h => ⟨h.1.valid, h.2⟩

theorem degrees_mul (d : ∃ a, Degrees S j a D) (s) : ∃ a, Degrees S j a (D * Heights.prod S j s) := d.elim fun _ d => ⟨_, d.mul (.prod s)⟩

namespace Good
variable (h : p.Good 𝓛 O u)
include h

theorem one_le_unit {g} (l : g ≤ 9) : 1 ≤ (O g).2 / u.1.exp := by
  have m : 1 < p.m ^ 2 := by rify; nlinarith [p.le_mul 0]
  obtain ⟨X, v, -, r⟩ := exists_space (𝓛 := 𝓛) u (degrees_mul (h.late l).2 (grid p.τ p.r p.n 1)) countable_empty
  obtain ⟨R, -, x, y⟩ := (h.fine (g := g) 0 1 none l (fun _ => one_pos.trans m) (fun _ => ⟨le_rfl, m⟩) X v (by simpa using r)).2
  have t : X.rank ≤ exc X.source R + 𝓛.Q.w.share X.kernel R := by
    simpa [Weight.share, v.rank_eq, Weight.IsMean.mass_eq] using 𝓛.Q.w.mono fun z => excess_triangle₄ X.source R (X.kernel z)
  have k : 0 < (O g).2 / u.1.exp * X.rank := mul_pos (div_pos (h.late l).1 (exp_pos u.1)) v.rank_pos
  have : u.1.exp * p.τ ≤ p.ℓ := (h.across_mem false).2
  have : p.τ * (u.1.exp * p.τ) + p.ξ ≤ 1 / 2 := by
    linarith [p.errors.2.2.2.2, p.tiny.2, p.τ_mem.2, p.pow_le 2 0, mul_le_of_le_one_right p.τ_mem.1.le (by linarith [p.tiny.2] : u.1.exp * p.τ ≤ 1)]
  simp only [Pi.one_apply, Nat.cast_one, one_mul, reduceCtorEq, ite_false, add_zero] at x
  exact le_of_mul_le_mul_right (by
    linarith [mul_le_mul_of_nonneg_right this k.le, 𝓛.γ.share_nonneg X.kernel R,
      mul_le_mul_of_nonneg_right (by linarith [p.errors.2.2.2.2, p.tiny.2] : p.ξ ≤ 1 / 2) v.rank_pos.le]) v.rank_pos

theorem data_basic_properties (U) : (p.data 𝓛 O u U).Stock where
  one_le := one_le_two.trans p.two_le
  η_pos := p.η_mem.1
  one_le_unit _ := h.one_le_unit (min_le_right ..)
  valid := by
    rintro _ (⟨v, -, -⟩ | ⟨v, -, l, -⟩)
    exacts [{ v.amb with }, { v.amb with deg_nonneg := (Pi.single_nonneg (α := fun _ : Bool => ℝ)).2 l }]
  count f := (h.made_basic f).2.1
  thin := by rintro _ (_ | @⟨_, _ | _⟩) <;> simp [Amb.vol]
  base := by rintro _ (_ | _) <;> simp [Amb.tot]
  exists_rod i _ _ a c := by
    obtain ⟨k, e⟩ := h.exists_length i a.1
    obtain ⟨X, v, d, r⟩ := exists_space (𝓛 := 𝓛) u (degrees_mul (h.late (Nat.zero_le _)).2 (rod p.τ p.r p.n i (k * p.m + 1))) c
    exact ⟨_, .rod v r a.1 e, d, by simp⟩
  exists_base g c :=
    let ⟨_, v, d, r⟩ := exists_space (𝓛 := 𝓛) u (degrees_mul (h.late g.2).2 (rod p.τ p.r p.n true 1)) c; ⟨_, .base v r g, d, rfl⟩

theorem hasCut {W : Space 𝓛.K 𝓛.Q.P} {i} (f : IsBasic 𝓛 p.ℓ p.r p.m p.n O u G) (l : G.deg i ∈ Ioc 0 p.H) (w : W.Valid) (top : W.source = ⊤)
    (e : W.toSample₂ = 𝓛.plain u (p.V i)) (d : Disjoint G.sites W.sites) :
    G.HasCut W.amb 𝓛.Q.w 𝓛.γ (G.deg i / (stretch u i * p.A)) p.H ((p.η / (99 * p.H ^ 4)) ^ 3) := by
  obtain _ | @⟨X, i', k, a, v, r, -, lo, hi⟩ := f
  · simp at l
  obtain rfl : i = i' := by by_contra n; simp [n] at l
  simp only [factor_deg, Pi.single_eq_same] at l ⊢
  have ℓ := p.pos; have s := stretch_pos u i; have m := p.m_pos; have ⟨_, _⟩ := p.tiny; have ⟨_, _⟩ := l; have H : 0 ≤ p.H := by linarith
  have tiny : p.ℓ ^ 7 * (p.H + 1) ≤ p.ℓ := by nlinarith [p.pow_le 7 2]
  change X.amb.HasCut ..
  intro T c
  obtain ⟨U, J, g, n, -, dU, sp, off, le, o, sh, ⟨wide, -⟩, gen⟩ := h.cuts i (k := k) (Nat.pos_of_ne_zero (by rintro rfl; simp at lo; linarith))
    (by linarith [h.generic_le i (x := k * p.ℓ ^ 2) (by positivity) (by linarith)]) X W v w r (e ▸ 𝓛.reduces_plain u _) d T c
  have xw := v.mul w d
  have small (z) (m : z ∈ 𝓛.means) : (X * W).amb.share z p.H ((X * W).amb.source ⊓ sub J) ≤ (p.η / (99 * p.H ^ 4)) ^ 3 :=
    (xw.amb.share_inf_sub z J H).trans ((mul_le_mul_of_nonneg_left ((div_le_iff₀ xw.rank_pos).2 (sh z m)) H).trans (by linarith [p.le_slack, pow_pos ℓ 7]))
  rw [← Space.ambient_mul_of_disjoint v w d]
  refine ⟨U, (X * W).amb.source ⊓ sub J, g, n, (div_le_iff₀ (by positivity)).2 ?_, dU, sp, off, inf_le_left,
    Class.inf _ (Lies.mono xw.amb.lies (union_subset_union_left _ subset_union_left)) (lies_sub.2 o), small _ (by simp), small _ (by simp), ?_⟩
  · have ⟨_, _⟩ := h.across_mem i
    rw [Space.amb_rank]
    linarith [mul_le_mul_of_nonneg_left wide s.le, mul_le_mul_of_nonneg_left (by linarith : stretch u i * (k * p.ℓ ^ 2 + p.τ) ≤ p.H + 1) (pow_pos ℓ 7).le]
  have i : lat (cut g J (.range n) X.source) ≤ cut g ((X * W).amb.source ⊓ sub J) (.range n) X.amb.source := by
    have e : lat J ≤ (X * W).amb.source ⊓ sub J := le_inf (lat_mono (by simpa [top])) inf_le_left
    exact le_cut_iff.2 ⟨lat_mono cut_le, fun k m => le_trans (by rw [move_lat]; exact lat_mono (cut_le_act m)) ((move (g k)).mono e)⟩
  have := Amb.deficit_mono (s := p.H) (t := p.ℓ⁻¹) 𝓛.Q.w (by field_simp; linarith) i v.amb cut_le
  rw [Amb.deficit_eq, Amb.deficit_eq, Space.share_amb_eq_share_const _ _ p.ℓ⁻¹] at this
  linarith [p.le_slack, p.pow_le 6 1, (by field_simp : p.ℓ ^ 7 * p.ℓ⁻¹ = p.ℓ ^ 6)]

variable (sep : U ∈ p.𝒰 ∧ Uᶜ ∈ p.𝒰)
include sep

theorem data_boundedDegreeHypotheses : (p.data 𝓛 O u U).BoundedDegreeHypotheses ((99 * p.H ^ 4 / p.η) ^ 3) p.m ((p.m : ℝ) ^ 9)⁻¹ := by
  have st := h.data_basic_properties U; have kit := p.isBoundedDegreeFamily_data 𝓛 O u U; have pg := data_sets_subset_image_preimage_plane (𝓛 := 𝓛) (O := O) (u := u) sep
  have ℓ := p.pos; have m := p.m_pos; have ⟨η0, η1⟩ := p.η_mem; have o : 1 ≤ p.H := st.one_le; have ⟨e₁, e₂, e₃, e₄, e₅⟩ := p.errors
  have big : (99 * p.H ^ 4 / p.η) ^ 3 ≤ p.m * p.ℓ ^ 3 := le_of_mul_le_mul_right (by
    calc _ ≤ (99 * p.H ^ 4 / p.η) ^ 3 * (p.η / (99 * p.H ^ 4)) ^ 3 := by gcongr; linarith [p.le_slack]
      _ = 1 := by field_simp
      _ ≤ _ := by linarith [p.large]) ℓ
  have pure {N} (n : (p.data 𝓛 O u U).Pure N) := have v := n.prod.valid_of fun _ => st.valid
    have s := n.late.choose_spec.choose_spec
    h.exists_fine s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2 (fun i => (v.deg_le_tot i).trans (N.tot_le_size.trans n.size))
      ((le_add_of_nonneg_left v.tot_nonneg).trans n.size)
  have near {x y : ℝ} (k : x - y ∈ Icc 0 (10 * p.H * p.ℓ)) : x ∈ Icc y (y + (p.η / (99 * p.H ^ 4)) ^ 3) := by
    constructor <;> linarith [k.1, k.2, p.small]
  refine { st, kit.canonical with
    η_le := η1, le_A := le_rfl, le_M := by nlinarith only [big, m, p.pow_le 3 0], ε_pos := by positivity, ε_le := mul_inv_le_one
    old := fun {N} n => ?_, counted := fun {N} n => ?_, share_le := fun {N i t Y} n q l => ?_, exists_knife := fun i T c => ?_
    exists_square := fun {θ T} t c => ?_ }
  · obtain ⟨X, a, c, x, -⟩ := h.made_prod n (g := 10) (Nat.lt_add_one_of_le (n.gen_le fun _ f => (h.made_basic f).1))
    obtain ⟨_, d⟩ := degrees_mul (Finset.prod_induction (s := .univ) (fun k : Fin 10 => (O k).1 ^ c k) (∃ a, Degrees S j a ·)
      (fun _ _ ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.mul b⟩) ⟨_, .one⟩ fun k _ => (h.late k.is_le).2.elim fun _ d => ⟨_, d.pow _⟩) (grid p.τ p.r p.n a)
    rw [x.eq]; simpa using Huge.Holds.old ⟨x.valid, x.reduces.isLattice⟩ d.over Huge.w_mem le_rfl
  · obtain ⟨g, X, D, a, v, e, r, k, f⟩ := pure n
    exact ⟨_, fun i => near (k i), by simpa [g] using (f none).counts v (by simpa) e pg (h.late g).1 e₄⟩
  · obtain ⟨g, X, D, a, v, e, r, k, f⟩ := pure n
    have x : N.Maximum 𝓛.Q.w 𝓛.γ (preimage 𝓛.Q.plane '' p.𝒰) p.ξ⁻¹ p.ξ := by rw [e]; exact (f none X v (by simpa)).1.maximum X v rfl
    have v := n.prod.valid_of fun _ => st.valid
    refine le_trans (Amb.share_mono _ ((half_le_self (mul_nonneg (Weight.mass_nonneg _) q.1)).trans (by simp [Kit.Data.page])) le_rfl v l)
      ((x _ (pg ⟨i, rfl⟩) t ⟨q.1, q.2.trans (e₁.trans e₂)⟩ Y l).trans (add_le_add (le_mul_of_one_le_left (N.share_nonneg _ _ _ v l) o) ?_))
    have := div_le_self η0.le (by linarith [one_le_pow₀ (n := 4) o] : 1 ≤ 99 * p.H ^ 4)
    linarith [p.le_slack, pow_le_of_le_one (by positivity) (this.trans η1) three_ne_zero]
  · obtain ⟨W, w, d, top, eW⟩ := exists_plain 𝓛 u (p.V i) c
    have s := stretch_pos u i
    refine ⟨stretch u i * p.A, { W.amb with deg := fun k => stretch u k * if some i = some k then p.A else 0 }, big.trans ?_,
      by nlinarith only [(h.step_mem i).2, p.tiny.2, m], { w.amb with deg_nonneg k := by dsimp only; have := stretch_pos u k; positivity }, d,
      by simp [top, lat], rfl, by simp, by simp, fun f l k => h.hasCut f l w top eW (d.mono_left k), fun {N} n l => ?_, fun {N} q n l => ?_⟩
    · linarith [mul_le_mul_of_nonneg_right (by nlinarith [(h.stretch_mem i).1] : p.ℓ ≤ stretch u i) (by positivity : 0 ≤ p.m * p.ℓ ^ 2)]
    all_goals
      obtain ⟨g, X, D, a, v, e, r, k, f⟩ := pure n
      have dj : Disjoint X.sites W.sites := by rw [e] at l; exact d.mono_left l
    · refine ⟨fun k => stretch u k * (a k + if some i = some k then p.A else 0), fun x => near (by convert k x using 1; simp only [Amb.mul_deg]; ring), ?_⟩
      rw [Amb.mul_gen, max_eq_left (by exact Nat.zero_le _), kit.unit g]
      exact (f (some i)).counts (v.mul w dj) (by rw [Space.toSample_mul v w dj, eW]; exact r.mul (𝓛.reduces_plain u _))
        (d := fun k => N.deg k + stretch u k * if some i = some k then p.A else 0) (g := max N.gen 0) (c := N.count + 0)
        (by rw [Space.ambient_mul_of_disjoint v w dj, e]; rfl) pg (h.late g).1 e₄
    · refine ⟨_, fun i => near (k i), ?_⟩
      subst q; rw [kit.unit g, show stretch u true = 1 from rfl, one_mul, one_mul]
      have := ((f none X v (by simpa)).1.matched X W v w dj rfl eW).mono e₂ e₄
      simp only [reduceCtorEq, ite_false, add_zero] at this
      rw [e]; exact this
  · choose k e using fun i => h.exists_length i t.1.le
    have late := h.late (Nat.zero_le _)
    obtain ⟨B, b, d₁, r₁⟩ := exists_space (𝓛 := 𝓛) u late.2 c
    obtain ⟨W, w, d₂, r₂⟩ := exists_space (𝓛 := 𝓛) u late.2 (c.union b.countable)
    have c := (c.union b.countable).union w.countable
    obtain ⟨X, x, d₃, r₃⟩ := exists_space (𝓛 := 𝓛) u ⟨_, .prod (rod p.τ p.r p.n true (k true * p.m + 1))⟩ c
    obtain ⟨Y, y, d₄, r₄⟩ := exists_space (𝓛 := 𝓛) u ⟨_, .prod (rod p.τ p.r p.n false (k false * p.m + 1))⟩ (c.union x.countable)
    simp only [disjoint_union_left] at d₂ d₃ d₄
    have bx := b.mul x d₃.1.2; have wy := w.mul y d₄.1.2
    have r₅ := Space.toSample_mul b x d₃.1.2 ▸ r₁.mul r₃
    have j₁ : Disjoint (B * X).sites Y.sites := by simp [d₄]
    have j₂ : Disjoint (B * X * Y).sites W.sites := by simp [d₂, d₃.2.symm, d₄.1.2.symm]
    have j₃ : Disjoint (B * X).sites (W * Y).sites := by simp [d₂, d₃.2.symm, d₄]
    have v := bx.mul y j₁
    have mem (i) : stretch u i * ((k i * p.m + 2 : ℕ) * p.τ) - θ ∈ Icc p.ℓ 1 := by
      have ⟨_, _⟩ := h.across_mem i; have ⟨_, _⟩ := e i
      rw [show (k i * p.m + 2 : ℕ) * p.τ = k i * p.ℓ ^ 2 + 2 * p.τ by push_cast [τ]; field_simp]; constructor <;> linarith [p.tiny.2]
    refine ⟨{ (B * X * Y).amb with deg := fun _ => θ, count := 2 }, W.amb, fun i => stretch u i * ((k i * p.m + 2 : ℕ) * p.τ),
      { v.amb with deg_nonneg _ := t.1.le }, w.amb, j₂, ?_, by simp [d₁, d₂, d₃, d₄], rfl, by simp,
      fun i => ⟨add_zero θ, by linarith [(mem i).1], by linarith [(mem i).2]⟩, ?_⟩
    · convert Amb.Prod.mul (.of (IsBasic.rod (𝓛 := 𝓛) bx r₅ t.1.le (e true)))
        (.of (IsBasic.rod wy (Space.toSample_mul w y d₄.1.2 ▸ r₂.mul r₄) t.1.le (e false))) j₃ using 1
      have q : (B * X * Y).amb * W.amb = (B * X).amb * (W * Y).amb := by rw [← Space.ambient_mul_of_disjoint v w j₂, ← Space.ambient_mul_of_disjoint bx wy j₃, mul_assoc, mul_comm Y]
      exact Amb.ext congr(($q).sites) congr(($q).source) congr(($q).kernel) congr(($q).rank) (by ext (_ | _) <;> simp) rfl rfl
    have f := h.fine (g := 0) 0 (fun i => k i * p.m + 2) none (by simp) nofun fun i => ⟨by simp, h.lt_sq i (by linarith [(mem i).2, t.2])⟩
    simp only [reduceCtorEq, ite_false, add_zero] at f
    refine f.counts v ?_ rfl pg late.1 (e₃.trans (mul_le_mul_of_nonneg_right (mul_le_mul (mem _).1 (mem _).1 ℓ.le (ℓ.le.trans (mem _).1)) (by positivity)))
    have := r₅.mul r₄
    rw [← Space.toSample_mul bx y j₁, mul_assoc, ← prod_add, oneDirectional_eq, oneDirectional_eq, ← grid_add] at this
    simpa [grid, add_assoc, add_comm 1] using this

end Good
end ProductParameters
end RankTwoForms.Lift.Join
