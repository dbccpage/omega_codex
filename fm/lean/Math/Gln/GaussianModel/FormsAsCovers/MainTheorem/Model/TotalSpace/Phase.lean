import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.FibreSquare.GoodPlaces
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Phase.Main

noncomputable section
namespace FormsAsCovers.Summit.Total
open Grand Grand.Limit.Build Grand.Place FormsAsCovers.Graph Filter Topology NumberField GaussianTensorProducts.Product.Transfer FormsAsCovers.Period FormsAsCovers.Summit.Square
open Grand.Limit hiding Tame
open FormsAsCovers.Graph.Measure (orders)
open FormsAsCovers.Tube (view)
open GaussianTensorProducts.Product.Equation (Tends)
open FormsAsCovers.Boundary.Leaf (IsWeak isWeak_iff isWeak_smul isComplex_view)
open Infinity.Phase (inPhasePairs InPhase)
open Infinity.Patch (Complexify)

variable {n : ℕ}

section
open FormsAsCovers.Infinity FormsAsCovers.Infinity.Patch

theorem isWeak_mono {c : Chain n} {ε κ} (w : IsWeak c ε) (pos : 0 ≤ ε) (l : ε ≤ κ) : IsWeak c κ := w.imp fun b => .imp_right fun w s ξ e =>
  (w s ξ e).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos l 2) (b.q'_nonneg.dotProduct_mulVec_nonneg ξ))

def HasLabel {k : ℕ} (K : Complexify n k) (c : Chain n) (w : ℂ) : Prop := w ≠ 0 ∧ ∃ (b : BlurredBall n n) (y : _), c.IsSmoothedChain b ∧ Represents K b.toBallForms y ∧ detAt y = w

theorem exists_hasLabel {k : ℕ} {K : Complexify n k} {c : Chain n} {ε} (h : IsComplex K c) (w : IsWeak c ε) : ∃ z, HasLabel K c z :=
  let ⟨b, y, hb, r⟩ := h.exists_point w.choose_spec.1; ⟨_, Phase.detAt_ne_zero w hb r, b, y, hb, r, rfl⟩

theorem exists_continuous [NeZero n] {k : ℕ} [NeZero k] (K : Complexify n k) {η : ℝ} (pos : 0 < η) : ∃ δ > 0, ∀ {P : Type} [Divisors P] {l s x} {c : P → Chain n} {b},
    Tends l s x → HasUnits c → (∀ p, IsComplex K (c p)) → InPatch (c x) δ b →
      ∃ f : P → ℂ, Tendsto f l (𝓝 (f x)) ∧ ∀ᶠ p in l ⊔ pure x, IsWeak (c p) η ∧ HasLabel K (c p) (f p) := by
  obtain ⟨ρ, L, M, pol⟩ := exists_polarises k 2
  obtain ⟨C, pC, comp⟩ := exists_comparable K
  obtain ⟨⟨ε₀, p₀, leaf⟩, r₀, pr₀, weak⟩ := And.intro (exists_leaf K) (Phase.exists_offset k pos)
  obtain ⟨ε, pε, l₀, good, small⟩ := ((eventually_le_nhds p₀).and (((continuous_const_mul C).tendsto' 0 0 (by simp)).eventually
    ((eventually_leafPatch k pol.pos).and (eventually_le_nhds pr₀)))).exists_gt
  obtain ⟨δ, q, A, tent⟩ := exists_tent' n pε
  refine ⟨min ε (min δ (Real.exp (-A - 1))), by positivity, fun {P _ l s x c b} t hc complex h => ?_⟩
  have hy := fin_single_mem b
  obtain ⟨_, _, tent⟩ := tent hc
  obtain ⟨D, H, dom, -, -, low, high⟩ := tent (M + 1) _ hy
  have part (ℓ : ℂ →L[ℝ] ℝ) : ∃ u, IsDivisor u ∧ ∀ p, ∀ y ∈ leafPatch k 2 ρ, OnLeaf K (c p) (M + 1) (fun i => b.fin (Pi.single i 1)) y → u p = (c p).z * ℓ (detAt y) := by
    obtain ⟨_, -, d⟩ := pol.smooth (fun y => ℓ (Matrix.of y.1).det) (ℓ.contDiff.comp (by simp only [Matrix.det_apply', Matrix.of_apply]; fun_prop))
    obtain ⟨u, cu, eu⟩ := hc.leafConvex hy K (d _ M.le_succ).1
    obtain ⟨v, cv, ev⟩ := hc.leafConvex hy K (d _ M.le_succ).2
    exact ⟨_, (cu.isDivisor.sub cv.isDivisor).const_mul 2⁻¹, fun p y m on => by rw [eu p y m on, ev p y m on]; simp only [Infinity.coords, detAt]; ring⟩
  choose u div eq using part
  have cells : HasCells b (M + 1) fun i => b.fin (Pi.single i 1) := fun _ => by simp
  have key {p b'} (m : InPatch (c p) ε b') (cells : HasCells b' (M + 1) fun i => b.fin (Pi.single i 1)) : (c p).mirror.z ≤ 5 / 4 * (c p).z ∧ IsWeak (c p) η ∧
      HasLabel K (c p) ((u Complex.reCLM p / (c p).z : ℝ) + (u Complex.imCLM p / (c p).z : ℝ) * .I) := by
    obtain ⟨y, r⟩ := leaf (complex p) (m.mono l₀)
    obtain ⟨mem, l⟩ := good y ((comp r).2.1 _ m) (r.tame m.1)
    have := m.1.z_pos
    have ne : detAt y ≠ 0 := norm_pos_iff.1 (by linarith)
    simp only [eq _ p y mem ⟨_, m.1, r, cells⟩, mul_div_cancel_left₀ _ this.ne', Complex.reCLM_apply, Complex.imCLM_apply, Complex.re_add_im]
    refine ⟨?_, (isWeak_iff r m.1).2 (weak y (((comp r).2.1 _ m).trans small)), ne, _, y, m.1, r, rfl⟩
    grw [r.mirror_z m.1 ne, ← l, ← sq_nonneg ‖yAt _‖, div_le_iff₀ (by positivity)]; linarith
  have z := h.1.z_pos
  have here := key (h.mono (min_le_left ..)) cells
  have lim (ℓ) := (tendsto_div t (div ℓ) (isDivisor_z hc) z.ne').ofReal
  refine ⟨_, (lim Complex.reCLM).add ((lim Complex.imCLM).mul_const _), ?_, here.2⟩
  filter_upwards [t.eventually_pos (isDivisor_z hc) z, t.eventually_pos (((isDivisor_z hc).const_mul (3 / 2)).sub (isDivisor_z' hc)) (by linarith [here.1]),
    t.eventually_pos ⟨H, dom⟩ (by nlinarith [low x b (h.mono (by simp)) cells, (Real.log_le_iff_le_exp (y := -A - 1) (rho_pos h.1)).2 (h.small.trans (by simp))])] with p a e d
  obtain ⟨_, m, cells, -⟩ := high p a (sub_pos.1 e).le d.le
  exact (key m cells).2

theorem exists_detGL [HasField n] {g} (m : g ∈ linearGL (base n)) : ∃ A, Powers.Joint.detGL n A = g := by
  obtain ⟨B, rfl⟩ := exists_restrictScalarsGL_eq m
  have : NeZero (frank n) := ⟨(fieldRank_pos n).ne'⟩
  obtain ⟨A, e⟩ := Matrix.GeneralLinearGroup.det_surjective (n := Fin (frank n)) B.det
  refine ⟨A, (Powers.Joint.detGL_eq A).trans (congrArg _ ((congrArg (Matrix.GeneralLinearGroup.scalar (Fin (frank (base n)))) e).trans ?_))⟩
  ext a b; rw [Unique.eq_default a, Unique.eq_default b]; simp

variable [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2)
include hi two

theorem exists_translate {k : ℕ} [NeZero k] {K : Complexify n k} (rot : K.rot = GraphBandOrders.acting n i) {η : ℝ} (pos : 0 < η) : ∃ ε > 0, ∀ {P : Type} [Divisors P] {l s x}
    {c : P → Chain n}, Tends l s x → IsChains c → (∀ p, (c p).IsPlanar) → IsWeak (c x) ε → ∃ g ∈ linearGL n, ∃ f : P → ℂ, Tendsto f l (𝓝 (f x)) ∧
      ∀ᶠ p in l ⊔ pure x, IsWeak (c p) η ∧ IsComplex K (view (g • c p) 1) ∧ HasLabel K (view (g • c p) 1) (f p) := by
  obtain ⟨δ, pδ, near⟩ := exists_continuous K pos
  refine (Boundary.Leaf.exists_frames K pδ).imp fun ε => .imp_right fun frames P _ l s x c t h planar w => ?_
  obtain ⟨u, comm, patch⟩ := frames _ (isComplex_view hi rot (h.fixed x) (planar x) (one_mem _)) (w.smul _)
  obtain ⟨b, patch⟩ := patch.self_of_nhds
  have m := Boundary.Leaf.reframe_mem hi two (rot ▸ comm)
  have complex (p) : IsComplex K (view (Tube.reframe u • c p) 1) := isComplex_view hi rot ((h.fixed p).smul m) (Pole.isPlanar_smul (planar p) _) (one_mem _)
  obtain ⟨f, lim, spec⟩ := near (b := b) t (.moved (.moved ⟨h.unit, h.bound⟩ _) _) complex (by simpa [view, Tube.reframe, mul_smul] using patch)
  exact ⟨_, m, f, lim, spec.mono fun p k => ⟨isWeak_smul.1 (isWeak_smul.1 k.1), complex p, k.2⟩⟩

theorem exists_inPhase {K : Complexify n (frank n)} {K' : Complexify (base n) 1} (rot : K.rot = GraphBandOrders.acting n i) (rot' : K'.rot = GraphBandOrders.acting (base n) i) {η : ℝ}
    (pos : 0 < η) : ∃ ε > 0, ∀ {P : Type} [Divisors P] {l : Filter P} [l.NeBot] {s x δ₀} {pr : P → Pair n}, Tends l s x → IsChains (pr · |>.chain) → IsChains (pr · |>.det) →
      (∀ p, (pr p).chain.IsPlanar) → (∀ᶠ p in l, pr p ∈ inPhasePairs K K' η δ₀) → IsWeak (pr x).chain ε → IsWeak (pr x).det ε → InPhase K K' δ₀ (pr x) := by
  have : NeZero (frank n) := ⟨(fieldRank_pos n).ne'⟩
  obtain ⟨⟨ε, a, first⟩, ε', b, second⟩ := And.intro (exists_translate hi two rot pos) (exists_translate (n := base n) hi two rot' pos)
  refine ⟨_, lt_min a b, fun {P _ l _ s x δ₀ pr} t h k planar mem w w' => ?_⟩
  have flat (c : Chain (base n)) : c.IsPlanar := ⟨fun _ b _ => b.q.rank_le_width.trans (b.rank_le.trans two.le), fun _ _ => (Matrix.rank_le_width _).trans two.le⟩
  obtain ⟨g, m, f, lim, spec⟩ := first t h planar (isWeak_mono w (lt_min a b).le (min_le_left ..))
  obtain ⟨g', m', f', lim', spec'⟩ := second t k (fun _ => flat _) (isWeak_mono w' (lt_min a b).le (min_le_right ..))
  obtain ⟨⟨g, rfl⟩, g', rfl⟩ := And.intro (exists_restrictScalarsGL_eq m) (exists_detGL m')
  obtain ⟨ψ, place⟩ := Phase.exists_isPlace hi
  have complex (p) := isComplex_view hi rot (pr p).fixed (planar p) (one_mem _)
  have complex' (p) := isComplex_view (n := base n) hi rot' (pr p).det_fixed (flat _) (one_mem _)
  have factor (a : GaussianFoundations.Ideles.Idele (Fld n)) : ∃ χ : ℂ, ∀ {z z'}, (∃ u ∈ (GaussianFoundations.Ideles.integral (Fld n)).toSubmonoid.units,
      a / u ∈ (algebraMap (Fld n) (GaussianFoundations.Ideles.Adele (Fld n))).range.toSubmonoid.units ∧ z' = ψ u * z) → z ^ 4 = χ * z' ^ 4 := by
    by_cases e : ∃ u ∈ (GaussianFoundations.Ideles.integral (Fld n)).toSubmonoid.units, a / u ∈ (algebraMap (Fld n) (GaussianFoundations.Ideles.Adele (Fld n))).range.toSubmonoid.units
    swap
    · exact ⟨0, fun ⟨u, p, q, _⟩ => (e ⟨u, p, q⟩).elim⟩
    obtain ⟨v, p, q⟩ := e
    refine ⟨ψ ↑v⁻¹ ^ 4, fun ⟨u, r, s, e⟩ => ?_⟩
    have := congrArg (ψ ·.1) (Phase.pow_four_eq hi two (u := u / v) (div_div_div_cancel_left v u a ▸ div_mem q s).1 (div_mem r p).1 (div_mem r p).2)
    simp only [div_eq_mul_inv, Units.val_pow_eq_pow_val, Units.val_mul, map_pow, map_mul, Units.val_one, map_one] at this
    rw [e, mul_pow, ← mul_assoc, ← mul_pow, mul_comm (ψ _), this, one_mul]
  obtain ⟨⟨χ, c⟩, χ', c'⟩ := And.intro (factor g.det) (factor g'.det)
  have one {p z z'} (o : IsComplex K (view (resGL n g • (pr p).chain) 1) ∧ HasLabel K (view (resGL n g • (pr p).chain) 1) z') :
      HasLabel K (view (pr p).chain 1) z → z ^ 4 = χ * z' ^ 4 := by
    rw [Phase.view_resGL] at o
    obtain ⟨o, ne', _, _, hb', r', rfl⟩ := o
    rintro ⟨ne, _, _, hb, r, rfl⟩
    exact c (Phase.exists_factor hi two place rot (complex p) o hb hb' r r' ne ne')
  have other {p z z'} (o : IsComplex K' (view (Powers.Joint.detGL n g' • (pr p).det) 1) ∧ HasLabel K' (view (Powers.Joint.detGL n g' • (pr p).det) 1) z') :
      HasLabel K' (view (pr p).det 1) z → z ^ 4 = χ' * z' ^ 4 := by
    obtain ⟨o, ne', _, _, hb', r', rfl⟩ := o
    rintro ⟨ne, _, _, hb, r, rfl⟩
    exact c' (Phase.exists_factor_base hi two rot' place g' (complex' p) o hb hb' r r' ne ne')
  intro b b' y q hb r hb' r'
  have entry (q : Point 1) : q.1 0 0 = detAt q := by simp [detAt]
  rw [entry, one spec.2.2 ⟨Phase.detAt_ne_zero (w.smul _) hb r, _, _, hb, r, rfl⟩, other spec'.2.2 ⟨Phase.detAt_ne_zero (w'.smul _) hb' r', _, _, hb', r', rfl⟩]
  refine tendsto_nhds_unique_of_eventuallyEq ((lim.pow 4).const_mul χ) (((lim'.pow 4).const_mul χ').const_mul δ₀) ?_
  filter_upwards [mem, spec.1, spec'.1] with p m u v
  obtain ⟨⟨z, e⟩, z', e'⟩ := And.intro (exists_hasLabel (complex p) (u.1.smul _)) (exists_hasLabel (complex' p) (v.1.smul _))
  rw [← one u.2 e, ← other v.2 e']
  obtain ⟨⟨-, _, _, hb, r, rfl⟩, -, _, _, hb', r', rfl⟩ := And.intro e e'
  exact entry _ ▸ m.2 u.1 hb r hb' r'

end

variable [HasField n] [NeZero n]

theorem livesOn_limits {Z : Numbers (Joint n) (2 * frank n)} (sized : Sized Z) {T : Set (Pair n)} (planar : ∀ {p}, p ∈ T → p.chain.IsPlanar)
    (old : LivesOn Z (Pair.val '' T)) {E : Type} [AddCommGroup E] {m d : ℕ} {Y : Numbers E m} {f S} (dim : m = d + 1) (h : Transfers Z Y d f) (lives : LivesOn Y S) :
    LivesOn Y {G ∈ S | ∀ p : Pair n, p.chain.IsPlanar → p.val = G.comp f → p.val = 0 ∨ ∃ (P : Type) (_ : Divisors P) (pr : P → Pair n) (x l s : _), pr x = p ∧ l.NeBot ∧
      Tends l s x ∧ IsChains (pr · |>.chain) ∧ IsChains (pr · |>.det) ∧ (∀ p, (pr p).chain.IsPlanar) ∧ ∀ᶠ p in l, pr p ∈ T} := by
  obtain ⟨Q, q, big, ⟨k, C, below⟩, -⟩ := sized
  obtain ⟨φ, major, w⟩ := exists_major q below
  let P := Measure.Place k {p : Pair n | p.chain.IsPlanar}
  let A : Set (Val (Joint n)) := {G | Converges φ G ∧ ∃ p : Pair n, p.chain.IsPlanar ∧ p.val = G}
  have place {p : Pair n} (a : p.chain.IsPlanar) (c : Converges φ p.val) : p.val = 0 ∨ ∃ x : P, x.pair = p ∧ x.weak ≤ total φ p.val ∧ x.strong ≤ x.weak :=
    have ⟨x, y, l⟩ := w p c; (em _).imp_right fun z => ⟨⟨p, a, x, y, z⟩, rfl, l, add_le_add (x.mono (orders n k).le).2 (y.mono (orders _ k).le).2⟩
  let W : Spread Z (2 * frank n - 1) := ⟨Joined.two_mul_frank, ⟨_, free_of q, big⟩, _, φ, major, by rintro _ ⟨⟨p, -, rfl⟩, -⟩; simp [Pair.val, mul_add], fun ψ =>
    ⟨size (orders n k).strong ψ.1 + size (orders (base n) k).strong ψ.2, by
      rintro _ ⟨⟨p, m, rfl⟩, c⟩
      obtain z | ⟨x, rfl, a, b⟩ := place (planar m) c
      · simp [z, total]
      · exact (x.abs_val_le ψ).trans (mul_le_mul_of_nonneg_left (b.trans a) (add_nonneg (size_nonneg ..) (size_nonneg ..)))⟩,
    major.livesOn Joined.two_mul_frank old⟩
  have : Nonempty P := by
    obtain ⟨_, ⟨⟨p, m, rfl⟩, c⟩, z, -⟩ : W.Place := Classical.ofNonempty
    exact ((place (planar m) c).resolve_left z).nonempty
  obtain ⟨chains, dets⟩ := isChains_place (k := k) (S := {p : Pair n | p.chain.IsPlanar})
  have sep : Separable φ A := by
    let _ : ∀ b : Bool, HasField (bif b then n else base n) := Bool.rec (baseField n) ‹HasField n›
    refine (Total.separable (val := fun p : P => p.pair.val) (fun _ => .rfl) (n := fun b : Bool => bif b then n else base n) (c := Bool.rec (·.pair.det) (·.pair.chain))
      (Bool.rec dets chains) Set.countable_empty (by simp) ?_).imp fun s => .imp_right fun h ψ ε o => (h ψ ε o).imp fun χ => .imp_right fun l => ?_
    · rintro _ ⟨φ, rfl⟩
      exact add_mem (b := fun p : P => p.pair.det.val φ.2) (Submodule.subset_span (.inr (Set.mem_iUnion.2 ⟨true, φ.1, rfl⟩)))
        (Submodule.subset_span (.inr (Set.mem_iUnion.2 ⟨false, φ.2, rfl⟩)))
    rintro _ ⟨c, p, m, rfl⟩
    obtain z | ⟨x, rfl, a, b⟩ := place m c
    exacts [by simp [z, total], (l x).trans (mul_le_mul_of_nonneg_left (b.trans a) o.le)]
  have limit (x : P) (c : Converges φ x.pair.val) {ψ} (h : ∀ D, IsToric D → (∀ G ∈ W.S, G ψ ≤ 0 → D G ≤ total φ G) → D x.pair.val ≤ total φ x.pair.val) :=
    GaussianTensorProducts.Product.Equation.exists_tends (x := x) (S := {p | p.pair ∈ T ∧ p.pair.val ψ ≤ 0}) fun u div o => by
      by_contra! no
      obtain ⟨D, t, near⟩ := exists_toric (val := fun p : P => p.pair.val) (w := (·.weak)) And.left one_pos (div.const_mul ((2 * total φ x.pair.val + 1) / u x))
      have := h D t <| by
        rintro _ ⟨⟨p, m, rfl⟩, c⟩ l
        obtain z | ⟨y, rfl, a, -⟩ := place (planar m) c
        · simp [z, total, t.map_zero]
        have := total_nonneg φ x.pair.val
        linarith [(abs_le.1 (near y)).1, mul_nonpos_of_nonneg_of_nonpos (a := (2 * total φ x.pair.val + 1) / u x) (by positivity) (no y ⟨m, l⟩)]
      linarith [(abs_le.1 (near x)).2, div_mul_cancel₀ (2 * total φ x.pair.val + 1) o.ne', show x.weak ≤ _ from (w _ c).2.2]
  refine ((h.major W.big W.dim major).livesOn dim (h.livesOn W dim lives sep 0)).mono ?_
  rintro G ⟨⟨m, a⟩, c : Converges φ (G.comp f)⟩
  refine ⟨m, fun p flat e => ?_⟩
  rw [← G.comp_apply, ← e] at a; rw [← e] at c
  refine (place flat c).imp_right ?_
  rintro ⟨x, rfl, -⟩
  obtain ⟨l, s, ne, m, t⟩ := limit x c (a ⟨c, _, flat, rfl⟩ c (by simp))
  exact ⟨P, _, (·.pair), x, l, s, rfl, ne, t, chains, dets, (·.mem), mem_of_superset m fun _ => And.left⟩

variable [IsPrincipalIdealRing (𝓞 (Fld n))] [IsGauss (Fld n)] {L : GaussianFoundations.Lin} [GaussianFoundations.World L] [Arith L] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (base n)} {S : Surface L n} (T : Core 𝓖 𝓗 S)

theorem Core.sized_joint : Sized (T.count.numbers.comap (.inl ..)) := by
  obtain ⟨A, a, big, C, l⟩ := exists_sized_comap (f := .inl (Joint n) (ℕ →₀ ℝ)) Joined.two_mul_frank (siuInequalityTransfer_of_counts (T.variety.counts.comap _)) (by
    obtain ⟨⟨c, p, e⟩, R : 𝓖.factor.Ruler⟩ := T.count.restrict, (Classical.ofNonempty : 𝓖.factor.Ruler)
    refine ⟨_, (free_of R.polytope).map (-.inl ..), (mul_pos p ((div_pos_iff_of_pos_right (by positivity)).1 R.big)).trans_eq ((congr($e _)).symm.trans ?_)⟩
    rw [top_comap, ← AlgHom.comp_apply, ← Chow.map_comp, ← top_comap, AddMonoidHom.comp_neg]; rfl) T.variety.polytope
  obtain ⟨⟨k, _, old⟩, ⟨M, _, new⟩, K, _, s⟩ := And.intro T.variety.exists_gauge (And.intro (T.variety.exists_below T.variety.holds_right 𝓗.isUnits) (JointVariety.exists_size 𝓗))
  refine ⟨A, a, big, ⟨k, _, fun φ => l (add_nonneg (Test.gauge_nonneg ..) (Test.gauge_nonneg ..)) (old φ)⟩, _, fun φ => l (M := M * K) φ.val.chebNorm_nonneg ?_⟩
  have := φ.val.chebNorm_nonneg
  exact mul_assoc M K _ ▸ new (χ := ((0, φ), 0)) (fun a => by simpa using T.variety.mono_right a) (by positivity) (s φ)

open Powers Cover.Model in
theorem Core.exists_joined : ∃ J : Joined L n, J.𝓖 = 𝓖 ∧ J.IsCovariant ∧ ∃ c, ∀ z, (T.count.numbers.comap (.inl ..)).num z = c * J.numbers.num z := by
  obtain ⟨_, 𝓢, e, degree⟩ := JointVariety.exists_stable 𝓖 𝓗 T.ground.x T.ground.y
  obtain ⟨_, 𝓣, dim, -⟩ := (third 𝓖 S.moderate S.imitates (u := S.unit) T.ground.x S.isUnits S.cauchy).exists_stable 𝓗 T.ground.y
  have pos := Nat.mul_pos two_pos (fieldRank_pos n)
  obtain ⟨a, first⟩ := Compositum.exists_num_map (σ := (host T.ground.x T.ground.y).incl) (f := .id _) T.count.𝓢 𝓣
    ⟨(Host.consts_iff _).1, fun _ => Host.incl_scale _ _, fun j => ⟨j, _, _, maps_id _, Host.Has.incl_emb _ j, fun _ => rfl⟩⟩ T.count.dim dim pos
  obtain ⟨b, second⟩ := Compositum.exists_num_map (σ := .id _) (f := ((exponent 𝓖 𝓗 S).comp (.inl ..)).comp (JointVariety.exponents 𝓖 𝓗).symm.toAddMonoidHom) 𝓢 𝓣
    ⟨id, fun _ _ => rfl, fun
      | true => ⟨some true, _, _, maps_id _, fun _ => rfl, fun (ψ : Exponent n) =>
        (congrArg (fun a => exponent 𝓖 𝓗 S ((-ψ, a), 0)) neg_zero).trans (Over.exponents_left 𝓖 𝓗 _ _ ψ)⟩
      | false => ⟨some false, _, _, maps_id _, fun _ => rfl, fun (ψ : Exponent (base n)) =>
        (congrArg (fun a => exponent 𝓖 𝓗 S ((a, -ψ), 0)) neg_zero).trans (Over.exponents_right 𝓖 𝓗 _ _ ψ)⟩⟩ e dim pos
  replace first (z) : (Compositum.numbers _ 𝓣 dim).num z = a * T.count.all.num z := by simpa using LinearMap.congr_fun first z
  have ne : a ≠ 0 := left_ne_zero_of_mul ((first _).symm.trans_ne (div_ne_zero_iff.1 (ne_zero_of_eq_one (Compositum.vol_ruler _ 𝓣 dim))).1)
  refine ⟨JointVariety.joined 𝓖 𝓗 _ _ 𝓢 e degree, rfl, T.ground.det.isCovariant 𝓢 e degree T.rank, a⁻¹ * b, fun z => ?_⟩
  rw [mul_assoc, eq_inv_mul_iff_mul_eq₀ ne]
  refine (first _).symm.trans (.trans (congrArg _ ?_) (LinearMap.congr_fun second (Chow.map (JointVariety.exponents 𝓖 𝓗).toAddMonoidHom z)))
  change (Chow.map _).comp (Chow.map _) z = (Chow.map _).comp (Chow.map _) z
  rw [← Chow.map_comp, ← Chow.map_comp]
  exact congrArg (Chow.map · z) (AddMonoidHom.ext fun φ => congrArg ((exponent 𝓖 𝓗 S).comp (.inl ..)) ((JointVariety.exponents 𝓖 𝓗).symm_apply_apply φ).symm)

def Core.Spreads (A : Set (Pair n)) : Prop := ∀ {E : Type} [AddCommGroup E] {m d : ℕ} {Y : Numbers E m} {f S}, m = d + 1 → Transfers T.count.numbers Y d f → LivesOn Y S →
  LivesOn Y {G ∈ S | ∀ p : Pair n, IsRound p.chain → p.val = G.comp (f.comp (.inl ..)) → p ∈ A}

variable {T} in
theorem Core.Spreads.livesOn {A} (h : T.Spreads A) : LivesOn T.count.numbers (Over.val '' {q | q.1 ∈ A}) :=
  have := T.variety.algebra
  (T.variety.sized S.steady).livesOn <| (h (f := .id _) Joined.two_mul_frank (fun U A φ u a l H k => by
    simpa using (transfers_compositum T.source.𝓚 T.count.𝓢 T.count.dim Joined.two_mul_frank).comap _ φ u a l (k.map (exponent 𝓖 𝓗 S)))
    (livesOn_round T)).mono fun _ ⟨⟨p, r, e⟩, h⟩ => ⟨p, h p r e, e⟩

theorem Core.exists_phase {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2) {K : Complexify n (frank n)} {K' : Complexify (base n) 1} (rot : K.rot = GraphBandOrders.acting n i)
    (rot' : K'.rot = GraphBandOrders.acting (base n) i) : ∃ δ₀ : Circle, ∃ ε > 0, T.Spreads (inPhasePairs K K' ε δ₀) := by
  obtain ⟨J, e, cov, c, num⟩ := T.exists_joined
  obtain ⟨δ₀, η, pos, old⟩ := Infinity.Phase.livesOn_inPhasePairs hi two T.rank rot rot' cov fun s m => T.uses.choose_spec s (e ▸ m)
  obtain ⟨ε, z, closed⟩ := exists_inPhase hi two rot rot' pos
  replace z := lt_min z (radius_pos (n := n))
  refine ⟨δ₀, _, z, fun dim h lives => (livesOn_limits T.sized_joint (T := inPhasePairs K K' η δ₀) (·.1.1.2) (fun D a b l t x m => ?_) dim (h.comap _)
    (livesOn_over hi two T dim h lives)).mono fun G ⟨⟨m, good⟩, limit⟩ => ⟨m, fun p round e => ?_⟩⟩
  · simpa only [num, mul_zero] using (old η ⟨pos.le, le_rfl⟩ a b l t m).const_mul c
  replace good := good p round e
  have same (w : IsWeak p.chain (min ε (radius n))) := good.2 (isWeak_mono w z.le (min_le_right ..))
  refine ⟨⟨good.1, same⟩, fun w => ?_⟩
  obtain zero | ⟨P, _, pr, x, l, s, rfl, _, t, a, b, planar, mem⟩ := limit p round.2 e
  · have o : p.chain.val = 0 := AddMonoidHom.ext fun φ => by simpa [Pair.val] using DFunLike.congr_fun zero (φ, 0)
    exact (w.choose_spec.1.z_pos.ne' (by simp [Chain.z, Chain.anomaly, green_eq_zero o])).elim
  have := isWeak_mono w z.le (min_le_left ..)
  exact closed t a b planar mem this ((same w _).2 this)

end FormsAsCovers.Summit.Total
