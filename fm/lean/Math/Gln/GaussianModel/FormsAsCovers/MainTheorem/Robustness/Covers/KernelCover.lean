import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Covers.ModuleComplexSpans

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Robustness.Covers
open CategoryTheory GaussianFoundations QuaternionForms Grand Grand.Variety Grand.Limit RamanujanBound Ram Filter Topology Summit.Model Summit.Model.Over Tests.Filtration MulOpposite
open GaussianFoundations.Laurent hiding reach
open Summit.Transport (Dom IsAmple cost thinAt Rounding ground)
open FormsAsCovers.Language.Thick (coh)
open FormsAsCovers.Rate.Fast (toSpaces)
open scoped ENNReal
local notation "I" => ℕ × ℕ × ℕ

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {c : Numbers}

section
variable {Y Y' : X.Over} {H : (convex P).Convex} {a p D : Deg H} {k θ δ : ℝ} {g : Degrees X H} {𝒵 : Set (P → ℝ)} {M : Bool → Y.Mod H}
  {R : ∀ a, Submodule Y.Cᵐᵒᵖ ((total M).obj a)} {n : ℕ}

variable (X) in
theorem vol_lipschitz (x : Cvx a) (y : Cvx p) (l : Cvx (k • p - a)) (m : θ ∈ Set.Icc 0 k) : X.vol ↑(a + θ • p) ≤ X.vol a + θ * ((2 * k + 1) ^ d * X.vol p) := by
  have k0 : 0 < k + 1 := by linarith [m.1, m.2]
  have z := div_nonneg m.1 k0.le
  obtain ⟨⟨Q, q⟩, ⟨W, w⟩, t, -, above, lim⟩ := And.intro (X.exists_near x) (And.intro (X.exists_near (y.smul k0.le)) (θ / (k + 1)).exists_seq_rat_strictAnti_tendsto)
  replace lim := lim.mono_left Nat.hyperfilter_le_atTop
  have pos (n) : 0 ≤ t n := mod_cast z.trans (above n).le
  have key := le_of_tendsto_of_tendsto (q.add (w.smul pos lim)).tendsto (q.tendsto.add (lim.mul ((q.add w).tendsto.sub q.tendsto)))
    ((lim.eventually_le_const ((div_lt_one k0).2 (by linarith [m.2]))).mono fun n l => FormsAsCovers.Sheaf.Ring.vol_add_smul_le (X := (X.chart n).variety) (q.2 n) (w.2 n) (pos n) (mod_cast l))
  have top := vol_le X (x.add (y.smul k0.le)) (b := (2 * k + 1) • p) l.congr
  rw [Submodule.coe_smul (x := p) (2 * k + 1), X.vol_smul y (by linarith [m.1, m.2])] at top
  rw [← Submodule.coe_smul, smul_smul, div_mul_cancel₀ _ k0.ne'] at key
  exact key.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left ((sub_le_self _ (Free.vol_nonneg X x)).trans top) z).trans
    (mul_le_mul_of_nonneg_right (div_le_self m.1 (by linarith [m.1, m.2])) ((Free.vol_nonneg X (x.add (y.smul k0.le))).trans top))))

variable (g) in
structure Window (T : ℝ) where
  (q e : Deg H)
  nonneg : 0 ≤ q.1
  e_nef : Cvx e
  e_le : Cvx (q - e)
  q_le : Cvx (g.u - q)
  low : Cvx (-g.h - T • g.u)

theorem Window.cvx (w : Window g c.T) (x : Cvx D) : Cvx (D - g.h - (c.T / 4) • g.u) := ((x.add w.low).add (g.cu.smul (x := 3 / 4 * c.T) (by linarith [c.mem.1]))).congr

theorem Numbers.quarter (c : Numbers) : 0 < c.T / 4 := div_pos c.mem.1 four_pos

namespace Level
variable (S : Level g c δ 𝒵 R Y' n (26 * c.range d) c.ω) (J : Site ↪ Site) (j : Bool)

abbrev act : X.self.all.Alg H →+* Module.End Y'.Cᵐᵒᵖ S.V := (onGround J S.ρ).comp X.self.all.value

def lattice : Sub (X.self.all.deg H) (S.act J) := ⟨fun D => gen J S.ρ (S.Γ ((c.T / 4) • g.u)) ↑(D - g.h - (c.T / 4) • g.u),
  fun _ _ _ m => gen_maps fun _ k => X.self.sec_le (le_of_eq (by push_cast; module)) (X.self.all.mul (value_mem m) k)⟩

theorem lattice_eq (x : Cvx (D - g.h - (c.T / 4) • g.u)) : (S.lattice J).row D = S.Γ (D - g.h) :=
  (S.free.gen_eq J ((g.au Y').smul c.quarter) x).trans (congrArg _ (sub_add_cancel ..))

theorem broad_lattice {D' : Deg H} {s} (k : X.self.IsBroad (D'.1 - D.1) s) (x : Cvx (D' - g.h - (c.T / 4) • g.u)) :
    (S.lattice J).row D ≤ ((S.lattice J).row D').comap (onGround J S.ρ s) := gen_broad k x (by push_cast; module)

def vanishingSubmodule (D : Deg H) : Submodule Y'.Cᵐᵒᵖ S.V := ⨅ s, ⨅ _ : X.self.IsBroad (((c.K + 1) • g.p).1 - D.1) s, (S.Ker j ((c.K + 1) • g.p - g.h)).comap (onGround J S.ρ s)

theorem mem_vanishingSubmodule {v} : v ∈ S.vanishingSubmodule J j D ↔ ∀ s, X.self.IsBroad (((c.K + 1) • g.p).1 - D.1) s → onGround J S.ρ s v ∈ S.Ker j ((c.K + 1) • g.p - g.h) := by
  simp only [vanishingSubmodule, Submodule.mem_iInf, Submodule.mem_comap]

def kernel : Sub (X.self.all.deg H) (S.act J) := S.lattice J ⊓ ⟨S.vanishingSubmodule J j, fun a b x m v h => (S.mem_vanishingSubmodule J j).2 fun s k => by
  change (onGround J S.ρ s * onGround J S.ρ (X.self.all.value x)) v ∈ _
  obtain e | k := broad_mul k (value_mem m)
  exacts [by simp [e], map_mul (onGround J S.ρ) .. ▸ (S.mem_vanishingSubmodule J j).1 h _ (k.mono (sub_add_sub_cancel ..).le)]⟩

theorem in_range (x : Cvx (D - g.h - (c.T / 4) • g.u)) (y : Cvx (k • g.p - D)) (z : 0 ≤ k) : In (k + 1) g.p D :=
  ⟨(((x.add g.near.1).add (g.cu.smul c.quarter.le)).add (g.cp.smul z)).congr, (y.add g.cp).congr⟩

theorem kernel_eq (x : Cvx (D - g.h - (c.T / 4) • g.u)) (y : Cvx (c.K • g.p - D)) : (S.kernel J j).row D = S.Ker j (D - g.h) := by
  have am := ample_of g.ample c.quarter x Y'
  have up : IsAmple (Y'.all.rich H) ((c.K + 1) • g.p - D) := ample_of (g.ap Y') one_pos y.congr _
  have eq : D - g.h + ((c.K + 1) • g.p - D) = (c.K + 1) • g.p - g.h := by module
  have K0 := c.K0
  have d0 := d.cast_nonneg (α := ℝ)
  have i := in_range x y K0
  rw [kernel, Sub.row_inf, S.lattice_eq J x]
  refine le_antisymm (le_trans (inf_le_inf_left _ (le_iInf₂ fun s m v h => eq ▸ (S.mem_vanishingSubmodule J j).1 h s (.of_mem (cvx up) m)))
    ((S.side j).shows.mem_ker (J := J) am (S.deep j).plain up fun 𝔸 _ e => (S.deep j).exactAt (g.ap _) (by positivity) (i.mono g.cp (by nlinarith)).congr ?_))
    (le_inf ((S.side j).shows.le am) (le_iInf₂ fun s k => (S.side j).shows.maps am (eq ▸ am.add up.nef) (pull_mem _ J ?_)))
  · exact ((i.add ((In.of (K := c.K + 2) (cvx up) ((x.add g.near.1).add (g.cu.smul c.quarter.le)).congr).smul (x := d + 1) (by positivity))).mono g.cp (by nlinarith)).congr (by rw [e]; module)
  rw [sub_sub_sub_cancel_right]; exact one_mul s ▸ k.mem (cvx up) (zero_add _).le (X.self.all.one le_rfl)

theorem finite : (S.lattice J).IsFinite := fun D => by
  obtain ⟨K, z, l⟩ := ((eventually_ge_atTop 0).and ((Transport.IsAmple.polar (A := Y.all.rich H)).eventually (D - g.h))).exists
  have x : Cvx (K • Tests.Space.polar H + (D - g.h)) := l.1
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((Rk.mono_left (S.free.gen_le (g.cu.smul c.quarter.le) x
    (sub_le_sub_right (le_add_of_nonneg_left (smul_nonneg z g.big.nonneg)) ((c.T / 4) • g.u).1))).trans (S.free.len x).1)

variable (w : Window g c.T)

abbrev cover : Inner.Cover X where
  Y := X.self
  F := Y'.C
  Γ := S.lattice J
  Rel := S.kernel J j
  p := g.p
  q := w.q
  e := w.e
  ρ := onGround J S.ρ
  eq _ := rfl
  keeps _ _ _ _ y k := S.broad_lattice J k (w.cvx y)
  keeps' _ _ _ _ y k _ h := ⟨S.broad_lattice J k (w.cvx y) h.1, (S.mem_vanishingSubmodule J j).2 fun _ l => by
    simpa only [(onGround J S.ρ).map_mul] using! (S.mem_vanishingSubmodule J j).1 h.2 _ ((l.mul k).mono (sub_add_sub_cancel ..).le)⟩
  finite := S.finite J
  le := inf_le_left
  ample := g.ap _
  nonneg := w.nonneg
  e_nef := w.e_nef
  e_le := w.e_le
  q_le := (g.le.add w.q_le).nef

include w

theorem kills {z : Deg H} (m : z.1 ∈ 𝒵) (pos : 0 ≤ z.1) (small : In 1 g.p z) (D) : (S.lattice J).row D ≤ (S.kernel J j).row (D + z) := fun v h => by
  refine ⟨gen_mono (fun x => by have := pos x; simp at this ⊢; linarith) h, (S.mem_vanishingSubmodule J j).2 fun s k => ?_⟩
  have K0 := c.K0
  have d0 := d.cast_nonneg (α := ℝ)
  have x := w.cvx (D := (c.K + 1) • g.p - z) ((g.cp.smul K0).add small.2).congr
  have y := w.cvx (g.cp.smul (x := c.K + 1) (by positivity))
  refine (S.side j).shows.kills (ample_of g.ample c.quarter x Y') (ample_of g.ample c.quarter y Y') (S.deep j).plain (by simpa using pos) ?_
    ((S.lattice_eq J x).le (S.broad_lattice J (k.mono (le_of_eq (by push_cast; module))) x h))
  rw [sub_add_cancel, sub_add_cancel]
  exact (S.deep j).kills _ m pos _ _ ((in_range (k := c.K + 2) x small.1.congr (by positivity)).mono g.cp (by nlinarith))
    ((in_range (k := c.K + 1) y Cvx.zero.congr (by positivity)).mono g.cp (by nlinarith)) (sub_add_cancel ..)

theorem grows {κ} (vol : X.vol g.p ≤ κ * X.vol g.u) (x : Cvx D) (y : Cvx (k • g.p - D)) (k0 : 0 ≤ k) : letI f D := (Rk ((S.lattice J).row D) ⊥).toReal
    f D ≤ c.m * κ * (2 * (k + 1) + 1) ^ d ∧ ∀ θ ∈ Set.Icc 0 k, ∀ ⦃a⦄, Cvx a → Cvx (θ • g.p - a) → f (D + a) ≤ f D + c.m * κ * (2 * (k + 1) + 1) ^ d * θ := by
  have pos := vol_pos g.big g.ample
  have r := div_pos c.m0 pos
  have cv {D} (x : Cvx D) := cvx (ample_of g.ample c.quarter (w.cvx x) Y)
  have eq {D} (x : Cvx D) : (Rk ((S.lattice J).row D) ⊥).toReal = c.m / X.vol g.u * X.vol ↑(D - g.h) := by
    rw [S.lattice_eq J (w.cvx x), (S.free.len (cv x)).2 trivial, ENNReal.toReal_ofReal (mul_nonneg r.le (Free.vol_nonneg X (cv x)))]
  have le : c.m / X.vol g.u * ((2 * (k + 1) + 1) ^ d * X.vol g.p) ≤ c.m * κ * (2 * (k + 1) + 1) ^ d := by grw [vol]; exact le_of_eq (by field_simp)
  dsimp only
  refine ⟨?_, fun θ m a u v => ?_⟩
  · grw [eq x, vol_le X (cv x) (b := (2 * (k + 1) + 1) • g.p) ((y.add g.near.1).add (g.cp.smul (x := k + 2) (by positivity))).congr, Submodule.coe_smul, X.vol_smul g.cp (by positivity), le]
  grw [eq x, eq (x.add u), vol_le X (cv (x.add u)) (b := D - g.h + θ • g.p) v.congr, vol_lipschitz X (k := k + 1) (cv x) g.cp (y.add g.near.1).congr ⟨m.1, by linarith [m.2]⟩]
  nlinarith [m.1]

omit w in
theorem exists_span : ∃ (Z : _) (u : Z ⟶ (S.lattice J).sp (S.kernel J j))
    (v : Z ⟶ toSpaces.obj ⟨((shift Y' J).map (H := H) (H' := H) (Tests.Space.polar H).2).res (S.N j), fun _ => (S.deep j).finite _⟩),
    ∀ D, Cvx (D - g.h - (c.T / 4) • g.u) → Cvx (c.K • g.p - D) → isoError (u.app D) + isoError (v.app D) ≤ c.η := by
  have W := (S.side j).shows
  let B := ((shift Y' J).map (H := H) (H' := H) (Tests.Space.polar H).2).res (S.N j)
  let T D := ((S.lattice J).row D).comap (W.e.val (D - g.h))
  let f D : T D →ₗ[Y'.Cᵐᵒᵖ] ((S.lattice J).mod (S.kernel J j)).obj D := Sub.cls D ∘ₗ (W.e.val _).restrict fun _ => id
  let φ D : T D →ₗ[Y'.Cᵐᵒᵖ] B.obj D := (mul (S.N j) (D - g.h + g.h) D 1).hom ∘ₗ (W.φ.app _).hom ∘ₗ (T D).subtype
  have one (D : Deg H) : 1 ∈ Y'.all.sec ↑(D - (D - g.h + g.h)) := Y'.all.one (by simp)
  obtain ⟨Z, u, v, e⟩ := exists_span_relation (B := B) ((S.finite J).hasRows (S.kernel J j)) (fun _ => (S.deep j).finite _) (fun D => ((f D).prod (φ D)).range) <| by
    rintro a b x m _ ⟨t, rfl⟩
    have k := pull_mem Y' J (value_mem m)
    have l : pullRing Y' J (X.self.all.value x) ∈ Y'.all.sec ↑(b - g.h - (a - g.h)) := by rwa [sub_sub_sub_cancel_right]
    refine ⟨⟨mul W.T _ _ _ t.1, Set.mem_of_eq_of_mem (s := ((S.lattice J).row b : Set S.V)) (W.e.comm l t) ((S.lattice J).stable m t.2)⟩,
      Prod.ext ((Sub.act_cls (A := S.lattice J) (C := S.kernel J j) m ⟨_, t.2⟩).trans (congrArg (Sub.cls b) (Subtype.ext (W.e.comm l t).symm))).symm
        (.trans ?_ congr($(of_value m ▸ Map.res_act _ (S.N j) (value_mem m)) (φ a t)).symm)⟩
    change mul (S.N j) _ b 1 (W.φ.app _ (mul W.T _ _ _ t.1)) = mul (S.N j) a b (pullRing Y' J _) (mul (S.N j) _ a 1 (W.φ.app _ t.1))
    rw [map_mul_apply W.φ, mul_twist]
    exact (mul_mul (mem_shift l _) (one b) _).trans (.trans (by rw [one_mul, mul_one]) (mul_mul (one a) k _).symm)
  rw [(S.finite J).sp_eq]
  refine ⟨Z, u, v, fun D x y => ?_⟩
  have am := ample_of g.ample c.quarter x Y'
  have inj {a} (e : a = D) : (mul (S.N j) a D 1).hom.ker = ⊥ := by subst e; simp [Over.mul, of_one]
  have k₁ : (f D).ker = ((S.Ker j (D - g.h)).comap (W.e.val _)).comap (T D).subtype := Submodule.ext fun _ => Sub.cls_eq_zero.trans (by rw [S.kernel_eq J j x y]; rfl)
  have k₂ : (φ D).ker = (f D).ker := by rw [k₁, W.comap am (S.deep j).plain]; exact LinearMap.ker_comp_of_ker_eq_bot _ (inj (sub_add_cancel ..))
  have len : Rk ⊤ (f D).ker = Rk (S.Γ (D - g.h)) (S.Ker j (D - g.h)) := by
    rw [k₁, Rk.top_comap_subtype, Rk.comap_comap, S.lattice_eq J x, W.top am, inf_of_le_left (Rk.le_closure _), Rk.closure_left]
  rw [e D _ (by rw [Rk.range_left, Submodule.comap_bot, LinearMap.ker_prod, k₂, inf_idem, len]) ((Sub.len_mod Rk).trans (by rw [S.lattice_eq J x, S.kernel_eq J j x y]))
    (by rw [← LinearMap.range_comp, Rk.range_left]; exact len) (by rw [← LinearMap.range_comp, Rk.range_left, ← len, ← k₂]; rfl), sub_le_iff_le_add, ← ENNReal.toReal_ofReal c.η0.le]
  obtain ⟨a, b⟩ := W.len am
  rw [sub_add_cancel] at b
  exact ENNReal.toReal_le_add (b ⟨x, ((y.add g.near.1).add g.cp).congr⟩) ENNReal.ofReal_ne_top (ne_top_of_le_ne_top ((S.deep j).finite _) a)

structure Complex (C : ℝ) (E : (X.self.all.axes H).Mod Y'.Cᵐᵒᵖ) : Prop where
  belongs : Transport.AreSmall X.self 𝒵 (C⁻¹ • g.p) → ExactTestTheory.Belongs 𝒵 E
  size : Transport.size g.p E ≤ c.s
  thin : ∀ θ ∈ Set.Ioc 0 1, Hodge.thinOf g.p θ E ≤ modulus d c.ω c.s θ
  regular {a : Deg H} : In (c.range d) g.p a → Transport.Frame.irreg E a = 0
  chi {a : Deg H} : In (c.range d) g.p a → E.obj.chi a = Model.dim (M j) a
  span : ∃ (Z : _) (u : Z ⟶ (S.lattice J).sp (S.kernel J j)) (v : Z ⟶ coh 0 E), ∀ D, Cvx (D - g.h - (c.T / 4) • g.u) → Cvx (c.K • g.p - D) → isoError (u.app D) + isoError (v.app D) ≤ c.η

end Level
end

variable (X) in
theorem eventually_complex [NeZero d] : ∀ᶠ C : ℝ in atTop, ∀ {c Y Y' H} {g : Degrees X H} {δ 𝒵 n} {M : Bool → Over.Mod Y H} {R : ∀ a, Submodule Y.Cᵐᵒᵖ ((total M).obj a)}
    (S : Level g c δ 𝒵 R Y' n (26 * c.range d) c.ω) (J j), ∃ E, S.Complex J j C E := (exists_complex X).mono fun C h c Y Y' H g δ 𝒵 n M R S J j => by
  have K0 := c.K0
  have d0 := d.cast_nonneg (α := ℝ)
  obtain ⟨E, mem, size, thin, rows, _, _, i, u, v, iso⟩ := h (K := c.range d) J ((S.deep j).mono (g.ap _) (by nlinarith)) (g.ap _) (by nlinarith) c.lim
  obtain ⟨_, f, φ, small⟩ := S.exists_span J j
  obtain ⟨Z, a, b, e⟩ := exists_span_comp f (φ ≫ i) u v
  refine ⟨E, mem, size, thin, fun m => (rows _ m).1, fun m => (rows _ m).2.trans (S.dim ..), Z, a, b, fun D x y => ?_⟩
  obtain ⟨_, k, l⟩ := iso D ((Level.in_range x y K0).mono g.cp (by nlinarith))
  refine (e D k l).trans_le (le_trans (add_le_add le_rfl (le_of_eq ?_)) (small D x y))
  change isoError (φ.app D ≫ i.app D) = _
  rw [isoError_eq, isoError_eq, rank_comp_mono, len_congr (asIso (i.app D))]

variable {ι : Type} {𝒰 : Ultrafilter ι} {Y Y' : ι → X.Over} {H : ι → (convex P).Convex} {g : ∀ i, Degrees X (H i)} {δ : ι → ℝ} {𝒵 : ι → Set (P → ℝ)} {M : ∀ i, Bool → (Y i).Mod (H i)}
  {R : ∀ i a, Submodule (Y i).Cᵐᵒᵖ ((total (M i)).obj a)} (S : ∀ i, Level (g i) c (δ i) (𝒵 i) (R i) (Y' i) 0 (26 * c.range d) c.ω) (J : Site ↪ Site) (j : Bool)
  (w : ∀ i, Window (g i) c.T) {κ C η : ℝ} {K : ℕ} {E : ∀ i, (X.self.all.axes (H i)).Mod (Y' i).Cᵐᵒᵖ}

theorem deeply (h : ∀ i, (S i).Complex J j C (E i)) : Hodge.HasDeepSizeBound (Y := fun _ => X.self) 𝒰 (g · |>.p) E := fun ε z => by
  filter_upwards [((tendsto_modulus c.lim d c.s).add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const c.s)).eventually_le_const (u := ε) (by simpa), Ioc_mem_nhdsGT one_pos]
    with θ l m using .of_forall fun i => (add_le_add ((h i).thin θ m) (mul_le_mul_of_nonneg_left (h i).size m.1.le)).trans l

variable (X K) in
theorem eventually_fits (z : 0 < η) : ∀ᶠ ε in 𝓝[>] 0, ∀ {c : Numbers} {Y Y' H} {g : Degrees X H} {δ 𝒵 n} {M : Bool → Over.Mod Y H} {R : ∀ a, Submodule Y.Cᵐᵒᵖ ((total M).obj a)}
    {S : Level g c δ 𝒵 R Y' n (26 * c.range d) c.ω} {J j C E} (w), S.Complex J j C E → c.η ≤ ε → c.s ≤ 1 → K + d + 4 ≤ c.K → (S.cover J j w).Fits K η :=
  (Inner.eventually_fits X K z).mono fun ε h c _ _ _ g _ _ _ _ _ S J j _ E w k small one far => by
    have d0 := d.cast_nonneg (α := ℝ)
    obtain ⟨_, u, v, near⟩ := k.span
    exact h (S.cover J j w) E u v (k.size.trans one) (fun D m => (k.regular (In.mono m g.cp (by nlinarith))).trans_le (c.η0.le.trans small)) fun D m =>
      (near D (w.cvx (Cvx.of (a := D - (0 : ℝ) • w.q) m.low).congr) ((Cvx.of (a := (K + d + 4 : ℝ) • g.p - D) m.high).add (g.cp.smul (sub_nonneg.2 far))).congr).trans small

variable (vol : ∀ᶠ i in 𝒰, X.vol (g i).p ≤ κ * X.vol (g i).u)
include vol

theorem isCover (z : 0 < η) (fits : ∀ᶠ i in 𝒰, ((S i).cover J j (w i)).Fits K η) (edge : Inner.Slight 𝒰 (fun i => (S i).cover J j (w i)) fun i => -(w i).e.1) :
    Inner.IsCover 𝒰 (fun i => (S i).cover J j (w i)) K η := ⟨z, fits, edge, by
  filter_upwards [((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (c.m * κ * (2 * (K + 3 + 1) + 1) ^ d)).eventually_le_const (u := η) (by simpa), Ioc_mem_nhdsGT one_pos] with θ l m
  filter_upwards [vol] with i vol D win
  have cq := ((w i).e_nef.add (w i).e_le).smul m.1.le
  have le := ((S i).grows J (w i) (D := D) vol (Cvx.of (a := D - (0 : ℝ) • (w i).q) win.low).congr win.high (by positivity)).2 θ ⟨m.1.le, by linarith [m.2, K.cast_nonneg (α := ℝ)]⟩
    (cq.congr (b := θ • (w i).q)) (((g i).le.add (w i).q_le).smul m.1.le).congr
  have fin (D Z) : Rk (((S i).lattice J).row D) Z ≠ ∞ := ((S i).finite J).ne_top Z
  dsimp only [id] at le l
  have sub : ((S i).lattice J).row D ≤ ((S i).lattice J).row (D + θ • (w i).q) := gen_mono fun x => by simpa using mul_nonneg m.1.le ((w i).nonneg x)
  rw [← Rk.add_of_le sub bot_le, ENNReal.toReal_add (fin _ _) (fin _ _)] at le
  exact (ENNReal.le_ofReal_iff_toReal_le (fin _ _) z.le).2 (by linarith)⟩

theorem kernelCover_growth : ∀ k > (0 : ℝ), ∃ m > (0 : ℝ), ∀ᶠ i in 𝒰, ∀ ⦃D⦄, ((S i).cover J j (w i)).InNefDegreeRange 0 k D → letI f D := (Rk (((S i).lattice J).row D) ⊥).toReal
    f D ≤ m ∧ ∀ θ ∈ Set.Icc 0 k, ∀ ⦃a⦄, ((S i).cover J j (w i)).InNefDegreeRange 0 θ a → f (D + a) ≤ f D + m * θ := fun k z => have := c.m0
  ⟨c.m * max κ 1 * (2 * (k + 1) + 1) ^ d, by positivity, vol.mono fun i l D m => ((S i).grows J (w i) (l.trans (mul_le_mul_of_nonneg_right (le_max_left ..) (vol_pos (g i).big (g i).ample).le))
    (Cvx.of (a := D - (0 : ℝ) • (w i).q) m.low).congr m.high z.le).imp_right fun h θ k a n => h θ k (Cvx.of (a := a - (0 : ℝ) • (w i).q) n.low).congr n.high⟩

omit vol in
include w in
theorem row_le_comap_kernel_row (small : ∀ᶠ i in 𝒰, Transport.AreSmall X.self (𝒵 i) ((K : ℝ)⁻¹ • (g i).p)) : ∀ᶠ i in 𝒰, ∀ y ∈ ExactTestTheory.forms X.self (H i) (𝒵 i),
    Dom (X.self.all.rich (H i)) ((K : ℝ)⁻¹ • (g i).p) y.g ∧ ∀ D, ((S i).lattice J).row D ≤ (((S i).kernel J j).row (D + y.g)).comap ((S i).act J y.x) := small.mono fun i h => by
  rintro _ ⟨z, m, rfl⟩
  obtain ⟨pos, _, e, k⟩ := h _ m
  obtain rfl := Subtype.ext e
  refine ⟨k, fun D => ((S i).kills J j (w i) m pos (In.mono k (g i).cp K.cast_inv_le_one) D).trans fun v h => ?_⟩
  rwa [Submodule.mem_comap, RingHom.comp_apply, show X.self.all.value ((X.self.all.cox (H i)).form _).x = 1 from
    (congrArg _ (ite_eq_left pos)).trans (value_of (X.self.all.one pos)), map_one]

end FormsAsCovers.Summit.Robustness.Covers
