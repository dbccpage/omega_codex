import Gln.GaussianModel.FormsAsCovers.NearClass.CrossingNumbers.LatticeMeasure
import Gln.GaussianModel.FormsAsCovers.Cover.Model.TropicalPlaces.VerticalDivisors

noncomputable section
namespace FormsAsCovers.Graph.Covered.Seen
open Filter Topology Grand Grand.Limit Grand.Limit.Build NumberField
open Chow (of)
open FormsAsCovers.Near.Cross (generic under_majorant)

variable {n : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {P : Type} [CoverPlaces n P]

theorem leg_or_pole (v) (p : P) : leg v p = 0 ∨ pole p = 0 :=
  ((pair p).chain.zFin_nonneg v).eq_or_lt'.imp (mul_eq_zero_of_left · _) sharp_of_zFin

theorem cl_leg (v) : cl (leg v : P → ℝ) = (step v / fdeg n) • cl pole := by rw [← sub_eq_zero, ← cl_mul, ← cl_sub]; exact cl_unit (unit_leg v)

theorem isPoly_pole : IsPoly (pole : P → ℝ) := by
  classical
  obtain ⟨q⟩ := Divisors.nonempty P
  have pos := div_pos (step_pos' (pair q).chain.prime) (Nat.cast_pos.2 (fieldDegree_pos n))
  have u := (units P).smul_mem (-(step (pair q).chain.prime / fdeg n)⁻¹) (unit_leg (pair q).chain.prime)
  generalize step (pair q).chain.prime / fdeg n = a at pos u
  refine ⟨{0, -a⁻¹ • fun p => leg (pair q).chain.prime p - a * pole p}, by simp, by simpa using u, fun p => ?_⟩
  obtain e | e := leg_or_pole (pair q).chain.prime p
  · simp [e, pos.ne', (pair p).chain.z_nonneg]
  · simp [e, pos, leg_nonneg]

variable (P) in
abbrev fibreMeets : Meets (2 * (frank n - 1)) P := generic (by have := fieldRank_pos n; omega) isPoly_pole

variable (P) in
def horizontal : Filter P := @almost _ P (fibreMeets P)

instance : CountableInterFilter (horizontal P) := letI := fibreMeets P; inferInstanceAs (CountableInterFilter (almost P))

theorem horizontal_zero {D : P → ℝ} (a : IsDivisor D) (b : ∀ p, 0 ≤ D p) (e : cl (pole : P → ℝ) * cl D = 0) : ∀ᶠ p in horizontal P, D p = 0 :=
  (@almost_nonpos _ P (fibreMeets P) D fun H _ ε pos => ⟨D, a, b, fun _ => le_rfl,
    show deg (cl pole * (cl D * ∏ i, cl (H i))) ≤ ε by simp [← mul_assoc, e, pos.le]⟩).mono fun p l => l.antisymm (b p)

theorem horizontal_pole : ∀ᶠ p in horizontal P, pole p = 0 := by
  obtain ⟨q⟩ := Divisors.nonempty P
  have a := (convex_pole (P := P)).isDivisor
  have := cl_mul_cl (((IsDivisor.of_unit (unit_leg (pair q).chain.prime)).add (a.const_mul _)).congr fun _ => sub_add_cancel ..) a (leg_or_pole _)
  rw [cl_leg, smul_mul_assoc, smul_eq_zero_iff_right (div_pos (step_pos' _) (Nat.cast_pos.2 (fieldDegree_pos n))).ne'] at this
  exact horizontal_zero a (fun _ => Chain.z_nonneg _) this

variable (P) in
theorem isUnits_pair : Tests.Flat.IsUnits fun p : P => (pair p).chain := ⟨(CoverPlaces.chains P).unit, (CoverPlaces.chains P).bound⟩

theorem eventually_horizontal_chainWeight_eq_zero (N) : ∀ᶠ p in horizontal P, (pair p).chain.zp N = 0 :=
  have a := ((isUnits_pair P).isConvex_zp₂ N).isDivisor
  horizontal_zero a (fun _ => Chain.fibreWeight_nonneg ..) (cl_mul_cl convex_pole.isDivisor a fun _ => mul_eq_zero.1 (Chain.z_mul_fibreWeight ..))

variable (P) in
def HasNumbers (Y : Numbers (Exponent n) (2 * frank n)) : Prop := ∃ c : ℝ, ∀ ⦃j⦄ ⦃D : Fin j → Val (Exponent n) → ℝ⦄, (∀ i, IsToric (D i)) →
  Y.num (∏ i, of (D i)) = c * deg (∏ i, cl fun p : P => D i (pair p).chain.val)

theorem exists_seen (Y : Shtukas n) (h : HasNumbers P Y.numbers) : ∃ (o : Orders n) (q : o.Place), q.chain.InTube ∧ ∀ (g : linearGL n) (E : o.Place → ℝ),
    IsDivisor E → 0 ≤ E → (∀ᶠ p in horizontal P, ∀ r : o.Place, r.chain = (pair p).chain → E r = 0) → E (g • q) = 0 := by
  obtain ⟨⟨k₁, B, bound⟩, ⟨k₂, exceptional⟩, κ, num⟩ := And.intro (CoverPlaces.chains P).bound (And.intro Y.exceptional h)
  obtain ⟨k, big, ψ, sum, cube⟩ := exists_cube n (max k₁ k₂)
  obtain ⟨l, hl, approx⟩ := exists_approx n k
  obtain ⟨r, C, hC, exponent⟩ := exists_exponent (HasField.pos n).ne' l
  have under {c : Chain n} {m} (h : c.HasMajorant ψ m) : HasOrder k c ∧ maj k c ≤ m := hasOrder_and_majorant_le fun φ s => let ⟨a, b, e⟩ := cube ⟨φ, s⟩
    hasSum_le (fun i => (le_abs_self _).trans (by simpa using mul_le_of_le_one_left (abs_nonneg (c.val (ψ i))) (b i))) (e c) h
  have ours (p : P) : HasOrder k (pair p).chain ∧ maj k (pair p).chain ≤ |B| * majorant p := hasOrder_and_majorant_le fun φ s => (le_of_abs_le (bound φ.val p)).trans <|
    mul_le_mul_of_nonneg_right ((mul_le_mul (le_abs_self B) ((gauge_le_size k₁ φ).trans ((size_mono (le_of_max_le_left big) _).trans s))
      (Test.gauge_nonneg ..) (abs_nonneg _)).trans_eq (mul_one _)) (majorant_pos p).le
  obtain ⟨c₀, m₀, f₀, h₀, tube, sees⟩ := exceptional ψ (sum.of_nonneg_of_le (fun _ => Test.gauge_nonneg ..) fun i => (gauge_le_size ..).trans (size_mono (le_max_right ..) _))
  have ne₀ := val_ne_zero tube fun φ => (exponent φ).imp fun _ h => h.2 _
  obtain ⟨o, rfl⟩ : ∃ o : Orders n, o.weak = k := ⟨⟨k, l, r, C, hl, hC, approx, exponent, c₀, f₀, (under h₀).1, ne₀⟩, rfl⟩
  refine ⟨o, ⟨c₀, f₀, (under h₀).1, ne₀⟩, tube, fun g E ⟨H, dom⟩ pos null => ?_⟩
  let F := Function.extend Orders.Place.chain E 0
  have ext (p : o.Place) : F p.chain = E p := Function.Injective.extend_apply (fun _ _ => Orders.Place.ext) ..
  have near (j : ℕ) : ∃ Δ Δ', IsPolytope Δ ∧ IsPolytope Δ' ∧ ∀ c : Chain n, c.IsFixed → HasOrder o.weak c →
      |F c - (Δ c.val - Δ' c.val)| ≤ 1 / (j + 1) * maj o.weak c := by
    obtain ⟨⟨Δ, a, x⟩, Δ', b, y⟩ := And.intro (dom.1.1 (1 / (j + 1) / 2) (by positivity)) (dom.convex.1 (1 / (j + 1) / 2) (by positivity))
    refine ⟨Δ, Δ', a, b, fun c f w => ?_⟩
    obtain e | ne := eq_or_ne c.val 0
    · rw [show F c = 0 from Function.extend_apply' _ _ _ fun ⟨p, k⟩ => p.ne_zero (k ▸ e), e, a.toric.map_zero, b.toric.map_zero, sub_self, sub_self, abs_zero]
      exact mul_nonneg (by positivity) w.nonneg
    have := abs_le.1 (x ⟨c, f, w, ne⟩); have := abs_le.1 (y ⟨c, f, w, ne⟩); have := ext ⟨c, f, w, ne⟩
    dsimp only at *
    rw [abs_le]; constructor <;> linarith
  choose Δ Δ' a b near using near
  obtain ⟨K, move⟩ := exists_majorant_smul g.1 o.weak
  let γ (g : linearGL n) := DistribSMul.toAddMonoidHom (Exponent n) g.1
  have val (g : linearGL n) (c : Chain n) : c.val.comp (γ g⁻¹) = (g.1 • c).val := AddMonoidHom.ext fun φ => (c.smul_val g.1 φ).symm
  have lim (K : ℝ) : Tendsto (fun j : ℕ => 1 / (j + 1) * K) atTop (𝓝 0) := zero_mul K ▸ tendsto_one_div_add_atTop_nhds_zero_nat.mul_const K
  refine (ext _).symm.trans (sees (fun c => F (g.1 • c)) (fun j G => Δ j (G.comp (γ g⁻¹)) - Δ' j (G.comp (γ g⁻¹))) 
    (fun c => Function.extend_nonneg (f := Orders.Place.chain) pos le_rfl (g.1 • c))
    (fun j => ((a j).comp _).toric.sub ((b j).comp _).toric) (fun ε e => ((lim |K|).eventually_le_const e).mono fun j le c m f hm => ?_) fun Z s Q pZ eZ pQ => ?_)
  · rw [val]
    obtain ⟨w, l⟩ := under hm
    have := w.nonneg
    grw [near j _ (f.smul g.2) (move c w).1, (move c w).2, ← mul_assoc, le_abs_self K, le, l]
  let x : FormsAsCovers.Graph.Cycle P := ∏ i, cl fun p => Q i ((pair p).chain.val.comp (γ g))
  have convex {D} (d : IsPolytope D) : IsConvex fun p : P => D (pair p).chain.val := by
    obtain ⟨s, n, rfl⟩ := d; exact .sup' n fun φ _ => .of_unit ((isUnits_pair P).unit _)
  have key {D} (d : IsPolytope D) : Y.numbers.num (of Z * (of fun G => D (G.comp (γ g⁻¹))) * ∏ i, of (Q i)) =
      (𝔸.absDet g.1 ^ frank n)⁻¹ * κ * s * deg (cl pole * ((cl fun p => D (pair p).chain.val) * x)) := by
    let R : Fin _ → Val (Exponent n) → ℝ := Fin.cons Z (Fin.cons (fun G => D (G.comp (γ g⁻¹))) Q)
    have pR : ∀ i, IsPolytope (R i) := Fin.cases pZ (Fin.cases (d.comp _) pQ)
    have act {j} (e : j = 2 * frank n) (R : Fin j → _) : (∀ i, IsPolytope (R i)) →
      Y.numbers.num (∏ i, of fun G => R i (G.comp (γ g))) = 𝔸.absDet g.1 ^ frank n * Y.numbers.num (∏ i, of (R i)) := by subst e; exact Y.act g R
    have := (inv_mul_eq_iff_eq_mul₀ (pow_pos (𝔸.absDet_pos _) _).ne').2 (act (by have := fieldRank_pos n; omega) R pR)
    have back (G : Val _) : (G.comp (γ g)).comp (γ g⁻¹) = G := by ext; simp [γ]
    have pole' (c : Chain n) : Z (c.val.comp (γ g)) = s * c.z := by rw [← inv_inv g, val, eZ, Chain.smul_z]
    rw [num fun i => ((pR i).comp _).toric] at this
    simpa [R, Fin.prod_univ_succ, back, pole', cl_mul, mul_assoc] using this.symm
  refine squeeze_zero_norm (fun j => ?_) (lim (‖(𝔸.absDet g.1 ^ frank n)⁻¹ * κ * s‖ * (|B| * deg (cl pole * (cl majorant * x)))))
  rw [show (of fun G => Δ j (G.comp (γ g⁻¹)) - Δ' j (G.comp (γ g⁻¹))) = _ from Chow.of_sub ((a j).comp (γ g⁻¹)).toric ((b j).comp (γ g⁻¹)).toric,
    mul_sub, sub_mul, map_sub, key (a j), key (b j), ← mul_sub, ← map_sub, ← mul_sub, ← sub_mul, ← cl_sub, norm_mul, mul_left_comm (1 / _)]
  gcongr
  have le : ∀ᶠ p in horizontal P, |Δ j (pair p).chain.val - Δ' j (pair p).chain.val| ≤ 1 / (j + 1) * |B| * majorant p := null.mono fun p z => by
    have := near j _ (pair p).fixed (ours p).1
    rw [show F (pair p).chain = 0 from (em _).elim (fun ⟨r, e⟩ => e ▸ (ext r).trans (z r e)) (Function.extend_apply' _ _ _), zero_sub, abs_neg] at this
    grw [this, (ours p).2, mul_assoc]
  have := @Local.abs_le _ P (fibreMeets P) _ _ _ x _ (@global _ P (fibreMeets P))
    (@under_majorant P _ (fibreMeets P) _ ((convex (a j)).isDivisor.sub (convex (b j)).isDivisor))
    (@under_majorant P _ (fibreMeets P) _ (IsDivisor.majorant.const_mul _)) le
    (@Made.prod _ P (fibreMeets P) _ _ _ _ fun i => convex ((pQ i).comp (γ g)))
  refine le_trans this (le_of_eq (show deg (cl pole * (cl _ * x)) = _ from ?_))
  rw [cl_mul]; simp [mul_assoc]

open Tests Tests.Global FormsAsCovers.Tube
open FormsAsCovers.Near.Cross (exists_linear seen_std)
variable {N : ℕ} [NeZero n] [NeZero N]

theorem frequently_tube (Y : Shtukas n) (h : HasNumbers P Y.numbers) {x} (m : x ∈ linearGL n) {Q : Flat.Label n → Prop} (near : ∀ᶠ g in 𝓝 Flat.std, Q g) :
    ∃ᶠ p in horizontal P, ∃ g, Q g ∧ Stays (Flat.seen (view (pair p).chain x) g) ∧ Accurate (Flat.seen (view (pair p).chain x) g) N := by
  obtain ⟨o, q, tube, sees⟩ := exists_seen Y h
  have U : Flat.IsUnits fun p : o.Place => p.chain := ⟨fun φ => ⟨φ, rfl⟩, o.unit, 1, fun φ p => by rw [one_mul]; exact o.places.abs_G_le φ p⟩
  have zero {E : Chain n → ℝ} (a : IsConvex fun p : o.Place => E p.chain) (b : ∀ c, 0 ≤ E c) (e : ∀ᶠ p in horizontal P, E (pair p).chain = 0) : E q.chain = 0 := by
    simpa only [one_smul] using sees 1 (fun p => E p.chain) a.isDivisor (fun _ => b _) (e.mono fun p e r k => (congrArg E k).trans e)
  have zp := zero (E := (·.zp N)) (U.isConvex_zp₂ N) (·.fibreWeight_nonneg N) (eventually_horizontal_chainWeight_eq_zero N)
  obtain ⟨k, lin, s, a⟩ := exists_linear q.fixed (zero (let _ := o.places; isConvex_z) Chain.z_nonneg horizontal_pole) zp tube
  obtain ⟨ε, ⟨e, g, L⟩, fine, (pos : 0 < ε)⟩ := (((isUnits_view U x).exists_level N).and
    ((Flat.tendsto_double.eventually (Flat.eventually_near near)).and self_mem_nhdsWithin)).exists
  intro none
  obtain ⟨r, chain, this⟩ : ∃ r : o.Place, r.chain = (x * k⁻¹) • q.chain ∧ e r = 0 := by
    refine ⟨(⟨x * k⁻¹, mul_mem m (inv_mem lin)⟩ : linearGL n) • q, rfl, sees _ e L.dominated L.nonneg ?_⟩
    filter_upwards [none, horizontal_pole] with p no (z : (pair p).chain.z = 0) r eq
    rw [← eq] at z no
    replace z := (view_z (h := x)).trans z
    exact (L.nonneg r).antisymm' (not_lt.1 fun l => no ⟨g r, fine (L.near.dist_le ⟨z, l⟩), L.near.stays ⟨z, l⟩, L.accurate z l⟩)
  have eq : Flat.seen (view r.chain x) Flat.std = view q.chain k := by rw [seen_std, chain, ← view_smul (g := x * k⁻¹) (h := k), inv_mul_cancel_right]
  rw [L.eq (p := r) (h := Flat.std) (by simpa using pos.le) (by rw [eq]; exact s) (by rw [eq]; exact a), eq, view_zParameter, chain, Chain.smul_fibreWeight, zp] at this
  exact s.duration_pos.not_ge (by simpa using this)

end FormsAsCovers.Graph.Covered.Seen
