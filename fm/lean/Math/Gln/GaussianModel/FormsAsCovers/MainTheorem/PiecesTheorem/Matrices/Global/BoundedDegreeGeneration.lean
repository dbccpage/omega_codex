import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.GenericPencil
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.LongBoxRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.EvenLine

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound NearSectionPair
open FormsAsCovers.Summit.Products (xs relLength_nonneg relLength_mono₂ relLength_triangle₂ relLength_map_le₂ relLength_eq_zero_of_le)

variable {F Ω P : Type} [OpField F] [OpField Ω] [Divisors P] {d k : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {M : Y.Mod H} {S : Exchange Y.C F} {T : NearSectionPair H S}
  {L : Flat fun _ => M} {φ : F →ₒ Ω} {W : Plane S φ T.reserved} {a : Deg H} {u v w θ : ℝ × ℝ} {ε η : ℝ} {y : Up Ω} {z : Up F}

theorem ext_upTo (S : Exchange Y.C F) {y z : Up F} (h : ∀ x ∈ S.upTo 1, y • x = z • x) : y = z := by
  obtain ⟨r, e⟩ := OpField.regular (y - z)
  have l := S.even (v := 1) le_rfl (y := 1 - r * (y - z)) fun x m => ⟨x, by rw [sub_smul, mul_smul, sub_smul, h x m, sub_self, smul_zero, sub_zero, one_smul]⟩
  rw [S.Rk_upTo, rank_one_sub (by rw [mul_assoc, ← mul_assoc (y - z), e])] at l
  rw [← sub_eq_zero, ← e, mul_assoc, show r * (y - z) = 0 by simpa [area] using l, mul_zero]

theorem le_of_doubling {f : ℝ → ℝ} {n : ℕ} {σ x : ℝ} (pos : 0 < n) (z : 0 < σ) (η0 : 0 ≤ η) (base : ∀ s ∈ Set.Icc 0 σ, f (n + s) ≤ η)
    (step : ∀ x ≥ (n : ℝ), ∀ t : ℚ, 0 < t → t ≤ x → f (x + t) ≤ 2 * f x) (l : n ≤ x) : f x ≤ 2 * η / n * x := by
  have n0 := (Nat.cast_pos (α := ℝ)).2 pos
  obtain k | k := le_or_gt (x - n) σ
  · exact (add_sub_cancel (n : ℝ) x ▸ base _ ⟨sub_nonneg.2 l, k⟩).trans (by grw [← l, div_mul_cancel₀ _ n0.ne']; linarith)
  obtain ⟨r, a, b⟩ := exists_rat_btwn (sub_lt_self x z)
  have all (i : ℕ) : ∀ t : ℚ, (n : ℝ) ≤ t → (t : ℝ) ≤ 2 ^ i * n → f (t + (x - r)) ≤ 2 ^ i * η := by
    induction i with
    | zero => exact fun t p q => by rw [← p.antisymm (by simpa using q), pow_zero, one_mul]; exact base _ ⟨by linarith, by linarith⟩
    | succ i k =>
      intro t p q
      have one := le_mul_of_one_le_left n0.le (one_le_pow₀ (n := i) one_le_two)
      rw [pow_succ] at q ⊢
      obtain l | l := le_or_gt (t : ℝ) (2 ^ i * n)
      · linarith [k t p l, show 0 ≤ 2 ^ i * η by positivity]
      have s := step (2 ^ i * n + (x - r)) (by linarith) (t - 2 ^ i * n) (sub_pos.2 (mod_cast l)) (by push_cast; linarith)
      specialize k (2 ^ i * n) (mod_cast one) (by simp)
      push_cast at s k; rw [add_right_comm, add_sub_cancel] at s; linarith
  obtain ⟨i, lo, hi⟩ := exists_nat_pow_near ((one_le_div n0).2 (show (n : ℝ) ≤ r by linarith)) one_lt_two
  refine (add_sub_cancel (r : ℝ) x ▸ all _ r (by linarith) ((div_le_iff₀ n0).1 hi.le)).trans ?_
  grw [pow_succ, lo, b]; exact le_of_eq (by ring)

variable (T L a) in
structure NearSectionPair.Full : Prop extends T.Ample L a where
  steady {w u : ℝ × ℝ} {ε : ℝ} : 0 ≤ w → 0 ≤ u → 0 < ε → ∀ᶠ t : ℝ in 𝓝[>] 0, xs ⊤ (Free.act L (a + T.deg w) (a + T.deg (w + t • u)) 1).range ≤ ε
  koszul {u v : ℝ × ℝ} {x : Subring.center Y.Ring} {δ b : Deg H} : Products.Lat.Divides Y ![1, x] (T.deg u) δ → 0 ≤ u → 0 ≤ v → a + T.deg v + T.deg u = b →
    ∀ m, (∀ j, Free.act L (a + T.deg v) b (Y.steady (![1, x] j)) m = 0) → m = 0
  linear {v : ℝ × ℝ} {b : Deg H} : 0 ≤ v → a + T.deg v + T.deg (0, 1) = b → dim M (a + T.deg v) + dim M (b + T.deg (0, 1)) = 2 * dim M b

theorem NearSectionPair.HasPencils.full [NeZero d] (h : T.HasPencils) {E : Y.Sheaf H} (tidy : E.IsTidy (CategoryTheory.CategoryStruct.id E.M)) (big : X.IsBig H) (L : Flat fun _ => E.M)
    {x : Fin 2 → _} {δ : Deg H} (slow : Products.Lat.Divides Y.flat x (T.deg (0, 1)) δ) (c : IsConvex (a - T.deg 1).1) : T.Full L a := by
  have conv {w} (p : 0 ≤ w) : IsConvex (a + T.deg w).1 := (sub_add_cancel a _ ▸ c.add (T.isConvex zero_le_one) : IsConvex a.1).add (T.isConvex p)
  refine ⟨h.ample tidy big L c, fun {w u ε} z u0 p => ?_, fun {u v x δ b} div p q e => e ▸ fun m k => ?_, fun p e => by
    simpa only [e, show ∀ b, dim L.mod b = dim E.M b from mass_row] using slow.pencil (tidy.regular L) (conv p) (T.isConvex ⟨le_rfl, zero_le_one⟩)⟩
  · filter_upwards [(E.tendsto_thin (conv z) (T.isConvex u0)).eventually_le_const (half_pos p), self_mem_nhdsWithin] with t l pos
    rw [← map_smul] at l
    have m := And.intro (smul_nonneg (Set.mem_Ioi.1 pos).le u0) l
    generalize t • u = u at m
    obtain ⟨x, y⟩ := Near.kernels_thin (M := E.M) (a := a + T.deg w) (E.plain.isOver · |>.finite) (T.isConvex m.1)
    have val := tendsto_nhds_unique (tendsto_const_nhds (x := reach E.M (a + T.deg w) (a + T.deg w + T.deg u) 1))
      (len_seq L (s := 1) (fun _ => Y.all.one (by simpa using T.nonneg m.1)) (by simpa using T.isConvex m.1))
    rw [RingHom.map_one] at val; rw [relLength_eq_mass_sup_sub, top_sup_eq, mass_row]
    refine (congrArg (fun b => dim E.M b - len (Free.act L (a + T.deg w) b 1)) (show _ = a + T.deg w + T.deg u by rw [map_add, add_assoc])).trans_le ?_
    linarith [m.2, x 1 (Y.all.one (T.nonneg m.1)) isUnit_one]
  have inj := Model.injective_of_noZero (M := L.old) (𝔸 := Y.all.axes H) (a := a + T.deg v) (b := a + T.deg v + T.deg u) (fun n => good_of_fault (fun g c =>
    (tendsto_nhds_unique (L.tendsto_fault g) tendsto_const_nhds).trans ((isExactAt_of_good H.2 E.regular c).fault (L.finite 0))) (Divisors.add_mem (conv q) (nsmul_mem H.2 n)))
      (fun j => (add_sub_cancel_left (a + T.deg v) (T.deg u)).symm ▸ Tests.Filtration.of_mem ..) div.noZero
  refine (injective_iff_map_eq_zero _).1 inj m (funext fun j => ?_)
  have e := congr(($((Y.constantSectionMap H).res_act (a := a + T.deg v) (b := a + T.deg v + T.deg u) L.wide (by simpa using div.mem j))).hom m)
  exact .trans (by rw [add_sub_cancel_left]; rfl) (e.trans (k j))

namespace Plane
variable [Serves Y.C F] {N : ∀ v, Submodule Y.flat.Cᵐᵒᵖ (L.mod.obj (a + T.deg v))}

theorem Scalar.commute (h : W.Scalar θ y z) {x} (c : W.Commutes .univ u x) : Commute (up T.ι z) (up T.ι x) := .map (ext_upTo S fun _ m => by
  obtain ⟨s, rfl⟩ := (W.range zero_le_one).ge m
  obtain ⟨t, k⟩ := c.out zero_le_one rfl s
  have p := add_nonneg zero_le_one c.nonneg
  have e := k le_rfl (Nominal.lies _) (W.one_mem (sub_self _).ge)
  rw [W.act_one p le_rfl, W.act_one zero_le_one le_rfl] at e
  rw [mul_smul, mul_smul, ← e, ← h.jets zero_le_one rfl, ← k (le_add_of_nonneg_right h.1) (Nominal.lies _) (by simpa using h.mem), h.jets p (add_right_comm ..)]) _

theorem Pencil.onto (h : W.Pencil u) (full : T.Full L a) (l : u + u ≤ w) : T.divisible L a 1 u w ⊔ T.divisible L a (up T.ι h.z) u w = ⊤ := by
  obtain ⟨⟨n, narrow, e⟩, p⟩ := And.intro h.dvd h.commutes.nonneg
  refine top_unique ((full.onto (b := a + T.deg w) h.divides p (le_sub_iff_add_le.2 l) (by simp [add_assoc])).ge.trans
    (iSup_le (Fin.forall_fin_two.2 ⟨le_sup_of_le_left (by simp [divisible]), le_sup_of_le_right ?_⟩)))
  rintro _ ⟨x, rfl⟩; exact ⟨Free.act L _ _ n x, (Free.act_act L (by simpa using narrow) (back (T.poly_mem p h.commutes.poly)) x).trans (congrArg (Free.act L _ _ · x) e)⟩

theorem Pencil.isKoszul (h : W.Pencil (0, 1)) (full : T.Full L a) : T.IsKoszul L a (up T.ι h.z) (0, 1) := by
  obtain ⟨⟨n, narrow, e⟩, p⟩ := And.intro h.dvd h.commutes.nonneg
  have m := T.poly_mem p h.commutes.poly
  have row (w) : a + T.deg (w - (0, 1)) + T.deg (0, 1) = a + T.deg w := by simp [add_assoc]
  refine ⟨p, m, h.onto full, fun l v x y => full.koszul h.divides p (sub_nonneg.2 l) (row _) v (Fin.forall_fin_two.2 ⟨by simpa using x, ?_⟩),
    fun {w} l => row w ▸ full.linear (sub_nonneg.2 (le_sub_iff_add_le.2 l)) (row _)⟩
  obtain ⟨t, k⟩ := h.unit
  have same : n * up T.ι h.z = Y.steady h.x := (k ▸ t.isUnit).mul_left_cancel (by rw [← mul_assoc, e, (commute_steady ..).eq])
  exact (congrArg (Free.act L _ _ · v) same).symm.trans (by rw [← Free.act_act L (back m) (by simpa using narrow), y, LinearMap.map_zero])

variable (W N) in
def Keeps : Prop := ∀ ⦃u z⦄, W.Commutes .univ u z → ∀ w, (N (w - u)).map (Free.act L _ _ (up T.ι z)) ≤ N w

namespace HasPencils
variable (h : W.HasPencils) (full : T.Full L a)
include h full

theorem colength (kept : W.Keeps N) {n : ℕ} (pos : 0 < n) (lt : xs ⊤ (N (n, n)) < η * n ^ 2) (l : ((n : ℝ), (n : ℝ)) ≤ v) : xs ⊤ (N v) ≤ 4 * η * (v.1 * v.2) := by
  have near {w u η} (p : 0 ≤ w) (q : 0 ≤ u) (lt : xs ⊤ (N w) < η) : ∃ σ > (0 : ℝ), ∀ s ∈ Set.Icc 0 σ, ∀ v, w + s • u = v → xs ⊤ (N v) ≤ η :=
    (mem_nhdsGT_iff_exists_Ioc_subset.1 (full.steady p q (sub_pos.2 lt))).imp fun _ => .imp_right fun k s m v e => by
      obtain rfl | z := m.1.eq_or_lt
      · rw [← e, zero_smul, add_zero]; exact lt.le
      have le := kept (W.commutes_one (smul_nonneg m.1 q)) (w + s • u)
      rw [add_sub_cancel_right, map_one] at le
      exact e ▸ (relLength_triangle₂ ..).trans ((add_le_add (k ⟨z, m.2⟩) ((relLength_mono₂ (Submodule.map_top _).ge le).trans (relLength_map_le₂ ..))).trans_eq (sub_add_cancel ..))
  have step {u v w} (p : W.Pencil u) (l : u ≤ v) (e : w - u = v) : xs ⊤ (N w) ≤ 2 * xs ⊤ (N v) := e ▸ excess_top_le_card_mul_of_range (f := fun j => Free.act L _ _ (up T.ι (![1, p.z] j)))
    (top_unique ((p.onto full (le_sub_iff_add_le.1 (e ▸ l))).ge.trans (sup_le (le_iSup_of_le 0 (by simp [divisible])) (le_iSup_of_le 1 le_rfl))))
    (Fin.forall_fin_two.2 ⟨kept (W.commutes_one p.commutes.1) w, kept p.commutes w⟩)
  obtain ⟨δ, lt, small⟩ := exists_between lt
  have δ0 := (relLength_nonneg ..).trans lt.le
  have v0 : 0 < v.2 := (Nat.cast_pos.2 pos).trans_le l.2
  obtain ⟨σ, z, k⟩ := near (u := (0, 1)) (and_self_iff.2 n.cast_nonneg) ⟨le_rfl, zero_le_one⟩ lt
  replace lt : xs ⊤ (N (n, v.2)) < 2 * (η * n ^ 2) / n * v.2 := (le_of_doubling (f := fun q => xs ⊤ (N (n, q))) pos z δ0 (k · · _ (by simp))
    (fun x _ t p l => step (h p).some.2 ⟨n.cast_nonneg, l⟩ (by simp)) l.2).trans_lt (by gcongr)
  obtain ⟨σ, z, k⟩ := near (w := (n, v.2)) (u := (1, 0)) ⟨n.cast_nonneg, v0.le⟩ ⟨zero_le_one, le_rfl⟩ lt
  exact (le_of_doubling (f := fun p => xs ⊤ (N (p, v.2))) pos z ((relLength_nonneg ..).trans lt.le) (k · · _ (by simp)) (fun x _ t p l => step (h p).some.1 ⟨l, v0.le⟩ (by simp)) l.1).trans_eq
    (by field_simp; ring)

theorem eventually_divisible (clears : T.Clears) {𝒪} (U : T.Frame L 𝒪 a k) (s : W.Scalar θ y z) (p : 0 < ε) : ∀ᶠ v in atTop, xs ⊤ (T.divisible L a (up T.ι z) θ v) ≤ 4 * ε * (v.1 * v.2) := by
  obtain ⟨m, l⟩ := (tendsto_square.eventually_ge_atTop θ).exists
  have size := full.self.tendsto_dim U
  have t := ((size.comp (tendsto_add_atTop_nat m)).mul (((tendsto_const_div_atTop_nhds_zero_nat (m : ℝ)).const_add 1).pow 2)).sub size |>.add
    (clears.tendsto_ker full.self U W (s.1.trans l) (s.poly.mono l) s.lies s.unit)
  obtain ⟨n, lt, pos⟩ := ((t.eventually_lt_const (u := ε) (by simpa)).and (eventually_gt_atTop 0)).exists
  refine (eventually_ge_atTop _).mono fun _ => h.colength full (fun u x c _ => NearSectionPair.map_le (T.poly_mem c.1 c.poly) (T.poly_mem s.1 s.poly) (s.commute c).symm) (n := n + m) (by omega) ?_
  have row : a + T.deg (n, n) + T.deg (m, m) = a + T.deg ((n + m : ℕ), (n + m : ℕ)) := by rw [add_assoc, ← map_add]; simp
  refine (relLength_mono₂ le_rfl (B' := (Free.act L (a + T.deg (n, n)) _ (up T.ι z)).range) ?_).trans_lt (lt_of_lt_of_le (b := ε * n ^ 2) ?_ (by gcongr; omega))
  · rintro _ ⟨x, rfl⟩
    exact ⟨Free.act L _ _ 1 x, (Free.act_act L (NearSectionPair.one_mem (add_le_add le_rfl (T.mono (le_sub_iff_add_le.2 ((add_le_add le_rfl l).trans (by simp))))))
      (back (T.poly_mem s.1 s.poly)) x).trans (by rw [_root_.mul_one])⟩
  rw [relLength_top_range_act, ← div_lt_iff₀ (by positivity)]; rw [row, Function.comp_apply] at lt
  refine lt.trans_eq' ?_
  generalize dim M (a + T.deg ((n + m : ℕ), (n + m : ℕ))) = x; generalize mass (LinearMap.ker (Free.act L _ _ (up T.ι z))) = y
  push_cast; field_simp

set_option maxHeartbeats 800000 in
theorem eventually_box (clears : T.Clears) {𝒪} (U : T.Frame L 𝒪 a k) (kept : W.Keeps N) (scalar : W.Scalar θ y z) {n : ℕ} (big : θ.2 + 1 ≤ n) (lt : xs ⊤ (N (n, n)) < η * n ^ 2) {s : ℝ} (l : n ≤ s) :
    ∀ ε > 4 * η * (n + 1), ∀ᶠ p in atTop, xs ⊤ (N (p, s) ⊔ T.divisible L a (up T.ι z) θ (p, s)) ≤ ε * p := by
  have θ0 : 0 ≤ θ.2 := scalar.1.2
  have η0 := pos_of_mul_pos_left ((relLength_nonneg ..).trans_lt lt) (sq_nonneg _)
  obtain ⟨i, small⟩ := exists_nat_ge (s - (n + 1))
  induction i generalizing s with
  | zero =>
    refine fun ε e => (eventually_ge_atTop (n : ℝ)).mono fun p k =>
      ((relLength_mono₂ le_rfl le_sup_left).trans (h.colength full kept (Nat.cast_pos.1 (by linarith : (0 : ℝ) < n)) lt ⟨k, l⟩)).trans ?_
    have := n.cast_nonneg.trans k
    grw [e, ← show s ≤ n + 1 by simpa using small]; exact le_of_eq (by ring)
  | succ i ih =>
  obtain k | k := le_or_gt (s - (n + 1)) 0
  · exact ih l (k.trans i.cast_nonneg)
  intro ε e
  obtain ⟨⟨δ, e, lt⟩, ⟨-, q⟩, m, far⟩ := And.intro (exists_between e) (And.intro (Nat.cast_one (R := ℝ) ▸ h.nat one_pos) (exists_nat_gt s))
  have m0 : (0 : ℝ) < m := by linarith
  have mem := T.poly_mem scalar.1 scalar.poly
  have ex := q.isKoszul full
  obtain ⟨v, all⟩ := eventually_atTop.1 (h.eventually_divisible full clears U scalar (show 0 < (ε - δ) / 8 by linarith))
  obtain ⟨r, r0⟩ := exists_nat_ge v.2
  filter_upwards [ih (s := s - 1) (by linarith) (by push_cast at small; linarith) δ e, eventually_ge_atTop θ.1, eventually_ge_atTop v.1] with p first x y
  obtain ⟨c, le⟩ := ex.exists_generic (w := (p, s)) (n := m + r) mem scalar.1 (scalar.commute q.commutes) ⟨by simpa, by dsimp; linarith⟩ (Nat.add_pos_left (Nat.cast_pos.1 m0) r)
  have p0 : 0 ≤ p := scalar.1.1.trans x
  replace le : _ ≤ (ε - δ) * p := le.trans <| (div_le_iff₀ (by push_cast; positivity)).2 <| (all _ ⟨by simpa, by simp; linarith⟩).trans <| by
    simp; nlinarith [mul_nonneg (mul_nonneg (sub_pos.2 lt).le p0) (show (0 : ℝ) ≤ m + r - s by linarith [r.cast_nonneg (α := ℝ)])]
  rw [show (p, s - 1) = (p, s) - (0, 1) by simp] at first
  refine (relLength_triangle₂ ..).trans ((add_le_add le (le_trans ?_ first)).trans_eq (by ring))
  refine (Products.relLength_sup_le₂ ..).trans (add_le_of_le_of_nonpos ?_ (relLength_eq_zero_of_le le_sup_right).le)
  refine (relLength_mono₂ (Submodule.map_top _).ge ?_).trans (relLength_map_le₂ ..)
  rw [Submodule.map_sup]
  refine sup_le_sup ?_ (NearSectionPair.map_le (ex.sub c) mem ((scalar.commute q.commutes).sub_right (Nat.commute_cast ..)).symm)
  rintro _ ⟨w, k, rfl⟩
  rw [eq_sub_of_add_eq (ex.act_sub c w)]
  exact sub_mem (kept q.commutes _ ⟨w, k, rfl⟩) (nsmul_mem (kept (W.commutes_one ex.1) _ ⟨w, k, by rw [map_one]⟩) c)

set_option maxHeartbeats 800000 in
theorem exists_letters (clears : T.Clears) {𝒪} (U : T.Frame L 𝒪 a k) (Θ : ℝ) (p : 0 < ε) : ∃ (n : ℕ) (e : Fin n → T.Letter M a), ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ ⦃θ y z⦄, θ.2 ≤ Θ → W.Scalar θ y z →
    ∀ᶠ s in atTop, ∀ᶠ p in atTop, ∀ N : Submodule _ _, (∀ g x, (e g).π L (p, s) (W.κ ((p, s) - (t, t)) x) ∈ N) → xs ⊤ (N ⊔ T.divisible L a (up T.ι z) θ (p, s)) ≤ ε * p := by
  obtain ⟨m, pos, big⟩ := ((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (Θ + 1))).exists
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt (half_pos p) (4 * (m + 1))
  obtain ⟨n, e, base, lt, -⟩ := U.narrow (t := m) (by positivity) η0
  let f (g v) : S.O v →ₗ[(Up Y.C)ᵐᵒᵖ] L.mod.obj (a + T.deg v) := ⟨⟨fun x => (e g).π L _ x, fun x y => (congrArg _ (T.π_add L (e g).good x.2 y.2)).trans (LinearMap.map_add ..)⟩,
    fun c x => (congrArg _ (T.π_smul L (e g).good x.2 c.unop)).trans (LinearMap.map_smul ..)⟩
  have kept : W.Keeps (L := L) (a := a) fun v => ⨆ g, (f g v).range := fun u z c w => (Submodule.map_iSup ..).trans_le <| iSup_mono fun g => by
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    have k : z • x.1 ∈ S.O w := by simpa using c.poly.mem x.2
    obtain ⟨ξ, good, eq⟩ := (U.mem (base g)).1
    refine ⟨⟨_, k⟩, show (e g).π L _ _ = Free.act L _ _ _ ((e g).π L _ _) from ?_⟩
    simp only [← eq, π_plain]; exact T.π_act L good (T.poly_mem c.1 c.poly) (sub_add_cancel ..).le x.2 k
  replace lt : xs ⊤ (⨆ g, (f g (m, m)).range) < η * m ^ 2 := by
    rw [Rat.cast_natCast, area_diag m.cast_nonneg] at lt
    refine ENNReal.toReal_lt_of_lt_ofReal (lt.trans_le' ?_)
    rw [← PermutationTwist.Rk_sub S.γ]; refine Rk.anti_right ?_
    rintro _ ⟨x, k, rfl⟩
    exact Set.mem_of_eq_of_mem ((T.letters L a).sum_apply e x) ((⨆ g, (f g (m, m)).range).sum_mem (t := .univ) fun g _ =>
      Submodule.mem_iSup_of_mem g ⟨⟨_, S.Θ_mem (k g trivial)⟩, ((e g).val_ψ L (k g trivial)).symm⟩)
  obtain ⟨τ, τ0, tiny⟩ := exists_pos_mul_lt (half_pos p) (2 * n)
  refine ⟨n, e, mem_of_superset (Ioc_mem_nhdsGT τ0) fun t ⟨t0, le⟩ θ y z l scalar => ?_⟩
  filter_upwards [eventually_ge_atTop (m : ℝ), eventually_ge_atTop t] with s far high
  filter_upwards [h.eventually_box full clears U kept scalar (by linarith) lt far (ε / 2) (by linarith), eventually_ge_atTop s] with p first long N sub
  have v0 : 0 ≤ (p, s) - (t, t) := sub_nonneg.2 ⟨high.trans long, high⟩
  have less : (p, s) - (t, t) ≤ (p, s) := sub_le_self _ ⟨t0.le, t0.le⟩
  have p0 := t0.le.trans (high.trans long)
  have one (g) : xs (f g (p, s)).range N ≤ 2 * τ * p := ENNReal.toReal_le_of_le_ofReal (by positivity) <| by
    have sum := Rk.add_of_le (S.upTo_mono less) bot_le
    rw [S.Rk_upTo, S.Rk_upTo] at sum
    rw [← Submodule.map_top, Rk.map_left]
    refine (Rk.anti_right (show (S.upTo ((p, s) - (t, t))).comap (S.O _).subtype ≤ _ from fun x k => ?_)).trans ?_
    · obtain ⟨y, eq⟩ := (W.range v0).ge k; exact (congrArg ((e g).π L _ · ∈ N) eq).mp (sub g y)
    rw [← Rk.map_left, Submodule.map_subtype_top]
    refine (Rk.mono_left (S.O_le _)).trans (ENNReal.le_of_add_le_add_right ENNReal.ofReal_ne_top (sum.trans_le (le_trans (ENNReal.ofReal_le_ofReal ?_) ENNReal.ofReal_add_le)))
    rw [area_of v0, area_of (v0.trans less)]; dsimp; nlinarith only [long, le, t0, p0]
  have all (E : Finset (Fin n)) : xs (E.sup (f · (p, s) |>.range)) N ≤ E.card * (2 * τ * p) := E.cons_induction (by simp [relLength_eq_zero_of_le]) fun g E _ k => by
    grw [Finset.sup_cons, Products.relLength_sup_le₂, one, k]; simp only [Finset.card_cons]; push_cast; linarith
  specialize all .univ; rw [Finset.sup_univ_eq_iSup, Finset.card_fin] at all
  refine (relLength_triangle₂ ..).trans ((add_le_add first (relLength_sup_sup_le.trans (add_le_add all (relLength_eq_zero_of_le le_rfl).le))).trans (by nlinarith only [tiny, p0]))

end FormsAsCovers.Summit.Prime.Yoneda.Plane.HasPencils
